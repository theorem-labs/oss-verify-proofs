(* This file states or restates instruction words of the task's compiled program.                        
                                                                                                                                       
                                                                                                                                                                                                                                                    
                                                                                                                                                              
                                                         
                                                                                                         
                                                                                                 
                                                                                                   
                                                    
                                                                                                           
                                                                                                         
                                                                            
*)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
Open Scope bv_scope.

Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* f_adler32_z + 0x0 = adler32_z+0x0: 0105569b *)
Definition W_adler32_z_x0 : bv 32 := 0x0105569b.
Lemma F_adler32_z_x0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x0)%Z) (bv 64)) : word) = Some W_adler32_z_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x0 : decode_any W_adler32_z_x0 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4 = adler32_z+0x4:          *)
Definition W_adler32_z_x4 : bv 32 := 0x03051713.
Lemma F_adler32_z_x4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x4)%Z) (bv 64)) : word) = Some W_adler32_z_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4 : decode_any W_adler32_z_x4 = Some (ShiftImm ALU_SLL 14 10 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x8 = adler32_z+0x8:          *)
Definition W_adler32_z_x8 : bv 32 := 0x00100513.
Lemma F_adler32_z_x8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x8)%Z) (bv 64)) : word) = Some W_adler32_z_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8 : decode_any W_adler32_z_x8 = Some (OpImm ALU_ADD 10 0 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc = adler32_z+0xc:          *)
Definition W_adler32_z_xc : bv 32 := 0x03075713.
Lemma F_adler32_z_xc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xc)%Z) (bv 64)) : word) = Some W_adler32_z_xc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc : decode_any W_adler32_z_xc = Some (ShiftImm ALU_SRL 14 14 48, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x10 = adler32_z+0x10: 04a61a63 *)
Definition W_adler32_z_x10 : bv 32 := 0x04a61a63.
Lemma F_adler32_z_x10 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x10)%Z) (bv 64)) : word) = Some W_adler32_z_x10.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10 : decode_any W_adler32_z_x10 = Some (Branch BC_NE 12 10 84, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x14 = adler32_z+0x14: 0005c503 *)
Definition W_adler32_z_x14 : bv 32 := 0x0005c503.
Lemma F_adler32_z_x14 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x14)%Z) (bv 64)) : word) = Some W_adler32_z_x14.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14 : decode_any W_adler32_z_x14 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x18 = adler32_z+0x18: 000105b7 *)
Definition W_adler32_z_x18 : bv 32 := 0x000105b7.
Lemma F_adler32_z_x18 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x18)%Z) (bv 64)) : word) = Some W_adler32_z_x18.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18 : decode_any W_adler32_z_x18 = Some (Lui 11 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c = adler32_z+0x1c: ffff0637 *)
Definition W_adler32_z_x1c : bv 32 := 0xffff0637.
Lemma F_adler32_z_x1c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1c)%Z) (bv 64)) : word) = Some W_adler32_z_x1c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c : decode_any W_adler32_z_x1c = Some (Lui 12 1048560, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x20 = adler32_z+0x20: ff05859b *)
Definition W_adler32_z_x20 : bv 32 := 0xff05859b.
Lemma F_adler32_z_x20 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x20)%Z) (bv 64)) : word) = Some W_adler32_z_x20.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20 : decode_any W_adler32_z_x20 = Some (OpImm32 11 11 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x24 = adler32_z+0x24: 00f6061b *)
Definition W_adler32_z_x24 : bv 32 := 0x00f6061b.
Lemma F_adler32_z_x24 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x24)%Z) (bv 64)) : word) = Some W_adler32_z_x24.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24 : decode_any W_adler32_z_x24 = Some (OpImm32 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x28 = adler32_z+0x28: 00a70533 *)
Definition W_adler32_z_x28 : bv 32 := 0x00a70533.
Lemma F_adler32_z_x28 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x28)%Z) (bv 64)) : word) = Some W_adler32_z_x28.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28 : decode_any W_adler32_z_x28 = Some (Op ALU_ADD 10 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c = adler32_z+0x2c: 00a5b733 *)
Definition W_adler32_z_x2c : bv 32 := 0x00a5b733.
Lemma F_adler32_z_x2c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2c)%Z) (bv 64)) : word) = Some W_adler32_z_x2c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c : decode_any W_adler32_z_x2c = Some (Op ALU_SLTU 14 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x30 = adler32_z+0x30: 40e00733 *)
Definition W_adler32_z_x30 : bv 32 := 0x40e00733.
Lemma F_adler32_z_x30 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x30)%Z) (bv 64)) : word) = Some W_adler32_z_x30.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30 : decode_any W_adler32_z_x30 = Some (Op ALU_SUB 14 0 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x34 = adler32_z+0x34: 00c77633 *)
Definition W_adler32_z_x34 : bv 32 := 0x00c77633.
Lemma F_adler32_z_x34 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x34)%Z) (bv 64)) : word) = Some W_adler32_z_x34.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34 : decode_any W_adler32_z_x34 = Some (Op ALU_AND 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x38 = adler32_z+0x38: f000f737 *)
Definition W_adler32_z_x38 : bv 32 := 0xf000f737.
Lemma F_adler32_z_x38 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x38)%Z) (bv 64)) : word) = Some W_adler32_z_x38.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38 : decode_any W_adler32_z_x38 = Some (Lui 14 983055, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c = adler32_z+0x3c: 00c50533 *)
Definition W_adler32_z_x3c : bv 32 := 0x00c50533.
Lemma F_adler32_z_x3c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3c)%Z) (bv 64)) : word) = Some W_adler32_z_x3c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c : decode_any W_adler32_z_x3c = Some (Op ALU_ADD 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x40 = adler32_z+0x40: 00d506b3 *)
Definition W_adler32_z_x40 : bv 32 := 0x00d506b3.
Lemma F_adler32_z_x40 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x40)%Z) (bv 64)) : word) = Some W_adler32_z_x40.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x40 : decode_any W_adler32_z_x40 = Some (Op ALU_ADD 13 10 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x44 = adler32_z+0x44: 00d5b5b3 *)
Definition W_adler32_z_x44 : bv 32 := 0x00d5b5b3.
Lemma F_adler32_z_x44 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x44)%Z) (bv 64)) : word) = Some W_adler32_z_x44.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x44 : decode_any W_adler32_z_x44 = Some (Op ALU_SLTU 11 11 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x48 = adler32_z+0x48:          *)
Definition W_adler32_z_x48 : bv 32 := 0x01069693.
Lemma F_adler32_z_x48 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x48)%Z) (bv 64)) : word) = Some W_adler32_z_x48.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x48 : decode_any W_adler32_z_x48 = Some (ShiftImm ALU_SLL 13 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x4c = adler32_z+0x4c: 40b005b3 *)
Definition W_adler32_z_x4c : bv 32 := 0x40b005b3.
Lemma F_adler32_z_x4c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x4c)%Z) (bv 64)) : word) = Some W_adler32_z_x4c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x4c : decode_any W_adler32_z_x4c = Some (Op ALU_SUB 11 0 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x50 = adler32_z+0x50:          *)
Definition W_adler32_z_x50 : bv 32 := 0x00471713.
Lemma F_adler32_z_x50 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x50)%Z) (bv 64)) : word) = Some W_adler32_z_x50.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x50 : decode_any W_adler32_z_x50 = Some (ShiftImm ALU_SLL 14 14 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x54 = adler32_z+0x54: 00e5f5b3 *)
Definition W_adler32_z_x54 : bv 32 := 0x00e5f5b3.
Lemma F_adler32_z_x54 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x54)%Z) (bv 64)) : word) = Some W_adler32_z_x54.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x54 : decode_any W_adler32_z_x54 = Some (Op ALU_AND 11 11 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x58 = adler32_z+0x58: 00b685b3 *)
Definition W_adler32_z_x58 : bv 32 := 0x00b685b3.
Lemma F_adler32_z_x58 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x58)%Z) (bv 64)) : word) = Some W_adler32_z_x58.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x58 : decode_any W_adler32_z_x58 = Some (Op ALU_ADD 11 13 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x5c = adler32_z+0x5c: 00a5e533 *)
Definition W_adler32_z_x5c : bv 32 := 0x00a5e533.
Lemma F_adler32_z_x5c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x5c)%Z) (bv 64)) : word) = Some W_adler32_z_x5c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x5c : decode_any W_adler32_z_x5c = Some (Op ALU_OR 10 11 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x60 = adler32_z+0x60: 00008067 *)
Definition W_adler32_z_x60 : bv 32 := 0x00008067.
Lemma F_adler32_z_x60 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x60)%Z) (bv 64)) : word) = Some W_adler32_z_x60.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x60 : decode_any W_adler32_z_x60 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x64 = adler32_z+0x64: fe058ee3 *)
Definition W_adler32_z_x64 : bv 32 := 0xfe058ee3.
Lemma F_adler32_z_x64 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x64)%Z) (bv 64)) : word) = Some W_adler32_z_x64.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x64 : decode_any W_adler32_z_x64 = Some (Branch BC_EQ 11 0 8188, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x68 = adler32_z+0x68: fe010113 *)
Definition W_adler32_z_x68 : bv 32 := 0xfe010113.
Lemma F_adler32_z_x68 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x68)%Z) (bv 64)) : word) = Some W_adler32_z_x68.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x68 : decode_any W_adler32_z_x68 = Some (OpImm ALU_ADD 2 2 4064, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x6c = adler32_z+0x6c: 00813c23 *)
Definition W_adler32_z_x6c : bv 32 := 0x00813c23.
Lemma F_adler32_z_x6c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x6c)%Z) (bv 64)) : word) = Some W_adler32_z_x6c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x6c : decode_any W_adler32_z_x6c = Some (Store SZ8 2 8 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x70 = adler32_z+0x70:          *)
Definition W_adler32_z_x70 : bv 32 := 0x00913823.
Lemma F_adler32_z_x70 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x70)%Z) (bv 64)) : word) = Some W_adler32_z_x70.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x70 : decode_any W_adler32_z_x70 = Some (Store SZ8 2 9 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x74 = adler32_z+0x74:          *)
Definition W_adler32_z_x74 : bv 32 := 0x01213423.
Lemma F_adler32_z_x74 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x74)%Z) (bv 64)) : word) = Some W_adler32_z_x74.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x74 : decode_any W_adler32_z_x74 = Some (Store SZ8 2 18 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x78 = adler32_z+0x78:          *)
Definition W_adler32_z_x78 : bv 32 := 0x01000513.
Lemma F_adler32_z_x78 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x78)%Z) (bv 64)) : word) = Some W_adler32_z_x78.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x78 : decode_any W_adler32_z_x78 = Some (OpImm ALU_ADD 10 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x7c = adler32_z+0x7c: 08a67463 *)
Definition W_adler32_z_x7c : bv 32 := 0x08a67463.
Lemma F_adler32_z_x7c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x7c)%Z) (bv 64)) : word) = Some W_adler32_z_x7c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x7c : decode_any W_adler32_z_x7c = Some (Branch BC_GEU 12 10 136, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x80 = adler32_z+0x80:          *)
Definition W_adler32_z_x80 : bv 32 := 0x02060063.
Lemma F_adler32_z_x80 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x80)%Z) (bv 64)) : word) = Some W_adler32_z_x80.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x80 : decode_any W_adler32_z_x80 = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x84 = adler32_z+0x84: 00c58633 *)
Definition W_adler32_z_x84 : bv 32 := 0x00c58633.
Lemma F_adler32_z_x84 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x84)%Z) (bv 64)) : word) = Some W_adler32_z_x84.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x84 : decode_any W_adler32_z_x84 = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x88 = adler32_z+0x88: 0005c503 *)
Definition W_adler32_z_x88 : bv 32 := 0x0005c503.
Lemma F_adler32_z_x88 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x88)%Z) (bv 64)) : word) = Some W_adler32_z_x88.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x88 : decode_any W_adler32_z_x88 = Some (Load SZ1 false 10 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x8c = adler32_z+0x8c:          *)
Definition W_adler32_z_x8c : bv 32 := 0x00158793.
Lemma F_adler32_z_x8c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x8c)%Z) (bv 64)) : word) = Some W_adler32_z_x8c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x8c : decode_any W_adler32_z_x8c = Some (OpImm ALU_ADD 15 11 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x90 = adler32_z+0x90: 00a70733 *)
Definition W_adler32_z_x90 : bv 32 := 0x00a70733.
Lemma F_adler32_z_x90 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x90)%Z) (bv 64)) : word) = Some W_adler32_z_x90.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x90 : decode_any W_adler32_z_x90 = Some (Op ALU_ADD 14 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x94 = adler32_z+0x94: 00d706b3 *)
Definition W_adler32_z_x94 : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x94 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x94)%Z) (bv 64)) : word) = Some W_adler32_z_x94.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x94 : decode_any W_adler32_z_x94 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x98 = adler32_z+0x98:          *)
Definition W_adler32_z_x98 : bv 32 := 0x00078593.
Lemma F_adler32_z_x98 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x98)%Z) (bv 64)) : word) = Some W_adler32_z_x98.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x98 : decode_any W_adler32_z_x98 = Some (OpImm ALU_ADD 11 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x9c = adler32_z+0x9c: fec796e3 *)
Definition W_adler32_z_x9c : bv 32 := 0xfec796e3.
Lemma F_adler32_z_x9c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x9c)%Z) (bv 64)) : word) = Some W_adler32_z_x9c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x9c : decode_any W_adler32_z_x9c = Some (Branch BC_NE 15 12 8172, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa0 = adler32_z+0xa0: 00010537 *)
Definition W_adler32_z_xa0 : bv 32 := 0x00010537.
Lemma F_adler32_z_xa0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xa0)%Z) (bv 64)) : word) = Some W_adler32_z_xa0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa0 : decode_any W_adler32_z_xa0 = Some (Lui 10 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa4 = adler32_z+0xa4: ffff05b7 *)
Definition W_adler32_z_xa4 : bv 32 := 0xffff05b7.
Lemma F_adler32_z_xa4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xa4)%Z) (bv 64)) : word) = Some W_adler32_z_xa4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa4 : decode_any W_adler32_z_xa4 = Some (Lui 11 1048560, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xa8 = adler32_z+0xa8: ffff4617 *)
Definition W_adler32_z_xa8 : bv 32 := 0xffff5617.
Lemma F_adler32_z_xa8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xa8)%Z) (bv 64)) : word) = Some W_adler32_z_xa8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xa8 : decode_any W_adler32_z_xa8 = Some (Auipc 12 1048565, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xac = adler32_z+0xac: ff05079b *)
Definition W_adler32_z_xac : bv 32 := 0xff05079b.
Lemma F_adler32_z_xac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xac)%Z) (bv 64)) : word) = Some W_adler32_z_xac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xac : decode_any W_adler32_z_xac = Some (OpImm32 15 10 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb0 = adler32_z+0xb0: 00f5859b *)
Definition W_adler32_z_xb0 : bv 32 := 0x00f5859b.
Lemma F_adler32_z_xb0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xb0)%Z) (bv 64)) : word) = Some W_adler32_z_xb0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb0 : decode_any W_adler32_z_xb0 = Some (OpImm32 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb4 = adler32_z+0xb4: f1c63603 *)
Definition W_adler32_z_xb4 : bv 32 := 0xb7863603.
Lemma F_adler32_z_xb4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xb4)%Z) (bv 64)) : word) = Some W_adler32_z_xb4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb4 : decode_any W_adler32_z_xb4 = Some (Load SZ8 true 12 12 2936, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xb8 = adler32_z+0xb8: 00e7b7b3 *)
Definition W_adler32_z_xb8 : bv 32 := 0x00e7b7b3.
Lemma F_adler32_z_xb8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xb8)%Z) (bv 64)) : word) = Some W_adler32_z_xb8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xb8 : decode_any W_adler32_z_xb8 = Some (Op ALU_SLTU 15 15 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xbc = adler32_z+0xbc: 40f007b3 *)
Definition W_adler32_z_xbc : bv 32 := 0x40f007b3.
Lemma F_adler32_z_xbc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xbc)%Z) (bv 64)) : word) = Some W_adler32_z_xbc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xbc : decode_any W_adler32_z_xbc = Some (Op ALU_SUB 15 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc0 = adler32_z+0xc0: 00b7f5b3 *)
Definition W_adler32_z_xc0 : bv 32 := 0x00b7f5b3.
Lemma F_adler32_z_xc0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xc0)%Z) (bv 64)) : word) = Some W_adler32_z_xc0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc0 : decode_any W_adler32_z_xc0 = Some (Op ALU_AND 11 15 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc4 = adler32_z+0xc4: 00b705b3 *)
Definition W_adler32_z_xc4 : bv 32 := 0x00b705b3.
Lemma F_adler32_z_xc4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xc4)%Z) (bv 64)) : word) = Some W_adler32_z_xc4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc4 : decode_any W_adler32_z_xc4 = Some (Op ALU_ADD 11 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xc8 = adler32_z+0xc8: 02c6b633 *)
Definition W_adler32_z_xc8 : bv 32 := 0x02c6b633.
Lemma F_adler32_z_xc8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xc8)%Z) (bv 64)) : word) = Some W_adler32_z_xc8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xc8 : decode_any W_adler32_z_xc8 = Some (Mul M_MULHU 12 13 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xcc = adler32_z+0xcc: 40c68733 *)
Definition W_adler32_z_xcc : bv 32 := 0x40c68733.
Lemma F_adler32_z_xcc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xcc)%Z) (bv 64)) : word) = Some W_adler32_z_xcc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xcc : decode_any W_adler32_z_xcc = Some (Op ALU_SUB 14 13 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd0 = adler32_z+0xd0:          *)
Definition W_adler32_z_xd0 : bv 32 := 0x00175713.
Lemma F_adler32_z_xd0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xd0)%Z) (bv 64)) : word) = Some W_adler32_z_xd0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd0 : decode_any W_adler32_z_xd0 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd4 = adler32_z+0xd4: 00c70633 *)
Definition W_adler32_z_xd4 : bv 32 := 0x00c70633.
Lemma F_adler32_z_xd4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xd4)%Z) (bv 64)) : word) = Some W_adler32_z_xd4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd4 : decode_any W_adler32_z_xd4 = Some (Op ALU_ADD 12 14 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xd8 = adler32_z+0xd8: 00f65613 *)
Definition W_adler32_z_xd8 : bv 32 := 0x00f65613.
Lemma F_adler32_z_xd8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xd8)%Z) (bv 64)) : word) = Some W_adler32_z_xd8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xd8 : decode_any W_adler32_z_xd8 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xdc = adler32_z+0xdc: ff15051b *)
Definition W_adler32_z_xdc : bv 32 := 0xff15051b.
Lemma F_adler32_z_xdc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xdc)%Z) (bv 64)) : word) = Some W_adler32_z_xdc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xdc : decode_any W_adler32_z_xdc = Some (OpImm32 10 10 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe0 = adler32_z+0xe0: 02a60533 *)
Definition W_adler32_z_xe0 : bv 32 := 0x02a60533.
Lemma F_adler32_z_xe0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xe0)%Z) (bv 64)) : word) = Some W_adler32_z_xe0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe0 : decode_any W_adler32_z_xe0 = Some (Mul M_MUL 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe4 = adler32_z+0xe4: 40a686b3 *)
Definition W_adler32_z_xe4 : bv 32 := 0x40a686b3.
Lemma F_adler32_z_xe4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xe4)%Z) (bv 64)) : word) = Some W_adler32_z_xe4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe4 : decode_any W_adler32_z_xe4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xe8 = adler32_z+0xe8:          *)
Definition W_adler32_z_xe8 : bv 32 := 0x01069513.
Lemma F_adler32_z_xe8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xe8)%Z) (bv 64)) : word) = Some W_adler32_z_xe8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xe8 : decode_any W_adler32_z_xe8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xec = adler32_z+0xec: 00b56533 *)
Definition W_adler32_z_xec : bv 32 := 0x00b56533.
Lemma F_adler32_z_xec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xec)%Z) (bv 64)) : word) = Some W_adler32_z_xec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xec : decode_any W_adler32_z_xec = Some (Op ALU_OR 10 10 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf0 = adler32_z+0xf0:          *)
Definition W_adler32_z_xf0 : bv 32 := 0x01813403.
Lemma F_adler32_z_xf0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xf0)%Z) (bv 64)) : word) = Some W_adler32_z_xf0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf0 : decode_any W_adler32_z_xf0 = Some (Load SZ8 true 8 2 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf4 = adler32_z+0xf4:          *)
Definition W_adler32_z_xf4 : bv 32 := 0x01013483.
Lemma F_adler32_z_xf4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xf4)%Z) (bv 64)) : word) = Some W_adler32_z_xf4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf4 : decode_any W_adler32_z_xf4 = Some (Load SZ8 true 9 2 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xf8 = adler32_z+0xf8:          *)
Definition W_adler32_z_xf8 : bv 32 := 0x00813903.
Lemma F_adler32_z_xf8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xf8)%Z) (bv 64)) : word) = Some W_adler32_z_xf8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xf8 : decode_any W_adler32_z_xf8 = Some (Load SZ8 true 18 2 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0xfc = adler32_z+0xfc:          *)
Definition W_adler32_z_xfc : bv 32 := 0x02010113.
Lemma F_adler32_z_xfc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0xfc)%Z) (bv 64)) : word) = Some W_adler32_z_xfc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_xfc : decode_any W_adler32_z_xfc = Some (OpImm ALU_ADD 2 2 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x100 = adler32_z+0x100: 00008067 *)
Definition W_adler32_z_x100 : bv 32 := 0x00008067.
Lemma F_adler32_z_x100 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x100)%Z) (bv 64)) : word) = Some W_adler32_z_x100.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x100 : decode_any W_adler32_z_x100 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x104 = adler32_z+0x104:          *)
Definition W_adler32_z_x104 : bv 32 := 0x00465793.
Lemma F_adler32_z_x104 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x104)%Z) (bv 64)) : word) = Some W_adler32_z_x104.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x104 : decode_any W_adler32_z_x104 = Some (ShiftImm ALU_SRL 15 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x108 = adler32_z+0x108: 15b00813 *)
Definition W_adler32_z_x108 : bv 32 := 0x15b00813.
Lemma F_adler32_z_x108 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x108)%Z) (bv 64)) : word) = Some W_adler32_z_x108.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x108 : decode_any W_adler32_z_x108 = Some (OpImm ALU_ADD 16 0 347, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x10c = adler32_z+0x10c: ffff4517 *)
Definition W_adler32_z_x10c : bv 32 := 0xffff5517.
Lemma F_adler32_z_x10c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x10c)%Z) (bv 64)) : word) = Some W_adler32_z_x10c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x10c : decode_any W_adler32_z_x10c = Some (Auipc 10 1048565, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x110 = adler32_z+0x110: 1707e063 *)
Definition W_adler32_z_x110 : bv 32 := 0x1707e063.
Lemma F_adler32_z_x110 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x110)%Z) (bv 64)) : word) = Some W_adler32_z_x110.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x110 : decode_any W_adler32_z_x110 = Some (Branch BC_LTU 15 16 352, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x114 = adler32_z+0x114: 00000813 *)
Definition W_adler32_z_x114 : bv 32 := 0x00000813.
Lemma F_adler32_z_x114 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x114)%Z) (bv 64)) : word) = Some W_adler32_z_x114.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x114 : decode_any W_adler32_z_x114 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x118 = adler32_z+0x118: 000017b7 *)
Definition W_adler32_z_x118 : bv 32 := 0x000017b7.
Lemma F_adler32_z_x118 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x118)%Z) (bv 64)) : word) = Some W_adler32_z_x118.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x118 : decode_any W_adler32_z_x118 = Some (Lui 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x11c = adler32_z+0x11c: fffff337 *)
Definition W_adler32_z_x11c : bv 32 := 0xfffff337.
Lemma F_adler32_z_x11c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x11c)%Z) (bv 64)) : word) = Some W_adler32_z_x11c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x11c : decode_any W_adler32_z_x11c = Some (Lui 6 1048575, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x120 = adler32_z+0x120: eb853883 *)
Definition W_adler32_z_x120 : bv 32 := 0xb1453883.
Lemma F_adler32_z_x120 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x120)%Z) (bv 64)) : word) = Some W_adler32_z_x120.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x120 : decode_any W_adler32_z_x120 = Some (Load SZ8 true 17 10 2836, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x124 = adler32_z+0x124: 5b07829b *)
Definition W_adler32_z_x124 : bv 32 := 0x5b07829b.
Lemma F_adler32_z_x124 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x124)%Z) (bv 64)) : word) = Some W_adler32_z_x124.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x124 : decode_any W_adler32_z_x124 = Some (OpImm32 5 15 1456, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x128 = adler32_z+0x128: a503031b *)
Definition W_adler32_z_x128 : bv 32 := 0xa503031b.
Lemma F_adler32_z_x128 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x128)%Z) (bv 64)) : word) = Some W_adler32_z_x128.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x128 : decode_any W_adler32_z_x128 = Some (OpImm32 6 6 2640, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x12c = adler32_z+0x12c: 000103b7 *)
Definition W_adler32_z_x12c : bv 32 := 0x000103b7.
Lemma F_adler32_z_x12c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x12c)%Z) (bv 64)) : word) = Some W_adler32_z_x12c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x12c : decode_any W_adler32_z_x12c = Some (Lui 7 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x130 = adler32_z+0x130: ff13839b *)
Definition W_adler32_z_x130 : bv 32 := 0xff13839b.
Lemma F_adler32_z_x130 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x130)%Z) (bv 64)) : word) = Some W_adler32_z_x130.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x130 : decode_any W_adler32_z_x130 = Some (OpImm32 7 7 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x134 = adler32_z+0x134: 15a00e13 *)
Definition W_adler32_z_x134 : bv 32 := 0x15a00e13.
Lemma F_adler32_z_x134 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x134)%Z) (bv 64)) : word) = Some W_adler32_z_x134.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x134 : decode_any W_adler32_z_x134 = Some (OpImm ALU_ADD 28 0 346, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x138 = adler32_z+0x138: 00058793 *)
Definition W_adler32_z_x138 : bv 32 := 0x00058793.
Lemma F_adler32_z_x138 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x138)%Z) (bv 64)) : word) = Some W_adler32_z_x138.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x138 : decode_any W_adler32_z_x138 = Some (OpImm ALU_ADD 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x13c = adler32_z+0x13c: 02580eb3 *)
Definition W_adler32_z_x13c : bv 32 := 0x02580eb3.
Lemma F_adler32_z_x13c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x13c)%Z) (bv 64)) : word) = Some W_adler32_z_x13c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x13c : decode_any W_adler32_z_x13c = Some (Mul M_MUL 29 16 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x140 = adler32_z+0x140: 005e8eb3 *)
Definition W_adler32_z_x140 : bv 32 := 0x005e8eb3.
Lemma F_adler32_z_x140 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x140)%Z) (bv 64)) : word) = Some W_adler32_z_x140.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x140 : decode_any W_adler32_z_x140 = Some (Op ALU_ADD 29 29 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x144 = adler32_z+0x144: 01d58eb3 *)
Definition W_adler32_z_x144 : bv 32 := 0x01d58eb3.
Lemma F_adler32_z_x144 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x144)%Z) (bv 64)) : word) = Some W_adler32_z_x144.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x144 : decode_any W_adler32_z_x144 = Some (Op ALU_ADD 29 11 29, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x148 = adler32_z+0x148:          *)
Definition W_adler32_z_x148 : bv 32 := 0x00660633.
Lemma F_adler32_z_x148 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x148)%Z) (bv 64)) : word) = Some W_adler32_z_x148.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x148 : decode_any W_adler32_z_x148 = Some (Op ALU_ADD 12 12 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x14c = adler32_z+0x14c: 00078f13 *)
Definition W_adler32_z_x14c : bv 32 := 0x00078f13.
Lemma F_adler32_z_x14c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x14c)%Z) (bv 64)) : word) = Some W_adler32_z_x14c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x14c : decode_any W_adler32_z_x14c = Some (OpImm ALU_ADD 30 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x150 = adler32_z+0x150: 000f4f83 *)
Definition W_adler32_z_x150 : bv 32 := 0x000f4f83.
Lemma F_adler32_z_x150 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x150)%Z) (bv 64)) : word) = Some W_adler32_z_x150.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x150 : decode_any W_adler32_z_x150 = Some (Load SZ1 false 31 30 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x154 = adler32_z+0x154: 001f4403 *)
Definition W_adler32_z_x154 : bv 32 := 0x001f4403.
Lemma F_adler32_z_x154 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x154)%Z) (bv 64)) : word) = Some W_adler32_z_x154.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x154 : decode_any W_adler32_z_x154 = Some (Load SZ1 false 8 30 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x158 = adler32_z+0x158: 002f4483 *)
Definition W_adler32_z_x158 : bv 32 := 0x002f4483.
Lemma F_adler32_z_x158 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x158)%Z) (bv 64)) : word) = Some W_adler32_z_x158.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x158 : decode_any W_adler32_z_x158 = Some (Load SZ1 false 9 30 2, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x15c = adler32_z+0x15c: 003f4903 *)
Definition W_adler32_z_x15c : bv 32 := 0x003f4903.
Lemma F_adler32_z_x15c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x15c)%Z) (bv 64)) : word) = Some W_adler32_z_x15c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x15c : decode_any W_adler32_z_x15c = Some (Load SZ1 false 18 30 3, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x160 = adler32_z+0x160: 01f70733 *)
Definition W_adler32_z_x160 : bv 32 := 0x01f70733.
Lemma F_adler32_z_x160 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x160)%Z) (bv 64)) : word) = Some W_adler32_z_x160.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x160 : decode_any W_adler32_z_x160 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x164 = adler32_z+0x164: 00d706b3 *)
Definition W_adler32_z_x164 : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x164 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x164)%Z) (bv 64)) : word) = Some W_adler32_z_x164.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x164 : decode_any W_adler32_z_x164 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x168 = adler32_z+0x168:          *)
Definition W_adler32_z_x168 : bv 32 := 0x00870733.
Lemma F_adler32_z_x168 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x168)%Z) (bv 64)) : word) = Some W_adler32_z_x168.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x168 : decode_any W_adler32_z_x168 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x16c = adler32_z+0x16c: 00e686b3 *)
Definition W_adler32_z_x16c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x16c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x16c)%Z) (bv 64)) : word) = Some W_adler32_z_x16c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x16c : decode_any W_adler32_z_x16c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x170 = adler32_z+0x170:          *)
Definition W_adler32_z_x170 : bv 32 := 0x00970733.
Lemma F_adler32_z_x170 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x170)%Z) (bv 64)) : word) = Some W_adler32_z_x170.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x170 : decode_any W_adler32_z_x170 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x174 = adler32_z+0x174: 00e686b3 *)
Definition W_adler32_z_x174 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x174 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x174)%Z) (bv 64)) : word) = Some W_adler32_z_x174.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x174 : decode_any W_adler32_z_x174 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x178 = adler32_z+0x178:          *)
Definition W_adler32_z_x178 : bv 32 := 0x01270733.
Lemma F_adler32_z_x178 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x178)%Z) (bv 64)) : word) = Some W_adler32_z_x178.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x178 : decode_any W_adler32_z_x178 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x17c = adler32_z+0x17c: 004f4f83 *)
Definition W_adler32_z_x17c : bv 32 := 0x004f4f83.
Lemma F_adler32_z_x17c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x17c)%Z) (bv 64)) : word) = Some W_adler32_z_x17c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x17c : decode_any W_adler32_z_x17c = Some (Load SZ1 false 31 30 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x180 = adler32_z+0x180: 005f4403 *)
Definition W_adler32_z_x180 : bv 32 := 0x005f4403.
Lemma F_adler32_z_x180 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x180)%Z) (bv 64)) : word) = Some W_adler32_z_x180.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x180 : decode_any W_adler32_z_x180 = Some (Load SZ1 false 8 30 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x184 = adler32_z+0x184: 006f4483 *)
Definition W_adler32_z_x184 : bv 32 := 0x006f4483.
Lemma F_adler32_z_x184 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x184)%Z) (bv 64)) : word) = Some W_adler32_z_x184.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x184 : decode_any W_adler32_z_x184 = Some (Load SZ1 false 9 30 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x188 = adler32_z+0x188: 007f4903 *)
Definition W_adler32_z_x188 : bv 32 := 0x007f4903.
Lemma F_adler32_z_x188 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x188)%Z) (bv 64)) : word) = Some W_adler32_z_x188.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x188 : decode_any W_adler32_z_x188 = Some (Load SZ1 false 18 30 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x18c = adler32_z+0x18c: 00e686b3 *)
Definition W_adler32_z_x18c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x18c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x18c)%Z) (bv 64)) : word) = Some W_adler32_z_x18c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x18c : decode_any W_adler32_z_x18c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x190 = adler32_z+0x190: 01f70733 *)
Definition W_adler32_z_x190 : bv 32 := 0x01f70733.
Lemma F_adler32_z_x190 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x190)%Z) (bv 64)) : word) = Some W_adler32_z_x190.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x190 : decode_any W_adler32_z_x190 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x194 = adler32_z+0x194: 00e686b3 *)
Definition W_adler32_z_x194 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x194 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x194)%Z) (bv 64)) : word) = Some W_adler32_z_x194.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x194 : decode_any W_adler32_z_x194 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x198 = adler32_z+0x198:          *)
Definition W_adler32_z_x198 : bv 32 := 0x00870733.
Lemma F_adler32_z_x198 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x198)%Z) (bv 64)) : word) = Some W_adler32_z_x198.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x198 : decode_any W_adler32_z_x198 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x19c = adler32_z+0x19c: 00e686b3 *)
Definition W_adler32_z_x19c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x19c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x19c)%Z) (bv 64)) : word) = Some W_adler32_z_x19c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x19c : decode_any W_adler32_z_x19c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a0 = adler32_z+0x1a0:          *)
Definition W_adler32_z_x1a0 : bv 32 := 0x00970733.
Lemma F_adler32_z_x1a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1a0)%Z) (bv 64)) : word) = Some W_adler32_z_x1a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a0 : decode_any W_adler32_z_x1a0 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a4 = adler32_z+0x1a4: 00e686b3 *)
Definition W_adler32_z_x1a4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1a4)%Z) (bv 64)) : word) = Some W_adler32_z_x1a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a4 : decode_any W_adler32_z_x1a4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1a8 = adler32_z+0x1a8:          *)
Definition W_adler32_z_x1a8 : bv 32 := 0x01270733.
Lemma F_adler32_z_x1a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1a8)%Z) (bv 64)) : word) = Some W_adler32_z_x1a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1a8 : decode_any W_adler32_z_x1a8 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1ac = adler32_z+0x1ac: 008f4f83 *)
Definition W_adler32_z_x1ac : bv 32 := 0x008f4f83.
Lemma F_adler32_z_x1ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1ac)%Z) (bv 64)) : word) = Some W_adler32_z_x1ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ac : decode_any W_adler32_z_x1ac = Some (Load SZ1 false 31 30 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b0 = adler32_z+0x1b0: 009f4403 *)
Definition W_adler32_z_x1b0 : bv 32 := 0x009f4403.
Lemma F_adler32_z_x1b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1b0)%Z) (bv 64)) : word) = Some W_adler32_z_x1b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b0 : decode_any W_adler32_z_x1b0 = Some (Load SZ1 false 8 30 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b4 = adler32_z+0x1b4: 00af4483 *)
Definition W_adler32_z_x1b4 : bv 32 := 0x00af4483.
Lemma F_adler32_z_x1b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1b4)%Z) (bv 64)) : word) = Some W_adler32_z_x1b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b4 : decode_any W_adler32_z_x1b4 = Some (Load SZ1 false 9 30 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1b8 = adler32_z+0x1b8: 00bf4903 *)
Definition W_adler32_z_x1b8 : bv 32 := 0x00bf4903.
Lemma F_adler32_z_x1b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1b8)%Z) (bv 64)) : word) = Some W_adler32_z_x1b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1b8 : decode_any W_adler32_z_x1b8 = Some (Load SZ1 false 18 30 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1bc = adler32_z+0x1bc: 00e686b3 *)
Definition W_adler32_z_x1bc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1bc)%Z) (bv 64)) : word) = Some W_adler32_z_x1bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1bc : decode_any W_adler32_z_x1bc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c0 = adler32_z+0x1c0: 01f70733 *)
Definition W_adler32_z_x1c0 : bv 32 := 0x01f70733.
Lemma F_adler32_z_x1c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1c0)%Z) (bv 64)) : word) = Some W_adler32_z_x1c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c0 : decode_any W_adler32_z_x1c0 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c4 = adler32_z+0x1c4: 00e686b3 *)
Definition W_adler32_z_x1c4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1c4)%Z) (bv 64)) : word) = Some W_adler32_z_x1c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c4 : decode_any W_adler32_z_x1c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1c8 = adler32_z+0x1c8:          *)
Definition W_adler32_z_x1c8 : bv 32 := 0x00870733.
Lemma F_adler32_z_x1c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1c8)%Z) (bv 64)) : word) = Some W_adler32_z_x1c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1c8 : decode_any W_adler32_z_x1c8 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1cc = adler32_z+0x1cc: 00e686b3 *)
Definition W_adler32_z_x1cc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1cc)%Z) (bv 64)) : word) = Some W_adler32_z_x1cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1cc : decode_any W_adler32_z_x1cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d0 = adler32_z+0x1d0:          *)
Definition W_adler32_z_x1d0 : bv 32 := 0x00970733.
Lemma F_adler32_z_x1d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1d0)%Z) (bv 64)) : word) = Some W_adler32_z_x1d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d0 : decode_any W_adler32_z_x1d0 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d4 = adler32_z+0x1d4: 00e686b3 *)
Definition W_adler32_z_x1d4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1d4)%Z) (bv 64)) : word) = Some W_adler32_z_x1d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d4 : decode_any W_adler32_z_x1d4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1d8 = adler32_z+0x1d8:          *)
Definition W_adler32_z_x1d8 : bv 32 := 0x01270733.
Lemma F_adler32_z_x1d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1d8)%Z) (bv 64)) : word) = Some W_adler32_z_x1d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1d8 : decode_any W_adler32_z_x1d8 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1dc = adler32_z+0x1dc: 00cf4f83 *)
Definition W_adler32_z_x1dc : bv 32 := 0x00cf4f83.
Lemma F_adler32_z_x1dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1dc)%Z) (bv 64)) : word) = Some W_adler32_z_x1dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1dc : decode_any W_adler32_z_x1dc = Some (Load SZ1 false 31 30 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e0 = adler32_z+0x1e0: 00df4403 *)
Definition W_adler32_z_x1e0 : bv 32 := 0x00df4403.
Lemma F_adler32_z_x1e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1e0)%Z) (bv 64)) : word) = Some W_adler32_z_x1e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e0 : decode_any W_adler32_z_x1e0 = Some (Load SZ1 false 8 30 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e4 = adler32_z+0x1e4: 00ef4483 *)
Definition W_adler32_z_x1e4 : bv 32 := 0x00ef4483.
Lemma F_adler32_z_x1e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1e4)%Z) (bv 64)) : word) = Some W_adler32_z_x1e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e4 : decode_any W_adler32_z_x1e4 = Some (Load SZ1 false 9 30 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1e8 = adler32_z+0x1e8: 00ff4903 *)
Definition W_adler32_z_x1e8 : bv 32 := 0x00ff4903.
Lemma F_adler32_z_x1e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1e8)%Z) (bv 64)) : word) = Some W_adler32_z_x1e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1e8 : decode_any W_adler32_z_x1e8 = Some (Load SZ1 false 18 30 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1ec = adler32_z+0x1ec: 00e686b3 *)
Definition W_adler32_z_x1ec : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1ec)%Z) (bv 64)) : word) = Some W_adler32_z_x1ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1ec : decode_any W_adler32_z_x1ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f0 = adler32_z+0x1f0: 01f70733 *)
Definition W_adler32_z_x1f0 : bv 32 := 0x01f70733.
Lemma F_adler32_z_x1f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1f0)%Z) (bv 64)) : word) = Some W_adler32_z_x1f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f0 : decode_any W_adler32_z_x1f0 = Some (Op ALU_ADD 14 14 31, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f4 = adler32_z+0x1f4: 00e686b3 *)
Definition W_adler32_z_x1f4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1f4)%Z) (bv 64)) : word) = Some W_adler32_z_x1f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f4 : decode_any W_adler32_z_x1f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1f8 = adler32_z+0x1f8:          *)
Definition W_adler32_z_x1f8 : bv 32 := 0x00870733.
Lemma F_adler32_z_x1f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1f8)%Z) (bv 64)) : word) = Some W_adler32_z_x1f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1f8 : decode_any W_adler32_z_x1f8 = Some (Op ALU_ADD 14 14 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x1fc = adler32_z+0x1fc: 00e686b3 *)
Definition W_adler32_z_x1fc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x1fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x1fc)%Z) (bv 64)) : word) = Some W_adler32_z_x1fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x1fc : decode_any W_adler32_z_x1fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x200 = adler32_z+0x200:          *)
Definition W_adler32_z_x200 : bv 32 := 0x00970733.
Lemma F_adler32_z_x200 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x200)%Z) (bv 64)) : word) = Some W_adler32_z_x200.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x200 : decode_any W_adler32_z_x200 = Some (Op ALU_ADD 14 14 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x204 = adler32_z+0x204: 00e686b3 *)
Definition W_adler32_z_x204 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x204 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x204)%Z) (bv 64)) : word) = Some W_adler32_z_x204.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x204 : decode_any W_adler32_z_x204 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x208 = adler32_z+0x208:          *)
Definition W_adler32_z_x208 : bv 32 := 0x01270733.
Lemma F_adler32_z_x208 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x208)%Z) (bv 64)) : word) = Some W_adler32_z_x208.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x208 : decode_any W_adler32_z_x208 = Some (Op ALU_ADD 14 14 18, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x20c = adler32_z+0x20c: 010f0f13 *)
Definition W_adler32_z_x20c : bv 32 := 0x010f0f13.
Lemma F_adler32_z_x20c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x20c)%Z) (bv 64)) : word) = Some W_adler32_z_x20c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x20c : decode_any W_adler32_z_x20c = Some (OpImm ALU_ADD 30 30 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x210 = adler32_z+0x210: 00e686b3 *)
Definition W_adler32_z_x210 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x210 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x210)%Z) (bv 64)) : word) = Some W_adler32_z_x210.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x210 : decode_any W_adler32_z_x210 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x214 = adler32_z+0x214: f3df1ee3 *)
Definition W_adler32_z_x214 : bv 32 := 0xf3df1ee3.
Lemma F_adler32_z_x214 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x214)%Z) (bv 64)) : word) = Some W_adler32_z_x214.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x214 : decode_any W_adler32_z_x214 = Some (Branch BC_NE 30 29 7996, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x218 = adler32_z+0x218: 03173eb3 *)
Definition W_adler32_z_x218 : bv 32 := 0x03173eb3.
Lemma F_adler32_z_x218 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x218)%Z) (bv 64)) : word) = Some W_adler32_z_x218.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x218 : decode_any W_adler32_z_x218 = Some (Mul M_MULHU 29 14 17, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x21c = adler32_z+0x21c: 0316bf33 *)
Definition W_adler32_z_x21c : bv 32 := 0x0316bf33.
Lemma F_adler32_z_x21c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x21c)%Z) (bv 64)) : word) = Some W_adler32_z_x21c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x21c : decode_any W_adler32_z_x21c = Some (Mul M_MULHU 30 13 17, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x220 = adler32_z+0x220: 41d70fb3 *)
Definition W_adler32_z_x220 : bv 32 := 0x41d70fb3.
Lemma F_adler32_z_x220 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x220)%Z) (bv 64)) : word) = Some W_adler32_z_x220.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x220 : decode_any W_adler32_z_x220 = Some (Op ALU_SUB 31 14 29, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x224 = adler32_z+0x224: 001fdf93 *)
Definition W_adler32_z_x224 : bv 32 := 0x001fdf93.
Lemma F_adler32_z_x224 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x224)%Z) (bv 64)) : word) = Some W_adler32_z_x224.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x224 : decode_any W_adler32_z_x224 = Some (ShiftImm ALU_SRL 31 31 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x228 = adler32_z+0x228: 01df8eb3 *)
Definition W_adler32_z_x228 : bv 32 := 0x01df8eb3.
Lemma F_adler32_z_x228 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x228)%Z) (bv 64)) : word) = Some W_adler32_z_x228.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x228 : decode_any W_adler32_z_x228 = Some (Op ALU_ADD 29 31 29, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x22c = adler32_z+0x22c: 41e68fb3 *)
Definition W_adler32_z_x22c : bv 32 := 0x41e68fb3.
Lemma F_adler32_z_x22c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x22c)%Z) (bv 64)) : word) = Some W_adler32_z_x22c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x22c : decode_any W_adler32_z_x22c = Some (Op ALU_SUB 31 13 30, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x230 = adler32_z+0x230: 001fdf93 *)
Definition W_adler32_z_x230 : bv 32 := 0x001fdf93.
Lemma F_adler32_z_x230 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x230)%Z) (bv 64)) : word) = Some W_adler32_z_x230.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x230 : decode_any W_adler32_z_x230 = Some (ShiftImm ALU_SRL 31 31 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x234 = adler32_z+0x234: 01ef8f33 *)
Definition W_adler32_z_x234 : bv 32 := 0x01ef8f33.
Lemma F_adler32_z_x234 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x234)%Z) (bv 64)) : word) = Some W_adler32_z_x234.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x234 : decode_any W_adler32_z_x234 = Some (Op ALU_ADD 30 31 30, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x238 = adler32_z+0x238: 005787b3 *)
Definition W_adler32_z_x238 : bv 32 := 0x005787b3.
Lemma F_adler32_z_x238 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x238)%Z) (bv 64)) : word) = Some W_adler32_z_x238.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x238 : decode_any W_adler32_z_x238 = Some (Op ALU_ADD 15 15 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x23c = adler32_z+0x23c: 00fede93 *)
Definition W_adler32_z_x23c : bv 32 := 0x00fede93.
Lemma F_adler32_z_x23c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x23c)%Z) (bv 64)) : word) = Some W_adler32_z_x23c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x23c : decode_any W_adler32_z_x23c = Some (ShiftImm ALU_SRL 29 29 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x240 = adler32_z+0x240: 027e8eb3 *)
Definition W_adler32_z_x240 : bv 32 := 0x027e8eb3.
Lemma F_adler32_z_x240 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x240)%Z) (bv 64)) : word) = Some W_adler32_z_x240.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x240 : decode_any W_adler32_z_x240 = Some (Mul M_MUL 29 29 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x244 = adler32_z+0x244: 41d70733 *)
Definition W_adler32_z_x244 : bv 32 := 0x41d70733.
Lemma F_adler32_z_x244 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x244)%Z) (bv 64)) : word) = Some W_adler32_z_x244.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x244 : decode_any W_adler32_z_x244 = Some (Op ALU_SUB 14 14 29, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x248 = adler32_z+0x248: 00465e93 *)
Definition W_adler32_z_x248 : bv 32 := 0x00465e93.
Lemma F_adler32_z_x248 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x248)%Z) (bv 64)) : word) = Some W_adler32_z_x248.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x248 : decode_any W_adler32_z_x248 = Some (ShiftImm ALU_SRL 29 12 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x24c = adler32_z+0x24c: 00ff5f13 *)
Definition W_adler32_z_x24c : bv 32 := 0x00ff5f13.
Lemma F_adler32_z_x24c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x24c)%Z) (bv 64)) : word) = Some W_adler32_z_x24c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x24c : decode_any W_adler32_z_x24c = Some (ShiftImm ALU_SRL 30 30 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x250 = adler32_z+0x250: 027f0f33 *)
Definition W_adler32_z_x250 : bv 32 := 0x027f0f33.
Lemma F_adler32_z_x250 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x250)%Z) (bv 64)) : word) = Some W_adler32_z_x250.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x250 : decode_any W_adler32_z_x250 = Some (Mul M_MUL 30 30 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x254 = adler32_z+0x254: 41e686b3 *)
Definition W_adler32_z_x254 : bv 32 := 0x41e686b3.
Lemma F_adler32_z_x254 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x254)%Z) (bv 64)) : word) = Some W_adler32_z_x254.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x254 : decode_any W_adler32_z_x254 = Some (Op ALU_SUB 13 13 30, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x258 = adler32_z+0x258:          *)
Definition W_adler32_z_x258 : bv 32 := 0x00180813.
Lemma F_adler32_z_x258 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x258)%Z) (bv 64)) : word) = Some W_adler32_z_x258.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x258 : decode_any W_adler32_z_x258 = Some (OpImm ALU_ADD 16 16 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x25c = adler32_z+0x25c: efde60e3 *)
Definition W_adler32_z_x25c : bv 32 := 0xefde60e3.
Lemma F_adler32_z_x25c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x25c)%Z) (bv 64)) : word) = Some W_adler32_z_x25c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x25c : decode_any W_adler32_z_x25c = Some (Branch BC_LTU 28 29 7904, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x260 = adler32_z+0x260: 14060463 *)
Definition W_adler32_z_x260 : bv 32 := 0x14060463.
Lemma F_adler32_z_x260 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x260)%Z) (bv 64)) : word) = Some W_adler32_z_x260.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x260 : decode_any W_adler32_z_x260 = Some (Branch BC_EQ 12 0 328, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x264 = adler32_z+0x264:          *)
Definition W_adler32_z_x264 : bv 32 := 0x01000593.
Lemma F_adler32_z_x264 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x264)%Z) (bv 64)) : word) = Some W_adler32_z_x264.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x264 : decode_any W_adler32_z_x264 = Some (OpImm ALU_ADD 11 0 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x268 = adler32_z+0x268: 00b67663 *)
Definition W_adler32_z_x268 : bv 32 := 0x00b67663.
Lemma F_adler32_z_x268 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x268)%Z) (bv 64)) : word) = Some W_adler32_z_x268.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x268 : decode_any W_adler32_z_x268 = Some (Branch BC_GEU 12 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x26c = adler32_z+0x26c: 0dc0006f *)
Definition W_adler32_z_x26c : bv 32 := 0x0dc0006f.
Lemma F_adler32_z_x26c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x26c)%Z) (bv 64)) : word) = Some W_adler32_z_x26c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x26c : decode_any W_adler32_z_x26c = Some (Jal 0 220, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x270 = adler32_z+0x270: 00058793 *)
Definition W_adler32_z_x270 : bv 32 := 0x00058793.
Lemma F_adler32_z_x270 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x270)%Z) (bv 64)) : word) = Some W_adler32_z_x270.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x270 : decode_any W_adler32_z_x270 = Some (OpImm ALU_ADD 15 11 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x274 = adler32_z+0x274: 00f00593 *)
Definition W_adler32_z_x274 : bv 32 := 0x00f00593.
Lemma F_adler32_z_x274 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x274)%Z) (bv 64)) : word) = Some W_adler32_z_x274.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x274 : decode_any W_adler32_z_x274 = Some (OpImm ALU_ADD 11 0 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x278 = adler32_z+0x278: 0007c803 *)
Definition W_adler32_z_x278 : bv 32 := 0x0007c803.
Lemma F_adler32_z_x278 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x278)%Z) (bv 64)) : word) = Some W_adler32_z_x278.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x278 : decode_any W_adler32_z_x278 = Some (Load SZ1 false 16 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x27c = adler32_z+0x27c: 0017c883 *)
Definition W_adler32_z_x27c : bv 32 := 0x0017c883.
Lemma F_adler32_z_x27c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x27c)%Z) (bv 64)) : word) = Some W_adler32_z_x27c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x27c : decode_any W_adler32_z_x27c = Some (Load SZ1 false 17 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x280 = adler32_z+0x280: 0027c283 *)
Definition W_adler32_z_x280 : bv 32 := 0x0027c283.
Lemma F_adler32_z_x280 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x280)%Z) (bv 64)) : word) = Some W_adler32_z_x280.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x280 : decode_any W_adler32_z_x280 = Some (Load SZ1 false 5 15 2, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x284 = adler32_z+0x284: 0037c303 *)
Definition W_adler32_z_x284 : bv 32 := 0x0037c303.
Lemma F_adler32_z_x284 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x284)%Z) (bv 64)) : word) = Some W_adler32_z_x284.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x284 : decode_any W_adler32_z_x284 = Some (Load SZ1 false 6 15 3, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x288 = adler32_z+0x288:          *)
Definition W_adler32_z_x288 : bv 32 := 0x01070733.
Lemma F_adler32_z_x288 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x288)%Z) (bv 64)) : word) = Some W_adler32_z_x288.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x288 : decode_any W_adler32_z_x288 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x28c = adler32_z+0x28c: 00d706b3 *)
Definition W_adler32_z_x28c : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x28c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x28c)%Z) (bv 64)) : word) = Some W_adler32_z_x28c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x28c : decode_any W_adler32_z_x28c = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x290 = adler32_z+0x290:          *)
Definition W_adler32_z_x290 : bv 32 := 0x01170733.
Lemma F_adler32_z_x290 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x290)%Z) (bv 64)) : word) = Some W_adler32_z_x290.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x290 : decode_any W_adler32_z_x290 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x294 = adler32_z+0x294: 00e686b3 *)
Definition W_adler32_z_x294 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x294 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x294)%Z) (bv 64)) : word) = Some W_adler32_z_x294.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x294 : decode_any W_adler32_z_x294 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x298 = adler32_z+0x298:          *)
Definition W_adler32_z_x298 : bv 32 := 0x00570733.
Lemma F_adler32_z_x298 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x298)%Z) (bv 64)) : word) = Some W_adler32_z_x298.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x298 : decode_any W_adler32_z_x298 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x29c = adler32_z+0x29c: 00e686b3 *)
Definition W_adler32_z_x29c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x29c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x29c)%Z) (bv 64)) : word) = Some W_adler32_z_x29c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x29c : decode_any W_adler32_z_x29c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a0 = adler32_z+0x2a0:          *)
Definition W_adler32_z_x2a0 : bv 32 := 0x00670733.
Lemma F_adler32_z_x2a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2a0)%Z) (bv 64)) : word) = Some W_adler32_z_x2a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a0 : decode_any W_adler32_z_x2a0 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a4 = adler32_z+0x2a4: 0047c803 *)
Definition W_adler32_z_x2a4 : bv 32 := 0x0047c803.
Lemma F_adler32_z_x2a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2a4)%Z) (bv 64)) : word) = Some W_adler32_z_x2a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a4 : decode_any W_adler32_z_x2a4 = Some (Load SZ1 false 16 15 4, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2a8 = adler32_z+0x2a8: 0057c883 *)
Definition W_adler32_z_x2a8 : bv 32 := 0x0057c883.
Lemma F_adler32_z_x2a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2a8)%Z) (bv 64)) : word) = Some W_adler32_z_x2a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2a8 : decode_any W_adler32_z_x2a8 = Some (Load SZ1 false 17 15 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2ac = adler32_z+0x2ac: 0067c283 *)
Definition W_adler32_z_x2ac : bv 32 := 0x0067c283.
Lemma F_adler32_z_x2ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2ac)%Z) (bv 64)) : word) = Some W_adler32_z_x2ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ac : decode_any W_adler32_z_x2ac = Some (Load SZ1 false 5 15 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b0 = adler32_z+0x2b0: 0077c303 *)
Definition W_adler32_z_x2b0 : bv 32 := 0x0077c303.
Lemma F_adler32_z_x2b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2b0)%Z) (bv 64)) : word) = Some W_adler32_z_x2b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b0 : decode_any W_adler32_z_x2b0 = Some (Load SZ1 false 6 15 7, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b4 = adler32_z+0x2b4: 00e686b3 *)
Definition W_adler32_z_x2b4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2b4)%Z) (bv 64)) : word) = Some W_adler32_z_x2b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b4 : decode_any W_adler32_z_x2b4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2b8 = adler32_z+0x2b8:          *)
Definition W_adler32_z_x2b8 : bv 32 := 0x01070733.
Lemma F_adler32_z_x2b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2b8)%Z) (bv 64)) : word) = Some W_adler32_z_x2b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2b8 : decode_any W_adler32_z_x2b8 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2bc = adler32_z+0x2bc: 00e686b3 *)
Definition W_adler32_z_x2bc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2bc)%Z) (bv 64)) : word) = Some W_adler32_z_x2bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2bc : decode_any W_adler32_z_x2bc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c0 = adler32_z+0x2c0:          *)
Definition W_adler32_z_x2c0 : bv 32 := 0x01170733.
Lemma F_adler32_z_x2c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2c0)%Z) (bv 64)) : word) = Some W_adler32_z_x2c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c0 : decode_any W_adler32_z_x2c0 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c4 = adler32_z+0x2c4: 00e686b3 *)
Definition W_adler32_z_x2c4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2c4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2c4)%Z) (bv 64)) : word) = Some W_adler32_z_x2c4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c4 : decode_any W_adler32_z_x2c4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2c8 = adler32_z+0x2c8:          *)
Definition W_adler32_z_x2c8 : bv 32 := 0x00570733.
Lemma F_adler32_z_x2c8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2c8)%Z) (bv 64)) : word) = Some W_adler32_z_x2c8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2c8 : decode_any W_adler32_z_x2c8 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2cc = adler32_z+0x2cc: 00e686b3 *)
Definition W_adler32_z_x2cc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2cc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2cc)%Z) (bv 64)) : word) = Some W_adler32_z_x2cc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2cc : decode_any W_adler32_z_x2cc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d0 = adler32_z+0x2d0:          *)
Definition W_adler32_z_x2d0 : bv 32 := 0x00670733.
Lemma F_adler32_z_x2d0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2d0)%Z) (bv 64)) : word) = Some W_adler32_z_x2d0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d0 : decode_any W_adler32_z_x2d0 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d4 = adler32_z+0x2d4: 0087c803 *)
Definition W_adler32_z_x2d4 : bv 32 := 0x0087c803.
Lemma F_adler32_z_x2d4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2d4)%Z) (bv 64)) : word) = Some W_adler32_z_x2d4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d4 : decode_any W_adler32_z_x2d4 = Some (Load SZ1 false 16 15 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2d8 = adler32_z+0x2d8: 0097c883 *)
Definition W_adler32_z_x2d8 : bv 32 := 0x0097c883.
Lemma F_adler32_z_x2d8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2d8)%Z) (bv 64)) : word) = Some W_adler32_z_x2d8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2d8 : decode_any W_adler32_z_x2d8 = Some (Load SZ1 false 17 15 9, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2dc = adler32_z+0x2dc: 00a7c283 *)
Definition W_adler32_z_x2dc : bv 32 := 0x00a7c283.
Lemma F_adler32_z_x2dc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2dc)%Z) (bv 64)) : word) = Some W_adler32_z_x2dc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2dc : decode_any W_adler32_z_x2dc = Some (Load SZ1 false 5 15 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e0 = adler32_z+0x2e0: 00b7c303 *)
Definition W_adler32_z_x2e0 : bv 32 := 0x00b7c303.
Lemma F_adler32_z_x2e0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2e0)%Z) (bv 64)) : word) = Some W_adler32_z_x2e0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e0 : decode_any W_adler32_z_x2e0 = Some (Load SZ1 false 6 15 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e4 = adler32_z+0x2e4: 00e686b3 *)
Definition W_adler32_z_x2e4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2e4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2e4)%Z) (bv 64)) : word) = Some W_adler32_z_x2e4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e4 : decode_any W_adler32_z_x2e4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2e8 = adler32_z+0x2e8:          *)
Definition W_adler32_z_x2e8 : bv 32 := 0x01070733.
Lemma F_adler32_z_x2e8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2e8)%Z) (bv 64)) : word) = Some W_adler32_z_x2e8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2e8 : decode_any W_adler32_z_x2e8 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2ec = adler32_z+0x2ec: 00e686b3 *)
Definition W_adler32_z_x2ec : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2ec : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2ec)%Z) (bv 64)) : word) = Some W_adler32_z_x2ec.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2ec : decode_any W_adler32_z_x2ec = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f0 = adler32_z+0x2f0:          *)
Definition W_adler32_z_x2f0 : bv 32 := 0x01170733.
Lemma F_adler32_z_x2f0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2f0)%Z) (bv 64)) : word) = Some W_adler32_z_x2f0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f0 : decode_any W_adler32_z_x2f0 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f4 = adler32_z+0x2f4: 00e686b3 *)
Definition W_adler32_z_x2f4 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2f4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2f4)%Z) (bv 64)) : word) = Some W_adler32_z_x2f4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f4 : decode_any W_adler32_z_x2f4 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2f8 = adler32_z+0x2f8:          *)
Definition W_adler32_z_x2f8 : bv 32 := 0x00570733.
Lemma F_adler32_z_x2f8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2f8)%Z) (bv 64)) : word) = Some W_adler32_z_x2f8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2f8 : decode_any W_adler32_z_x2f8 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x2fc = adler32_z+0x2fc: 00e686b3 *)
Definition W_adler32_z_x2fc : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x2fc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x2fc)%Z) (bv 64)) : word) = Some W_adler32_z_x2fc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x2fc : decode_any W_adler32_z_x2fc = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x300 = adler32_z+0x300:          *)
Definition W_adler32_z_x300 : bv 32 := 0x00670733.
Lemma F_adler32_z_x300 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x300)%Z) (bv 64)) : word) = Some W_adler32_z_x300.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x300 : decode_any W_adler32_z_x300 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x304 = adler32_z+0x304: 00c7c803 *)
Definition W_adler32_z_x304 : bv 32 := 0x00c7c803.
Lemma F_adler32_z_x304 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x304)%Z) (bv 64)) : word) = Some W_adler32_z_x304.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x304 : decode_any W_adler32_z_x304 = Some (Load SZ1 false 16 15 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x308 = adler32_z+0x308: 00d7c883 *)
Definition W_adler32_z_x308 : bv 32 := 0x00d7c883.
Lemma F_adler32_z_x308 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x308)%Z) (bv 64)) : word) = Some W_adler32_z_x308.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x308 : decode_any W_adler32_z_x308 = Some (Load SZ1 false 17 15 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x30c = adler32_z+0x30c: 00e7c283 *)
Definition W_adler32_z_x30c : bv 32 := 0x00e7c283.
Lemma F_adler32_z_x30c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x30c)%Z) (bv 64)) : word) = Some W_adler32_z_x30c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x30c : decode_any W_adler32_z_x30c = Some (Load SZ1 false 5 15 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x310 = adler32_z+0x310: 00f7c303 *)
Definition W_adler32_z_x310 : bv 32 := 0x00f7c303.
Lemma F_adler32_z_x310 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x310)%Z) (bv 64)) : word) = Some W_adler32_z_x310.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x310 : decode_any W_adler32_z_x310 = Some (Load SZ1 false 6 15 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x314 = adler32_z+0x314: 00e686b3 *)
Definition W_adler32_z_x314 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x314 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x314)%Z) (bv 64)) : word) = Some W_adler32_z_x314.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x314 : decode_any W_adler32_z_x314 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x318 = adler32_z+0x318:          *)
Definition W_adler32_z_x318 : bv 32 := 0x01070733.
Lemma F_adler32_z_x318 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x318)%Z) (bv 64)) : word) = Some W_adler32_z_x318.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x318 : decode_any W_adler32_z_x318 = Some (Op ALU_ADD 14 14 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x31c = adler32_z+0x31c: 00e686b3 *)
Definition W_adler32_z_x31c : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x31c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x31c)%Z) (bv 64)) : word) = Some W_adler32_z_x31c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x31c : decode_any W_adler32_z_x31c = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x320 = adler32_z+0x320:          *)
Definition W_adler32_z_x320 : bv 32 := 0x01170733.
Lemma F_adler32_z_x320 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x320)%Z) (bv 64)) : word) = Some W_adler32_z_x320.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x320 : decode_any W_adler32_z_x320 = Some (Op ALU_ADD 14 14 17, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x324 = adler32_z+0x324: 00e686b3 *)
Definition W_adler32_z_x324 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x324 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x324)%Z) (bv 64)) : word) = Some W_adler32_z_x324.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x324 : decode_any W_adler32_z_x324 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x328 = adler32_z+0x328:          *)
Definition W_adler32_z_x328 : bv 32 := 0x00570733.
Lemma F_adler32_z_x328 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x328)%Z) (bv 64)) : word) = Some W_adler32_z_x328.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x328 : decode_any W_adler32_z_x328 = Some (Op ALU_ADD 14 14 5, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x32c = adler32_z+0x32c: ff060613 *)
Definition W_adler32_z_x32c : bv 32 := 0xff060613.
Lemma F_adler32_z_x32c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x32c)%Z) (bv 64)) : word) = Some W_adler32_z_x32c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x32c : decode_any W_adler32_z_x32c = Some (OpImm ALU_ADD 12 12 4080, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x330 = adler32_z+0x330: 00e686b3 *)
Definition W_adler32_z_x330 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x330 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x330)%Z) (bv 64)) : word) = Some W_adler32_z_x330.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x330 : decode_any W_adler32_z_x330 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x334 = adler32_z+0x334:          *)
Definition W_adler32_z_x334 : bv 32 := 0x00670733.
Lemma F_adler32_z_x334 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x334)%Z) (bv 64)) : word) = Some W_adler32_z_x334.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x334 : decode_any W_adler32_z_x334 = Some (Op ALU_ADD 14 14 6, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x338 = adler32_z+0x338: 00e686b3 *)
Definition W_adler32_z_x338 : bv 32 := 0x00e686b3.
Lemma F_adler32_z_x338 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x338)%Z) (bv 64)) : word) = Some W_adler32_z_x338.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x338 : decode_any W_adler32_z_x338 = Some (Op ALU_ADD 13 13 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x33c = adler32_z+0x33c:          *)
Definition W_adler32_z_x33c : bv 32 := 0x01078793.
Lemma F_adler32_z_x33c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x33c)%Z) (bv 64)) : word) = Some W_adler32_z_x33c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x33c : decode_any W_adler32_z_x33c = Some (OpImm ALU_ADD 15 15 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x340 = adler32_z+0x340: f2c5ece3 *)
Definition W_adler32_z_x340 : bv 32 := 0xf2c5ece3.
Lemma F_adler32_z_x340 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x340)%Z) (bv 64)) : word) = Some W_adler32_z_x340.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x340 : decode_any W_adler32_z_x340 = Some (Branch BC_LTU 11 12 7992, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x344 = adler32_z+0x344:          *)
Definition W_adler32_z_x344 : bv 32 := 0x02060063.
Lemma F_adler32_z_x344 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x344)%Z) (bv 64)) : word) = Some W_adler32_z_x344.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x344 : decode_any W_adler32_z_x344 = Some (Branch BC_EQ 12 0 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x348 = adler32_z+0x348: 00c78633 *)
Definition W_adler32_z_x348 : bv 32 := 0x00c78633.
Lemma F_adler32_z_x348 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x348)%Z) (bv 64)) : word) = Some W_adler32_z_x348.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x348 : decode_any W_adler32_z_x348 = Some (Op ALU_ADD 12 15 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x34c = adler32_z+0x34c: 0007c583 *)
Definition W_adler32_z_x34c : bv 32 := 0x0007c583.
Lemma F_adler32_z_x34c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x34c)%Z) (bv 64)) : word) = Some W_adler32_z_x34c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x34c : decode_any W_adler32_z_x34c = Some (Load SZ1 false 11 15 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x350 = adler32_z+0x350:          *)
Definition W_adler32_z_x350 : bv 32 := 0x00178813.
Lemma F_adler32_z_x350 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x350)%Z) (bv 64)) : word) = Some W_adler32_z_x350.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x350 : decode_any W_adler32_z_x350 = Some (OpImm ALU_ADD 16 15 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x354 = adler32_z+0x354: 00b70733 *)
Definition W_adler32_z_x354 : bv 32 := 0x00b70733.
Lemma F_adler32_z_x354 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x354)%Z) (bv 64)) : word) = Some W_adler32_z_x354.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x354 : decode_any W_adler32_z_x354 = Some (Op ALU_ADD 14 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x358 = adler32_z+0x358: 00d706b3 *)
Definition W_adler32_z_x358 : bv 32 := 0x00d706b3.
Lemma F_adler32_z_x358 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x358)%Z) (bv 64)) : word) = Some W_adler32_z_x358.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x358 : decode_any W_adler32_z_x358 = Some (Op ALU_ADD 13 14 13, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x35c = adler32_z+0x35c:          *)
Definition W_adler32_z_x35c : bv 32 := 0x00080793.
Lemma F_adler32_z_x35c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x35c)%Z) (bv 64)) : word) = Some W_adler32_z_x35c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x35c : decode_any W_adler32_z_x35c = Some (OpImm ALU_ADD 15 16 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x360 = adler32_z+0x360: fec816e3 *)
Definition W_adler32_z_x360 : bv 32 := 0xfec816e3.
Lemma F_adler32_z_x360 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x360)%Z) (bv 64)) : word) = Some W_adler32_z_x360.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x360 : decode_any W_adler32_z_x360 = Some (Branch BC_NE 16 12 8172, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x364 = adler32_z+0x364: eb853503 *)
Definition W_adler32_z_x364 : bv 32 := 0xb1453503.
Lemma F_adler32_z_x364 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x364)%Z) (bv 64)) : word) = Some W_adler32_z_x364.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x364 : decode_any W_adler32_z_x364 = Some (Load SZ8 true 10 10 2836, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x368 = adler32_z+0x368: 02a735b3 *)
Definition W_adler32_z_x368 : bv 32 := 0x02a735b3.
Lemma F_adler32_z_x368 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x368)%Z) (bv 64)) : word) = Some W_adler32_z_x368.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x368 : decode_any W_adler32_z_x368 = Some (Mul M_MULHU 11 14 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x36c = adler32_z+0x36c: 02a6b533 *)
Definition W_adler32_z_x36c : bv 32 := 0x02a6b533.
Lemma F_adler32_z_x36c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x36c)%Z) (bv 64)) : word) = Some W_adler32_z_x36c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x36c : decode_any W_adler32_z_x36c = Some (Mul M_MULHU 10 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x370 = adler32_z+0x370: 40b70633 *)
Definition W_adler32_z_x370 : bv 32 := 0x40b70633.
Lemma F_adler32_z_x370 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x370)%Z) (bv 64)) : word) = Some W_adler32_z_x370.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x370 : decode_any W_adler32_z_x370 = Some (Op ALU_SUB 12 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x374 = adler32_z+0x374:          *)
Definition W_adler32_z_x374 : bv 32 := 0x00165613.
Lemma F_adler32_z_x374 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x374)%Z) (bv 64)) : word) = Some W_adler32_z_x374.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x374 : decode_any W_adler32_z_x374 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x378 = adler32_z+0x378: 00b605b3 *)
Definition W_adler32_z_x378 : bv 32 := 0x00b605b3.
Lemma F_adler32_z_x378 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x378)%Z) (bv 64)) : word) = Some W_adler32_z_x378.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x378 : decode_any W_adler32_z_x378 = Some (Op ALU_ADD 11 12 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x37c = adler32_z+0x37c: 40a68633 *)
Definition W_adler32_z_x37c : bv 32 := 0x40a68633.
Lemma F_adler32_z_x37c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x37c)%Z) (bv 64)) : word) = Some W_adler32_z_x37c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x37c : decode_any W_adler32_z_x37c = Some (Op ALU_SUB 12 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x380 = adler32_z+0x380:          *)
Definition W_adler32_z_x380 : bv 32 := 0x00165613.
Lemma F_adler32_z_x380 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x380)%Z) (bv 64)) : word) = Some W_adler32_z_x380.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x380 : decode_any W_adler32_z_x380 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x384 = adler32_z+0x384: 00a60533 *)
Definition W_adler32_z_x384 : bv 32 := 0x00a60533.
Lemma F_adler32_z_x384 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x384)%Z) (bv 64)) : word) = Some W_adler32_z_x384.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x384 : decode_any W_adler32_z_x384 = Some (Op ALU_ADD 10 12 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x388 = adler32_z+0x388: 00010637 *)
Definition W_adler32_z_x388 : bv 32 := 0x00010637.
Lemma F_adler32_z_x388 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x388)%Z) (bv 64)) : word) = Some W_adler32_z_x388.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x388 : decode_any W_adler32_z_x388 = Some (Lui 12 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x38c = adler32_z+0x38c: ff16061b *)
Definition W_adler32_z_x38c : bv 32 := 0xff16061b.
Lemma F_adler32_z_x38c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x38c)%Z) (bv 64)) : word) = Some W_adler32_z_x38c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x38c : decode_any W_adler32_z_x38c = Some (OpImm32 12 12 4081, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x390 = adler32_z+0x390: 00f5d593 *)
Definition W_adler32_z_x390 : bv 32 := 0x00f5d593.
Lemma F_adler32_z_x390 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x390)%Z) (bv 64)) : word) = Some W_adler32_z_x390.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x390 : decode_any W_adler32_z_x390 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x394 = adler32_z+0x394: 00f55513 *)
Definition W_adler32_z_x394 : bv 32 := 0x00f55513.
Lemma F_adler32_z_x394 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x394)%Z) (bv 64)) : word) = Some W_adler32_z_x394.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x394 : decode_any W_adler32_z_x394 = Some (ShiftImm ALU_SRL 10 10 15, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x398 = adler32_z+0x398: 02c585b3 *)
Definition W_adler32_z_x398 : bv 32 := 0x02c585b3.
Lemma F_adler32_z_x398 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x398)%Z) (bv 64)) : word) = Some W_adler32_z_x398.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x398 : decode_any W_adler32_z_x398 = Some (Mul M_MUL 11 11 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x39c = adler32_z+0x39c: 02c50533 *)
Definition W_adler32_z_x39c : bv 32 := 0x02c50533.
Lemma F_adler32_z_x39c : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x39c)%Z) (bv 64)) : word) = Some W_adler32_z_x39c.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x39c : decode_any W_adler32_z_x39c = Some (Mul M_MUL 10 10 12, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a0 = adler32_z+0x3a0: 40b70733 *)
Definition W_adler32_z_x3a0 : bv 32 := 0x40b70733.
Lemma F_adler32_z_x3a0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3a0)%Z) (bv 64)) : word) = Some W_adler32_z_x3a0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a0 : decode_any W_adler32_z_x3a0 = Some (Op ALU_SUB 14 14 11, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a4 = adler32_z+0x3a4: 40a686b3 *)
Definition W_adler32_z_x3a4 : bv 32 := 0x40a686b3.
Lemma F_adler32_z_x3a4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3a4)%Z) (bv 64)) : word) = Some W_adler32_z_x3a4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a4 : decode_any W_adler32_z_x3a4 = Some (Op ALU_SUB 13 13 10, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3a8 = adler32_z+0x3a8:          *)
Definition W_adler32_z_x3a8 : bv 32 := 0x01069513.
Lemma F_adler32_z_x3a8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3a8)%Z) (bv 64)) : word) = Some W_adler32_z_x3a8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3a8 : decode_any W_adler32_z_x3a8 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3ac = adler32_z+0x3ac: 00e56533 *)
Definition W_adler32_z_x3ac : bv 32 := 0x00e56533.
Lemma F_adler32_z_x3ac : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3ac)%Z) (bv 64)) : word) = Some W_adler32_z_x3ac.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3ac : decode_any W_adler32_z_x3ac = Some (Op ALU_OR 10 10 14, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b0 = adler32_z+0x3b0:          *)
Definition W_adler32_z_x3b0 : bv 32 := 0x01813403.
Lemma F_adler32_z_x3b0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3b0)%Z) (bv 64)) : word) = Some W_adler32_z_x3b0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b0 : decode_any W_adler32_z_x3b0 = Some (Load SZ8 true 8 2 24, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b4 = adler32_z+0x3b4:          *)
Definition W_adler32_z_x3b4 : bv 32 := 0x01013483.
Lemma F_adler32_z_x3b4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3b4)%Z) (bv 64)) : word) = Some W_adler32_z_x3b4.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b4 : decode_any W_adler32_z_x3b4 = Some (Load SZ8 true 9 2 16, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3b8 = adler32_z+0x3b8:          *)
Definition W_adler32_z_x3b8 : bv 32 := 0x00813903.
Lemma F_adler32_z_x3b8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3b8)%Z) (bv 64)) : word) = Some W_adler32_z_x3b8.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3b8 : decode_any W_adler32_z_x3b8 = Some (Load SZ8 true 18 2 8, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3bc = adler32_z+0x3bc:          *)
Definition W_adler32_z_x3bc : bv 32 := 0x02010113.
Lemma F_adler32_z_x3bc : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3bc)%Z) (bv 64)) : word) = Some W_adler32_z_x3bc.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3bc : decode_any W_adler32_z_x3bc = Some (OpImm ALU_ADD 2 2 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32_z + 0x3c0 = adler32_z+0x3c0: 00008067 *)
Definition W_adler32_z_x3c0 : bv 32 := 0x00008067.
Lemma F_adler32_z_x3c0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32_z + 0x3c0)%Z) (bv 64)) : word) = Some W_adler32_z_x3c0.
Proof. vm_refl. Qed.
Lemma D_adler32_z_x3c0 : decode_any W_adler32_z_x3c0 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x0 = adler32+0x0:          *)
Definition W_adler32_x0 : bv 32 := 0x02061613.
Lemma F_adler32_x0 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32 + 0x0)%Z) (bv 64)) : word) = Some W_adler32_x0.
Proof. vm_refl. Qed.
Lemma D_adler32_x0 : decode_any W_adler32_x0 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x4 = adler32+0x4:          *)
Definition W_adler32_x4 : bv 32 := 0x02065613.
Lemma F_adler32_x4 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32 + 0x4)%Z) (bv 64)) : word) = Some W_adler32_x4.
Proof. vm_refl. Qed.
Lemma D_adler32_x4 : decode_any W_adler32_x4 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

(* f_adler32 + 0x8 = adler32+0x8: c35ff06f *)
Definition W_adler32_x8 : bv 32 := 0xc35ff06f.
Lemma F_adler32_x8 : fetch_word Src_zlib_checksum_fuzzer_dsl.M.loaded_segments ((symaddr_as ((SymR2P.s_adler32 + 0x8)%Z) (bv 64)) : word) = Some W_adler32_x8.
Proof. vm_refl. Qed.
Lemma D_adler32_x8 : decode_any W_adler32_x8 = Some (Jal 0 2096180, 4%Z).
Proof. vm_refl. Qed.

