(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/GzW/S1/S0Fuzz_code.v, SHA-256
   33c610eeeb5a7dae0e5f8ab268861a4224389c5c505d7b9ab244932252afe697; only its place in the library is new *)
(* reloc-zl14g5 1ee91ace9ef783dca44ea3ded5c70a72 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (inv3) *)
(* zlib 1.4 (       ,                          ): crc32_z moved         ->         (same size, same code but two
   pc-relative immediates into the crc tables: W_1cb78, W_1cc10); every fetch address is +0x2e4 and every word is
   the 1.4 image's; the lemma NAMES keep 1.3.1's addresses, as the crc walks cite them. *)

From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope bv_scope.

(* [comment removed for export] *)
Local Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

(* [comment removed for export] *)
Definition W_1cb38 : bv 32 := 0x2a058463.
Lemma D_1cb38 : decode_any W_1cb38 = Some (Branch BC_EQ 11 0 680, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb3c : bv 32 := 0xfb010113.
Lemma D_1cb3c : decode_any W_1cb3c = Some (OpImm ALU_ADD 2 2 4016, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb40 : bv 32 := 0x04813423.
Lemma D_1cb40 : decode_any W_1cb40 = Some (Store SZ8 2 8 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb44 : bv 32 := 0x04913023.
Lemma D_1cb44 : decode_any W_1cb44 = Some (Store SZ8 2 9 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb48 : bv 32 := 0x03213c23.
Lemma D_1cb48 : decode_any W_1cb48 = Some (Store SZ8 2 18 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb4c : bv 32 := 0x03313823.
Lemma D_1cb4c : decode_any W_1cb4c = Some (Store SZ8 2 19 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb50 : bv 32 := 0x03413423.
Lemma D_1cb50 : decode_any W_1cb50 = Some (Store SZ8 2 20 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb54 : bv 32 := 0x03513023.
Lemma D_1cb54 : decode_any W_1cb54 = Some (Store SZ8 2 21 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb58 : bv 32 := 0x01613c23.
Lemma D_1cb58 : decode_any W_1cb58 = Some (Store SZ8 2 22 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb5c : bv 32 := 0x01713823.
Lemma D_1cb5c : decode_any W_1cb5c = Some (Store SZ8 2 23 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb60 : bv 32 := 0x01813423.
Lemma D_1cb60 : decode_any W_1cb60 = Some (Store SZ8 2 24 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb64 : bv 32 := 0xfff54513.
Lemma D_1cb64 : decode_any W_1cb64 = Some (OpImm ALU_XOR 10 10 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb68 : bv 32 := 0x01700693.
Lemma D_1cb68 : decode_any W_1cb68 = Some (OpImm ALU_ADD 13 0 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb6c : bv 32 := 0xffff4797.
Lemma D_1cb6c : decode_any W_1cb6c = Some (Auipc 15 1048564, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb70 : bv 32 := 0x02051513.
Lemma D_1cb70 : decode_any W_1cb70 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb74 : bv 32 := 0x02055713.
Lemma D_1cb74 : decode_any W_1cb74 = Some (ShiftImm ALU_SRL 14 10 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb78 : bv 32 := 0xa2878513.
Lemma D_1cb78 : decode_any W_1cb78 = Some (OpImm ALU_ADD 10 15 2600, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb7c : bv 32 := 0x48d66e63.
Lemma D_1cb7c : decode_any W_1cb7c = Some (Branch BC_LTU 12 13 1180, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb80 : bv 32 := 0x0035f693.
Lemma D_1cb80 : decode_any W_1cb80 = Some (OpImm ALU_AND 13 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb84 : bv 32 := 0x04068463.
Lemma D_1cb84 : decode_any W_1cb84 = Some (Branch BC_EQ 13 0 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb88 : bv 32 := 0x00158693.
Lemma D_1cb88 : decode_any W_1cb88 = Some (OpImm ALU_ADD 13 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb8c : bv 32 := 0x00100793.
Lemma D_1cb8c : decode_any W_1cb8c = Some (OpImm ALU_ADD 15 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb90 : bv 32 := 0x0005c803.
Lemma D_1cb90 : decode_any W_1cb90 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb94 : bv 32 := 0x00060893.
Lemma D_1cb94 : decode_any W_1cb94 = Some (OpImm ALU_ADD 17 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb98 : bv 32 := 0x00e84633.
Lemma D_1cb98 : decode_any W_1cb98 = Some (Op ALU_XOR 12 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cb9c : bv 32 := 0x0ff67613.
Lemma D_1cb9c : decode_any W_1cb9c = Some (OpImm ALU_AND 12 12 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cba0 : bv 32 := 0x00261613.
Lemma D_1cba0 : decode_any W_1cba0 = Some (ShiftImm ALU_SLL 12 12 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cba4 : bv 32 := 0x00c50633.
Lemma D_1cba4 : decode_any W_1cba4 = Some (Op ALU_ADD 12 10 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cba8 : bv 32 := 0x00066803.
Lemma D_1cba8 : decode_any W_1cba8 = Some (Load SZ4 false 16 12 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbac : bv 32 := 0xfff88613.
Lemma D_1cbac : decode_any W_1cbac = Some (OpImm ALU_ADD 12 17 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbb0 : bv 32 := 0x00875713.
Lemma D_1cbb0 : decode_any W_1cbb0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbb4 : bv 32 := 0x00158593.
Lemma D_1cbb4 : decode_any W_1cbb4 = Some (OpImm ALU_ADD 11 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbb8 : bv 32 := 0x01074733.
Lemma D_1cbb8 : decode_any W_1cbb8 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbbc : bv 32 := 0x00f88863.
Lemma D_1cbbc : decode_any W_1cbbc = Some (Branch BC_EQ 17 15 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbc0 : bv 32 := 0x0036f813.
Lemma D_1cbc0 : decode_any W_1cbc0 = Some (OpImm ALU_AND 16 13 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbc4 : bv 32 := 0x00168693.
Lemma D_1cbc4 : decode_any W_1cbc4 = Some (OpImm ALU_ADD 13 13 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbc8 : bv 32 := 0xfc0814e3.
Lemma D_1cbc8 : decode_any W_1cbc8 = Some (Branch BC_NE 16 0 8136, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbcc : bv 32 := 0xccccd6b7.
Lemma D_1cbcc : decode_any W_1cbcc = Some (Lui 13 838861, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbd0 : bv 32 := 0xfec00793.
Lemma D_1cbd0 : decode_any W_1cbd0 = Some (OpImm ALU_ADD 15 0 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbd4 : bv 32 := 0xccd6869b.
Lemma D_1cbd4 : decode_any W_1cbd4 = Some (OpImm32 13 13 3277, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbd8 : bv 32 := 0x02069813.
Lemma D_1cbd8 : decode_any W_1cbd8 = Some (ShiftImm ALU_SLL 16 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbdc : bv 32 := 0x010686b3.
Lemma D_1cbdc : decode_any W_1cbdc = Some (Op ALU_ADD 13 13 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbe0 : bv 32 := 0x02d636b3.
Lemma D_1cbe0 : decode_any W_1cbe0 = Some (Mul M_MULHU 13 12 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbe4 : bv 32 := 0x0046d313.
Lemma D_1cbe4 : decode_any W_1cbe4 = Some (ShiftImm ALU_SRL 6 13 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbe8 : bv 32 := 0x00100813.
Lemma D_1cbe8 : decode_any W_1cbe8 = Some (OpImm ALU_ADD 16 0 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbec : bv 32 := 0x02f306b3.
Lemma D_1cbec : decode_any W_1cbec = Some (Mul M_MUL 13 6 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbf0 : bv 32 := 0x1f030c63.
Lemma D_1cbf0 : decode_any W_1cbf0 = Some (Branch BC_EQ 6 16 504, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbf4 : bv 32 := 0x00000793.
Lemma D_1cbf4 : decode_any W_1cbf4 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbf8 : bv 32 := 0x00000813.
Lemma D_1cbf8 : decode_any W_1cbf8 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cbfc : bv 32 := 0x00000293.
Lemma D_1cbfc : decode_any W_1cbfc = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc00 : bv 32 := 0x00000893.
Lemma D_1cc00 : decode_any W_1cc00 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc04 : bv 32 := 0x01400393.
Lemma D_1cc04 : decode_any W_1cc04 = Some (OpImm ALU_ADD 7 0 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc08 : bv 32 := 0xffff4e17.
Lemma D_1cc08 : decode_any W_1cc08 = Some (Auipc 28 1048564, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc0c : bv 32 := 0x02730333.
Lemma D_1cc0c : decode_any W_1cc0c = Some (Mul M_MUL 6 6 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc10 : bv 32 := 0xd8ce0393.
Lemma D_1cc10 : decode_any W_1cc10 = Some (OpImm ALU_ADD 7 28 3468, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc14 : bv 32 := 0x00b30333.
Lemma D_1cc14 : decode_any W_1cc14 = Some (Op ALU_ADD 6 6 11, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc18 : bv 32 := 0x40038e13.
Lemma D_1cc18 : decode_any W_1cc18 = Some (OpImm ALU_ADD 28 7 1024, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc1c : bv 32 := 0x7ff38f13.
Lemma D_1cc1c : decode_any W_1cc1c = Some (OpImm ALU_ADD 30 7 2047, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc20 : bv 32 := 0xfec30313.
Lemma D_1cc20 : decode_any W_1cc20 = Some (OpImm ALU_ADD 6 6 4076, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc24 : bv 32 := 0x001f0e93.
Lemma D_1cc24 : decode_any W_1cc24 = Some (OpImm ALU_ADD 29 30 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc28 : bv 32 := 0x401f0f13.
Lemma D_1cc28 : decode_any W_1cc28 = Some (OpImm ALU_ADD 30 30 1025, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc2c : bv 32 := 0x0005af83.
Lemma D_1cc2c : decode_any W_1cc2c = Some (Load SZ4 true 31 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc30 : bv 32 := 0x0045a403.
Lemma D_1cc30 : decode_any W_1cc30 = Some (Load SZ4 true 8 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc34 : bv 32 := 0x0085a483.
Lemma D_1cc34 : decode_any W_1cc34 = Some (Load SZ4 true 9 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc38 : bv 32 := 0x00c5a903.
Lemma D_1cc38 : decode_any W_1cc38 = Some (Load SZ4 true 18 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc3c : bv 32 := 0x0105a983.
Lemma D_1cc3c : decode_any W_1cc3c = Some (Load SZ4 true 19 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc40 : bv 32 := 0x01458593.
Lemma D_1cc40 : decode_any W_1cc40 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc44 : bv 32 := 0x00efc733.
Lemma D_1cc44 : decode_any W_1cc44 = Some (Op ALU_XOR 14 31 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc48 : bv 32 := 0x005442b3.
Lemma D_1cc48 : decode_any W_1cc48 = Some (Op ALU_XOR 5 8 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc4c : bv 32 := 0x0114c8b3.
Lemma D_1cc4c : decode_any W_1cc4c = Some (Op ALU_XOR 17 9 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc50 : bv 32 := 0x01094833.
Lemma D_1cc50 : decode_any W_1cc50 = Some (Op ALU_XOR 16 18 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc54 : bv 32 := 0x00f9c7b3.
Lemma D_1cc54 : decode_any W_1cc54 = Some (Op ALU_XOR 15 19 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc58 : bv 32 := 0x0ff77f93.
Lemma D_1cc58 : decode_any W_1cc58 = Some (OpImm ALU_AND 31 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc5c : bv 32 := 0x0ff2f413.
Lemma D_1cc5c : decode_any W_1cc5c = Some (OpImm ALU_AND 8 5 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc60 : bv 32 := 0x0ff8f493.
Lemma D_1cc60 : decode_any W_1cc60 = Some (OpImm ALU_AND 9 17 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc64 : bv 32 := 0x0ff87913.
Lemma D_1cc64 : decode_any W_1cc64 = Some (OpImm ALU_AND 18 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc68 : bv 32 := 0x0ff7f993.
Lemma D_1cc68 : decode_any W_1cc68 = Some (OpImm ALU_AND 19 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc6c : bv 32 := 0x00675a13.
Lemma D_1cc6c : decode_any W_1cc6c = Some (ShiftImm ALU_SRL 20 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc70 : bv 32 := 0x0062da93.
Lemma D_1cc70 : decode_any W_1cc70 = Some (ShiftImm ALU_SRL 21 5 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc74 : bv 32 := 0x0068db13.
Lemma D_1cc74 : decode_any W_1cc74 = Some (ShiftImm ALU_SRL 22 17 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc78 : bv 32 := 0x00685b93.
Lemma D_1cc78 : decode_any W_1cc78 = Some (ShiftImm ALU_SRL 23 16 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc7c : bv 32 := 0x0067dc13.
Lemma D_1cc7c : decode_any W_1cc7c = Some (ShiftImm ALU_SRL 24 15 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc80 : bv 32 := 0x002f9f93.
Lemma D_1cc80 : decode_any W_1cc80 = Some (ShiftImm ALU_SLL 31 31 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc84 : bv 32 := 0x00241413.
Lemma D_1cc84 : decode_any W_1cc84 = Some (ShiftImm ALU_SLL 8 8 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc88 : bv 32 := 0x00249493.
Lemma D_1cc88 : decode_any W_1cc88 = Some (ShiftImm ALU_SLL 9 9 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc8c : bv 32 := 0x00291913.
Lemma D_1cc8c : decode_any W_1cc8c = Some (ShiftImm ALU_SLL 18 18 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc90 : bv 32 := 0x00299993.
Lemma D_1cc90 : decode_any W_1cc90 = Some (ShiftImm ALU_SLL 19 19 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc94 : bv 32 := 0x3fca7a13.
Lemma D_1cc94 : decode_any W_1cc94 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc98 : bv 32 := 0x3fcafa93.
Lemma D_1cc98 : decode_any W_1cc98 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cc9c : bv 32 := 0x3fcb7b13.
Lemma D_1cc9c : decode_any W_1cc9c = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cca0 : bv 32 := 0x01f38fb3.
Lemma D_1cca0 : decode_any W_1cca0 = Some (Op ALU_ADD 31 7 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cca4 : bv 32 := 0x00838433.
Lemma D_1cca4 : decode_any W_1cca4 = Some (Op ALU_ADD 8 7 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cca8 : bv 32 := 0x009384b3.
Lemma D_1cca8 : decode_any W_1cca8 = Some (Op ALU_ADD 9 7 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccac : bv 32 := 0x01238933.
Lemma D_1ccac : decode_any W_1ccac = Some (Op ALU_ADD 18 7 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccb0 : bv 32 := 0x013389b3.
Lemma D_1ccb0 : decode_any W_1ccb0 = Some (Op ALU_ADD 19 7 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccb4 : bv 32 := 0x014e0a33.
Lemma D_1ccb4 : decode_any W_1ccb4 = Some (Op ALU_ADD 20 28 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccb8 : bv 32 := 0x015e0ab3.
Lemma D_1ccb8 : decode_any W_1ccb8 = Some (Op ALU_ADD 21 28 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccbc : bv 32 := 0x016e0b33.
Lemma D_1ccbc : decode_any W_1ccbc = Some (Op ALU_ADD 22 28 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccc0 : bv 32 := 0x0009a983.
Lemma D_1ccc0 : decode_any W_1ccc0 = Some (Load SZ4 true 19 19 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccc4 : bv 32 := 0x000a2a03.
Lemma D_1ccc4 : decode_any W_1ccc4 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccc8 : bv 32 := 0x000faf83.
Lemma D_1ccc8 : decode_any W_1ccc8 = Some (Load SZ4 true 31 31 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cccc : bv 32 := 0x00042403.
Lemma D_1cccc : decode_any W_1cccc = Some (Load SZ4 true 8 8 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccd0 : bv 32 := 0x0004a483.
Lemma D_1ccd0 : decode_any W_1ccd0 = Some (Load SZ4 true 9 9 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccd4 : bv 32 := 0x00092903.
Lemma D_1ccd4 : decode_any W_1ccd4 = Some (Load SZ4 true 18 18 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccd8 : bv 32 := 0x000aaa83.
Lemma D_1ccd8 : decode_any W_1ccd8 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccdc : bv 32 := 0x000b2b03.
Lemma D_1ccdc : decode_any W_1ccdc = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cce0 : bv 32 := 0x01fa4fb3.
Lemma D_1cce0 : decode_any W_1cce0 = Some (Op ALU_XOR 31 20 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cce4 : bv 32 := 0x00e75a13.
Lemma D_1cce4 : decode_any W_1cce4 = Some (ShiftImm ALU_SRL 20 14 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cce8 : bv 32 := 0x008ac433.
Lemma D_1cce8 : decode_any W_1cce8 = Some (Op ALU_XOR 8 21 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccec : bv 32 := 0x00e2da93.
Lemma D_1ccec : decode_any W_1ccec = Some (ShiftImm ALU_SRL 21 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccf0 : bv 32 := 0x009b44b3.
Lemma D_1ccf0 : decode_any W_1ccf0 = Some (Op ALU_XOR 9 22 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccf4 : bv 32 := 0x00e8db13.
Lemma D_1ccf4 : decode_any W_1ccf4 = Some (ShiftImm ALU_SRL 22 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccf8 : bv 32 := 0x3fcbfb93.
Lemma D_1ccf8 : decode_any W_1ccf8 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ccfc : bv 32 := 0x3fcc7c13.
Lemma D_1ccfc : decode_any W_1ccfc = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd00 : bv 32 := 0x3fca7a13.
Lemma D_1cd00 : decode_any W_1cd00 = Some (OpImm ALU_AND 20 20 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd04 : bv 32 := 0x3fcafa93.
Lemma D_1cd04 : decode_any W_1cd04 = Some (OpImm ALU_AND 21 21 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd08 : bv 32 := 0x017e0bb3.
Lemma D_1cd08 : decode_any W_1cd08 = Some (Op ALU_ADD 23 28 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd0c : bv 32 := 0x018e0c33.
Lemma D_1cd0c : decode_any W_1cd0c = Some (Op ALU_ADD 24 28 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd10 : bv 32 := 0x014e8a33.
Lemma D_1cd10 : decode_any W_1cd10 = Some (Op ALU_ADD 20 29 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd14 : bv 32 := 0x015e8ab3.
Lemma D_1cd14 : decode_any W_1cd14 = Some (Op ALU_ADD 21 29 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd18 : bv 32 := 0x000bab83.
Lemma D_1cd18 : decode_any W_1cd18 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd1c : bv 32 := 0x000c2c03.
Lemma D_1cd1c : decode_any W_1cd1c = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd20 : bv 32 := 0x000a2a03.
Lemma D_1cd20 : decode_any W_1cd20 = Some (Load SZ4 true 20 20 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd24 : bv 32 := 0x000aaa83.
Lemma D_1cd24 : decode_any W_1cd24 = Some (Load SZ4 true 21 21 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd28 : bv 32 := 0x012bc933.
Lemma D_1cd28 : decode_any W_1cd28 = Some (Op ALU_XOR 18 23 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd2c : bv 32 := 0x00e85b93.
Lemma D_1cd2c : decode_any W_1cd2c = Some (ShiftImm ALU_SRL 23 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd30 : bv 32 := 0x013c49b3.
Lemma D_1cd30 : decode_any W_1cd30 = Some (Op ALU_XOR 19 24 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd34 : bv 32 := 0x00e7dc13.
Lemma D_1cd34 : decode_any W_1cd34 = Some (ShiftImm ALU_SRL 24 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd38 : bv 32 := 0x0187571b.
Lemma D_1cd38 : decode_any W_1cd38 = Some (ShiftImm32 ALU_SRL 14 14 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd3c : bv 32 := 0x0182d29b.
Lemma D_1cd3c : decode_any W_1cd3c = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd40 : bv 32 := 0x0188d89b.
Lemma D_1cd40 : decode_any W_1cd40 = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd44 : bv 32 := 0x0188581b.
Lemma D_1cd44 : decode_any W_1cd44 = Some (ShiftImm32 ALU_SRL 16 16 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd48 : bv 32 := 0x0187d79b.
Lemma D_1cd48 : decode_any W_1cd48 = Some (ShiftImm32 ALU_SRL 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd4c : bv 32 := 0x3fcb7b13.
Lemma D_1cd4c : decode_any W_1cd4c = Some (OpImm ALU_AND 22 22 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd50 : bv 32 := 0x3fcbfb93.
Lemma D_1cd50 : decode_any W_1cd50 = Some (OpImm ALU_AND 23 23 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd54 : bv 32 := 0x3fcc7c13.
Lemma D_1cd54 : decode_any W_1cd54 = Some (OpImm ALU_AND 24 24 1020, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd58 : bv 32 := 0x00271713.
Lemma D_1cd58 : decode_any W_1cd58 = Some (ShiftImm ALU_SLL 14 14 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd5c : bv 32 := 0x00229293.
Lemma D_1cd5c : decode_any W_1cd5c = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd60 : bv 32 := 0x00289893.
Lemma D_1cd60 : decode_any W_1cd60 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd64 : bv 32 := 0x00281813.
Lemma D_1cd64 : decode_any W_1cd64 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd68 : bv 32 := 0x00279793.
Lemma D_1cd68 : decode_any W_1cd68 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd6c : bv 32 := 0x016e8b33.
Lemma D_1cd6c : decode_any W_1cd6c = Some (Op ALU_ADD 22 29 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd70 : bv 32 := 0x017e8bb3.
Lemma D_1cd70 : decode_any W_1cd70 = Some (Op ALU_ADD 23 29 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd74 : bv 32 := 0x018e8c33.
Lemma D_1cd74 : decode_any W_1cd74 = Some (Op ALU_ADD 24 29 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd78 : bv 32 := 0x00ef0733.
Lemma D_1cd78 : decode_any W_1cd78 = Some (Op ALU_ADD 14 30 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd7c : bv 32 := 0x005f02b3.
Lemma D_1cd7c : decode_any W_1cd7c = Some (Op ALU_ADD 5 30 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd80 : bv 32 := 0x011f08b3.
Lemma D_1cd80 : decode_any W_1cd80 = Some (Op ALU_ADD 17 30 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd84 : bv 32 := 0x010f0833.
Lemma D_1cd84 : decode_any W_1cd84 = Some (Op ALU_ADD 16 30 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd88 : bv 32 := 0x00ff07b3.
Lemma D_1cd88 : decode_any W_1cd88 = Some (Op ALU_ADD 15 30 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd8c : bv 32 := 0x000b2b03.
Lemma D_1cd8c : decode_any W_1cd8c = Some (Load SZ4 true 22 22 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd90 : bv 32 := 0x000bab83.
Lemma D_1cd90 : decode_any W_1cd90 = Some (Load SZ4 true 23 23 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd94 : bv 32 := 0x000c2c03.
Lemma D_1cd94 : decode_any W_1cd94 = Some (Load SZ4 true 24 24 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd98 : bv 32 := 0x00072703.
Lemma D_1cd98 : decode_any W_1cd98 = Some (Load SZ4 true 14 14 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cd9c : bv 32 := 0x0002a283.
Lemma D_1cd9c : decode_any W_1cd9c = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cda0 : bv 32 := 0x0008a883.
Lemma D_1cda0 : decode_any W_1cda0 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cda4 : bv 32 := 0x00082803.
Lemma D_1cda4 : decode_any W_1cda4 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cda8 : bv 32 := 0x0007a783.
Lemma D_1cda8 : decode_any W_1cda8 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdac : bv 32 := 0x01474733.
Lemma D_1cdac : decode_any W_1cdac = Some (Op ALU_XOR 14 14 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdb0 : bv 32 := 0x0152c2b3.
Lemma D_1cdb0 : decode_any W_1cdb0 = Some (Op ALU_XOR 5 5 21, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdb4 : bv 32 := 0x0168c8b3.
Lemma D_1cdb4 : decode_any W_1cdb4 = Some (Op ALU_XOR 17 17 22, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdb8 : bv 32 := 0x01784833.
Lemma D_1cdb8 : decode_any W_1cdb8 = Some (Op ALU_XOR 16 16 23, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdbc : bv 32 := 0x0187c7b3.
Lemma D_1cdbc : decode_any W_1cdbc = Some (Op ALU_XOR 15 15 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdc0 : bv 32 := 0x01f74733.
Lemma D_1cdc0 : decode_any W_1cdc0 = Some (Op ALU_XOR 14 14 31, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdc4 : bv 32 := 0x0082c2b3.
Lemma D_1cdc4 : decode_any W_1cdc4 = Some (Op ALU_XOR 5 5 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdc8 : bv 32 := 0x0098c8b3.
Lemma D_1cdc8 : decode_any W_1cdc8 = Some (Op ALU_XOR 17 17 9, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdcc : bv 32 := 0x01284833.
Lemma D_1cdcc : decode_any W_1cdcc = Some (Op ALU_XOR 16 16 18, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdd0 : bv 32 := 0x0137c7b3.
Lemma D_1cdd0 : decode_any W_1cdd0 = Some (Op ALU_XOR 15 15 19, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdd4 : bv 32 := 0xe4659ce3.
Lemma D_1cdd4 : decode_any W_1cdd4 = Some (Branch BC_NE 11 6 7768, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdd8 : bv 32 := 0x00030593.
Lemma D_1cdd8 : decode_any W_1cdd8 = Some (OpImm ALU_ADD 11 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cddc : bv 32 := 0x01c0006f.
Lemma D_1cddc : decode_any W_1cddc = Some (Jal 0 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cde0 : bv 32 := 0x00000513.
Lemma D_1cde0 : decode_any W_1cde0 = Some (OpImm ALU_ADD 10 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cde4 : bv 32 := 0x00008067.
Lemma D_1cde4 : decode_any W_1cde4 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cde8 : bv 32 := 0x00000893.
Lemma D_1cde8 : decode_any W_1cde8 = Some (OpImm ALU_ADD 17 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdec : bv 32 := 0x00000293.
Lemma D_1cdec : decode_any W_1cdec = Some (OpImm ALU_ADD 5 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdf0 : bv 32 := 0x00000813.
Lemma D_1cdf0 : decode_any W_1cdf0 = Some (OpImm ALU_ADD 16 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdf4 : bv 32 := 0x00000793.
Lemma D_1cdf4 : decode_any W_1cdf4 = Some (OpImm ALU_ADD 15 0 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdf8 : bv 32 := 0x0005a303.
Lemma D_1cdf8 : decode_any W_1cdf8 = Some (Load SZ4 true 6 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cdfc : bv 32 := 0x0045a383.
Lemma D_1cdfc : decode_any W_1cdfc = Some (Load SZ4 true 7 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce00 : bv 32 := 0x0085ae03.
Lemma D_1ce00 : decode_any W_1ce00 = Some (Load SZ4 true 28 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce04 : bv 32 := 0x00c5ae83.
Lemma D_1ce04 : decode_any W_1ce04 = Some (Load SZ4 true 29 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce08 : bv 32 := 0x00e34733.
Lemma D_1ce08 : decode_any W_1ce08 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce0c : bv 32 := 0x0ff77313.
Lemma D_1ce0c : decode_any W_1ce0c = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce10 : bv 32 := 0x00231313.
Lemma D_1ce10 : decode_any W_1ce10 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce14 : bv 32 := 0x00650333.
Lemma D_1ce14 : decode_any W_1ce14 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce18 : bv 32 := 0x00032303.
Lemma D_1ce18 : decode_any W_1ce18 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce1c : bv 32 := 0x0087571b.
Lemma D_1ce1c : decode_any W_1ce1c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce20 : bv 32 := 0x00674733.
Lemma D_1ce20 : decode_any W_1ce20 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce24 : bv 32 := 0x0ff77313.
Lemma D_1ce24 : decode_any W_1ce24 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce28 : bv 32 := 0x00231313.
Lemma D_1ce28 : decode_any W_1ce28 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce2c : bv 32 := 0x00650333.
Lemma D_1ce2c : decode_any W_1ce2c = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce30 : bv 32 := 0x00032303.
Lemma D_1ce30 : decode_any W_1ce30 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce34 : bv 32 := 0x0087571b.
Lemma D_1ce34 : decode_any W_1ce34 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce38 : bv 32 := 0x00674733.
Lemma D_1ce38 : decode_any W_1ce38 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce3c : bv 32 := 0x0ff77313.
Lemma D_1ce3c : decode_any W_1ce3c = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce40 : bv 32 := 0x00231313.
Lemma D_1ce40 : decode_any W_1ce40 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce44 : bv 32 := 0x00650333.
Lemma D_1ce44 : decode_any W_1ce44 = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce48 : bv 32 := 0x00032303.
Lemma D_1ce48 : decode_any W_1ce48 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce4c : bv 32 := 0x0087571b.
Lemma D_1ce4c : decode_any W_1ce4c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce50 : bv 32 := 0x00674733.
Lemma D_1ce50 : decode_any W_1ce50 = Some (Op ALU_XOR 14 14 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce54 : bv 32 := 0x0ff77313.
Lemma D_1ce54 : decode_any W_1ce54 = Some (OpImm ALU_AND 6 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce58 : bv 32 := 0x00231313.
Lemma D_1ce58 : decode_any W_1ce58 = Some (ShiftImm ALU_SLL 6 6 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce5c : bv 32 := 0x00650333.
Lemma D_1ce5c : decode_any W_1ce5c = Some (Op ALU_ADD 6 10 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce60 : bv 32 := 0x00032303.
Lemma D_1ce60 : decode_any W_1ce60 = Some (Load SZ4 true 6 6 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce64 : bv 32 := 0x0072c2b3.
Lemma D_1ce64 : decode_any W_1ce64 = Some (Op ALU_XOR 5 5 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce68 : bv 32 := 0x0087571b.
Lemma D_1ce68 : decode_any W_1ce68 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce6c : bv 32 := 0x00e2c733.
Lemma D_1ce6c : decode_any W_1ce6c = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce70 : bv 32 := 0x00e34733.
Lemma D_1ce70 : decode_any W_1ce70 = Some (Op ALU_XOR 14 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce74 : bv 32 := 0x0ff77293.
Lemma D_1ce74 : decode_any W_1ce74 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce78 : bv 32 := 0x00229293.
Lemma D_1ce78 : decode_any W_1ce78 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce7c : bv 32 := 0x005502b3.
Lemma D_1ce7c : decode_any W_1ce7c = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce80 : bv 32 := 0x0002a283.
Lemma D_1ce80 : decode_any W_1ce80 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce84 : bv 32 := 0x0087571b.
Lemma D_1ce84 : decode_any W_1ce84 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce88 : bv 32 := 0x00574733.
Lemma D_1ce88 : decode_any W_1ce88 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce8c : bv 32 := 0x0ff77293.
Lemma D_1ce8c : decode_any W_1ce8c = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce90 : bv 32 := 0x00229293.
Lemma D_1ce90 : decode_any W_1ce90 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce94 : bv 32 := 0x005502b3.
Lemma D_1ce94 : decode_any W_1ce94 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce98 : bv 32 := 0x0002a283.
Lemma D_1ce98 : decode_any W_1ce98 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ce9c : bv 32 := 0x0087571b.
Lemma D_1ce9c : decode_any W_1ce9c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cea0 : bv 32 := 0x00574733.
Lemma D_1cea0 : decode_any W_1cea0 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cea4 : bv 32 := 0x0ff77293.
Lemma D_1cea4 : decode_any W_1cea4 = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cea8 : bv 32 := 0x00229293.
Lemma D_1cea8 : decode_any W_1cea8 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceac : bv 32 := 0x005502b3.
Lemma D_1ceac : decode_any W_1ceac = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceb0 : bv 32 := 0x0002a283.
Lemma D_1ceb0 : decode_any W_1ceb0 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceb4 : bv 32 := 0x0087571b.
Lemma D_1ceb4 : decode_any W_1ceb4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceb8 : bv 32 := 0x00574733.
Lemma D_1ceb8 : decode_any W_1ceb8 = Some (Op ALU_XOR 14 14 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cebc : bv 32 := 0x0ff77293.
Lemma D_1cebc : decode_any W_1cebc = Some (OpImm ALU_AND 5 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cec0 : bv 32 := 0x00229293.
Lemma D_1cec0 : decode_any W_1cec0 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cec4 : bv 32 := 0x005502b3.
Lemma D_1cec4 : decode_any W_1cec4 = Some (Op ALU_ADD 5 10 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cec8 : bv 32 := 0x0002a283.
Lemma D_1cec8 : decode_any W_1cec8 = Some (Load SZ4 true 5 5 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cecc : bv 32 := 0x01c8c8b3.
Lemma D_1cecc : decode_any W_1cecc = Some (Op ALU_XOR 17 17 28, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ced0 : bv 32 := 0x0087571b.
Lemma D_1ced0 : decode_any W_1ced0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ced4 : bv 32 := 0x00e8c733.
Lemma D_1ced4 : decode_any W_1ced4 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ced8 : bv 32 := 0x00e2c733.
Lemma D_1ced8 : decode_any W_1ced8 = Some (Op ALU_XOR 14 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cedc : bv 32 := 0x0ff77893.
Lemma D_1cedc : decode_any W_1cedc = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cee0 : bv 32 := 0x00289893.
Lemma D_1cee0 : decode_any W_1cee0 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cee4 : bv 32 := 0x011508b3.
Lemma D_1cee4 : decode_any W_1cee4 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cee8 : bv 32 := 0x0008a883.
Lemma D_1cee8 : decode_any W_1cee8 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1ceec : bv 32 := 0x0087571b.
Lemma D_1ceec : decode_any W_1ceec = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cef0 : bv 32 := 0x01174733.
Lemma D_1cef0 : decode_any W_1cef0 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cef4 : bv 32 := 0x0ff77893.
Lemma D_1cef4 : decode_any W_1cef4 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cef8 : bv 32 := 0x00289893.
Lemma D_1cef8 : decode_any W_1cef8 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cefc : bv 32 := 0x011508b3.
Lemma D_1cefc : decode_any W_1cefc = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf00 : bv 32 := 0x0008a883.
Lemma D_1cf00 : decode_any W_1cf00 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf04 : bv 32 := 0x0087571b.
Lemma D_1cf04 : decode_any W_1cf04 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf08 : bv 32 := 0x01174733.
Lemma D_1cf08 : decode_any W_1cf08 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf0c : bv 32 := 0x0ff77893.
Lemma D_1cf0c : decode_any W_1cf0c = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf10 : bv 32 := 0x00289893.
Lemma D_1cf10 : decode_any W_1cf10 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf14 : bv 32 := 0x011508b3.
Lemma D_1cf14 : decode_any W_1cf14 = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf18 : bv 32 := 0x0008a883.
Lemma D_1cf18 : decode_any W_1cf18 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf1c : bv 32 := 0x0087571b.
Lemma D_1cf1c : decode_any W_1cf1c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf20 : bv 32 := 0x01174733.
Lemma D_1cf20 : decode_any W_1cf20 = Some (Op ALU_XOR 14 14 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf24 : bv 32 := 0x0ff77893.
Lemma D_1cf24 : decode_any W_1cf24 = Some (OpImm ALU_AND 17 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf28 : bv 32 := 0x00289893.
Lemma D_1cf28 : decode_any W_1cf28 = Some (ShiftImm ALU_SLL 17 17 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf2c : bv 32 := 0x011508b3.
Lemma D_1cf2c : decode_any W_1cf2c = Some (Op ALU_ADD 17 10 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf30 : bv 32 := 0x0008a883.
Lemma D_1cf30 : decode_any W_1cf30 = Some (Load SZ4 true 17 17 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf34 : bv 32 := 0x01d84833.
Lemma D_1cf34 : decode_any W_1cf34 = Some (Op ALU_XOR 16 16 29, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf38 : bv 32 := 0x0087571b.
Lemma D_1cf38 : decode_any W_1cf38 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf3c : bv 32 := 0x00e84733.
Lemma D_1cf3c : decode_any W_1cf3c = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf40 : bv 32 := 0x00e8c733.
Lemma D_1cf40 : decode_any W_1cf40 = Some (Op ALU_XOR 14 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf44 : bv 32 := 0x0ff77813.
Lemma D_1cf44 : decode_any W_1cf44 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf48 : bv 32 := 0x00281813.
Lemma D_1cf48 : decode_any W_1cf48 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf4c : bv 32 := 0x01050833.
Lemma D_1cf4c : decode_any W_1cf4c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf50 : bv 32 := 0x00082803.
Lemma D_1cf50 : decode_any W_1cf50 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf54 : bv 32 := 0x0087571b.
Lemma D_1cf54 : decode_any W_1cf54 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf58 : bv 32 := 0x01074733.
Lemma D_1cf58 : decode_any W_1cf58 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf5c : bv 32 := 0x0ff77813.
Lemma D_1cf5c : decode_any W_1cf5c = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf60 : bv 32 := 0x00281813.
Lemma D_1cf60 : decode_any W_1cf60 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf64 : bv 32 := 0x01050833.
Lemma D_1cf64 : decode_any W_1cf64 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf68 : bv 32 := 0x00082803.
Lemma D_1cf68 : decode_any W_1cf68 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf6c : bv 32 := 0x0087571b.
Lemma D_1cf6c : decode_any W_1cf6c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf70 : bv 32 := 0x01074733.
Lemma D_1cf70 : decode_any W_1cf70 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf74 : bv 32 := 0x0ff77813.
Lemma D_1cf74 : decode_any W_1cf74 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf78 : bv 32 := 0x00281813.
Lemma D_1cf78 : decode_any W_1cf78 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf7c : bv 32 := 0x01050833.
Lemma D_1cf7c : decode_any W_1cf7c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf80 : bv 32 := 0x00082803.
Lemma D_1cf80 : decode_any W_1cf80 = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf84 : bv 32 := 0x0105a883.
Lemma D_1cf84 : decode_any W_1cf84 = Some (Load SZ4 true 17 11 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf88 : bv 32 := 0x0087571b.
Lemma D_1cf88 : decode_any W_1cf88 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf8c : bv 32 := 0x01074733.
Lemma D_1cf8c : decode_any W_1cf8c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf90 : bv 32 := 0x0ff77813.
Lemma D_1cf90 : decode_any W_1cf90 = Some (OpImm ALU_AND 16 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf94 : bv 32 := 0x00281813.
Lemma D_1cf94 : decode_any W_1cf94 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf98 : bv 32 := 0x01050833.
Lemma D_1cf98 : decode_any W_1cf98 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cf9c : bv 32 := 0x00082803.
Lemma D_1cf9c : decode_any W_1cf9c = Some (Load SZ4 true 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfa0 : bv 32 := 0x0117c7b3.
Lemma D_1cfa0 : decode_any W_1cfa0 = Some (Op ALU_XOR 15 15 17, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfa4 : bv 32 := 0x0087571b.
Lemma D_1cfa4 : decode_any W_1cfa4 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfa8 : bv 32 := 0x00e7c733.
Lemma D_1cfa8 : decode_any W_1cfa8 = Some (Op ALU_XOR 14 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfac : bv 32 := 0x00e84733.
Lemma D_1cfac : decode_any W_1cfac = Some (Op ALU_XOR 14 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfb0 : bv 32 := 0x0ff77793.
Lemma D_1cfb0 : decode_any W_1cfb0 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfb4 : bv 32 := 0x00279793.
Lemma D_1cfb4 : decode_any W_1cfb4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfb8 : bv 32 := 0x00f507b3.
Lemma D_1cfb8 : decode_any W_1cfb8 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfbc : bv 32 := 0x0007a783.
Lemma D_1cfbc : decode_any W_1cfbc = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfc0 : bv 32 := 0x0087571b.
Lemma D_1cfc0 : decode_any W_1cfc0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfc4 : bv 32 := 0x00f74733.
Lemma D_1cfc4 : decode_any W_1cfc4 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfc8 : bv 32 := 0x0ff77793.
Lemma D_1cfc8 : decode_any W_1cfc8 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfcc : bv 32 := 0x00279793.
Lemma D_1cfcc : decode_any W_1cfcc = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfd0 : bv 32 := 0x00f507b3.
Lemma D_1cfd0 : decode_any W_1cfd0 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfd4 : bv 32 := 0x0007a783.
Lemma D_1cfd4 : decode_any W_1cfd4 = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfd8 : bv 32 := 0x0087571b.
Lemma D_1cfd8 : decode_any W_1cfd8 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfdc : bv 32 := 0x00f74733.
Lemma D_1cfdc : decode_any W_1cfdc = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfe0 : bv 32 := 0x0ff77793.
Lemma D_1cfe0 : decode_any W_1cfe0 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfe4 : bv 32 := 0x00279793.
Lemma D_1cfe4 : decode_any W_1cfe4 = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfe8 : bv 32 := 0x00f507b3.
Lemma D_1cfe8 : decode_any W_1cfe8 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cfec : bv 32 := 0x0007a783.
Lemma D_1cfec : decode_any W_1cfec = Some (Load SZ4 true 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cff0 : bv 32 := 0x0087571b.
Lemma D_1cff0 : decode_any W_1cff0 = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cff4 : bv 32 := 0x00f74733.
Lemma D_1cff4 : decode_any W_1cff4 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cff8 : bv 32 := 0x0ff77793.
Lemma D_1cff8 : decode_any W_1cff8 = Some (OpImm ALU_AND 15 14 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1cffc : bv 32 := 0x00279793.
Lemma D_1cffc : decode_any W_1cffc = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d000 : bv 32 := 0x00f507b3.
Lemma D_1d000 : decode_any W_1d000 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d004 : bv 32 := 0x0007e783.
Lemma D_1d004 : decode_any W_1d004 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d008 : bv 32 := 0x00c68633.
Lemma D_1d008 : decode_any W_1d008 = Some (Op ALU_ADD 12 13 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d00c : bv 32 := 0x0087571b.
Lemma D_1d00c : decode_any W_1d00c = Some (ShiftImm32 ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d010 : bv 32 := 0x00f74733.
Lemma D_1d010 : decode_any W_1d010 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d014 : bv 32 := 0x01458593.
Lemma D_1d014 : decode_any W_1d014 = Some (OpImm ALU_ADD 11 11 20, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d018 : bv 32 := 0x00800793.
Lemma D_1d018 : decode_any W_1d018 = Some (OpImm ALU_ADD 15 0 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d01c : bv 32 := 0xfff00693.
Lemma D_1d01c : decode_any W_1d01c = Some (OpImm ALU_ADD 13 0 4095, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d020 : bv 32 := 0x10f66a63.
Lemma D_1d020 : decode_any W_1d020 = Some (Branch BC_LTU 12 15 276, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d024 : bv 32 := 0x00700793.
Lemma D_1d024 : decode_any W_1d024 = Some (OpImm ALU_ADD 15 0 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d028 : bv 32 := 0x0005c803.
Lemma D_1d028 : decode_any W_1d028 = Some (Load SZ1 false 16 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d02c : bv 32 := 0x0015c883.
Lemma D_1d02c : decode_any W_1d02c = Some (Load SZ1 false 17 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d030 : bv 32 := 0x0025c283.
Lemma D_1d030 : decode_any W_1d030 = Some (Load SZ1 false 5 11 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d034 : bv 32 := 0x0035c303.
Lemma D_1d034 : decode_any W_1d034 = Some (Load SZ1 false 6 11 3, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d038 : bv 32 := 0x00e84833.
Lemma D_1d038 : decode_any W_1d038 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d03c : bv 32 := 0x0ff87813.
Lemma D_1d03c : decode_any W_1d03c = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d040 : bv 32 := 0x00281813.
Lemma D_1d040 : decode_any W_1d040 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d044 : bv 32 := 0x01050833.
Lemma D_1d044 : decode_any W_1d044 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d048 : bv 32 := 0x00086803.
Lemma D_1d048 : decode_any W_1d048 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d04c : bv 32 := 0x00875713.
Lemma D_1d04c : decode_any W_1d04c = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d050 : bv 32 := 0x01074733.
Lemma D_1d050 : decode_any W_1d050 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d054 : bv 32 := 0x00e8c833.
Lemma D_1d054 : decode_any W_1d054 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d058 : bv 32 := 0x0ff87813.
Lemma D_1d058 : decode_any W_1d058 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d05c : bv 32 := 0x00281813.
Lemma D_1d05c : decode_any W_1d05c = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d060 : bv 32 := 0x01050833.
Lemma D_1d060 : decode_any W_1d060 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d064 : bv 32 := 0x00086803.
Lemma D_1d064 : decode_any W_1d064 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d068 : bv 32 := 0x00875713.
Lemma D_1d068 : decode_any W_1d068 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d06c : bv 32 := 0x01074733.
Lemma D_1d06c : decode_any W_1d06c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d070 : bv 32 := 0x00e2c833.
Lemma D_1d070 : decode_any W_1d070 = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d074 : bv 32 := 0x0ff87813.
Lemma D_1d074 : decode_any W_1d074 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d078 : bv 32 := 0x00281813.
Lemma D_1d078 : decode_any W_1d078 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d07c : bv 32 := 0x01050833.
Lemma D_1d07c : decode_any W_1d07c = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d080 : bv 32 := 0x00086803.
Lemma D_1d080 : decode_any W_1d080 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d084 : bv 32 := 0x00875713.
Lemma D_1d084 : decode_any W_1d084 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d088 : bv 32 := 0x01074733.
Lemma D_1d088 : decode_any W_1d088 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d08c : bv 32 := 0x00e34833.
Lemma D_1d08c : decode_any W_1d08c = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d090 : bv 32 := 0x0ff87813.
Lemma D_1d090 : decode_any W_1d090 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d094 : bv 32 := 0x00281813.
Lemma D_1d094 : decode_any W_1d094 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d098 : bv 32 := 0x01050833.
Lemma D_1d098 : decode_any W_1d098 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d09c : bv 32 := 0x00086803.
Lemma D_1d09c : decode_any W_1d09c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0a0 : bv 32 := 0x00875713.
Lemma D_1d0a0 : decode_any W_1d0a0 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0a4 : bv 32 := 0x01074733.
Lemma D_1d0a4 : decode_any W_1d0a4 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0a8 : bv 32 := 0x0045c803.
Lemma D_1d0a8 : decode_any W_1d0a8 = Some (Load SZ1 false 16 11 4, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0ac : bv 32 := 0x0055c883.
Lemma D_1d0ac : decode_any W_1d0ac = Some (Load SZ1 false 17 11 5, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0b0 : bv 32 := 0x0065c283.
Lemma D_1d0b0 : decode_any W_1d0b0 = Some (Load SZ1 false 5 11 6, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0b4 : bv 32 := 0x0075c303.
Lemma D_1d0b4 : decode_any W_1d0b4 = Some (Load SZ1 false 6 11 7, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0b8 : bv 32 := 0x00e84833.
Lemma D_1d0b8 : decode_any W_1d0b8 = Some (Op ALU_XOR 16 16 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0bc : bv 32 := 0x0ff87813.
Lemma D_1d0bc : decode_any W_1d0bc = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0c0 : bv 32 := 0x00281813.
Lemma D_1d0c0 : decode_any W_1d0c0 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0c4 : bv 32 := 0x01050833.
Lemma D_1d0c4 : decode_any W_1d0c4 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0c8 : bv 32 := 0x00086803.
Lemma D_1d0c8 : decode_any W_1d0c8 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0cc : bv 32 := 0x00875713.
Lemma D_1d0cc : decode_any W_1d0cc = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0d0 : bv 32 := 0x01074733.
Lemma D_1d0d0 : decode_any W_1d0d0 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0d4 : bv 32 := 0x00e8c833.
Lemma D_1d0d4 : decode_any W_1d0d4 = Some (Op ALU_XOR 16 17 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0d8 : bv 32 := 0x0ff87813.
Lemma D_1d0d8 : decode_any W_1d0d8 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0dc : bv 32 := 0x00281813.
Lemma D_1d0dc : decode_any W_1d0dc = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0e0 : bv 32 := 0x01050833.
Lemma D_1d0e0 : decode_any W_1d0e0 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0e4 : bv 32 := 0x00086803.
Lemma D_1d0e4 : decode_any W_1d0e4 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0e8 : bv 32 := 0x00875713.
Lemma D_1d0e8 : decode_any W_1d0e8 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0ec : bv 32 := 0x01074733.
Lemma D_1d0ec : decode_any W_1d0ec = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0f0 : bv 32 := 0x00e2c833.
Lemma D_1d0f0 : decode_any W_1d0f0 = Some (Op ALU_XOR 16 5 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0f4 : bv 32 := 0x0ff87813.
Lemma D_1d0f4 : decode_any W_1d0f4 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0f8 : bv 32 := 0x00281813.
Lemma D_1d0f8 : decode_any W_1d0f8 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d0fc : bv 32 := 0x01050833.
Lemma D_1d0fc : decode_any W_1d0fc = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d100 : bv 32 := 0x00086803.
Lemma D_1d100 : decode_any W_1d100 = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d104 : bv 32 := 0x00875713.
Lemma D_1d104 : decode_any W_1d104 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d108 : bv 32 := 0x01074733.
Lemma D_1d108 : decode_any W_1d108 = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d10c : bv 32 := 0x00e34833.
Lemma D_1d10c : decode_any W_1d10c = Some (Op ALU_XOR 16 6 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d110 : bv 32 := 0x0ff87813.
Lemma D_1d110 : decode_any W_1d110 = Some (OpImm ALU_AND 16 16 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d114 : bv 32 := 0x00281813.
Lemma D_1d114 : decode_any W_1d114 = Some (ShiftImm ALU_SLL 16 16 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d118 : bv 32 := 0x01050833.
Lemma D_1d118 : decode_any W_1d118 = Some (Op ALU_ADD 16 10 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d11c : bv 32 := 0x00086803.
Lemma D_1d11c : decode_any W_1d11c = Some (Load SZ4 false 16 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d120 : bv 32 := 0xff860613.
Lemma D_1d120 : decode_any W_1d120 = Some (OpImm ALU_ADD 12 12 4088, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d124 : bv 32 := 0x00875713.
Lemma D_1d124 : decode_any W_1d124 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d128 : bv 32 := 0x00858593.
Lemma D_1d128 : decode_any W_1d128 = Some (OpImm ALU_ADD 11 11 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d12c : bv 32 := 0x01074733.
Lemma D_1d12c : decode_any W_1d12c = Some (Op ALU_XOR 14 14 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d130 : bv 32 := 0xeec7ece3.
Lemma D_1d130 : decode_any W_1d130 = Some (Branch BC_LTU 15 12 7928, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d134 : bv 32 := 0x0206d693.
Lemma D_1d134 : decode_any W_1d134 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d138 : bv 32 := 0x02060a63.
Lemma D_1d138 : decode_any W_1d138 = Some (Branch BC_EQ 12 0 52, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d13c : bv 32 := 0x00c58633.
Lemma D_1d13c : decode_any W_1d13c = Some (Op ALU_ADD 12 11 12, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d140 : bv 32 := 0x0005c783.
Lemma D_1d140 : decode_any W_1d140 = Some (Load SZ1 false 15 11 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d144 : bv 32 := 0x00e7c7b3.
Lemma D_1d144 : decode_any W_1d144 = Some (Op ALU_XOR 15 15 14, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d148 : bv 32 := 0x0ff7f793.
Lemma D_1d148 : decode_any W_1d148 = Some (OpImm ALU_AND 15 15 255, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d14c : bv 32 := 0x00279793.
Lemma D_1d14c : decode_any W_1d14c = Some (ShiftImm ALU_SLL 15 15 2, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d150 : bv 32 := 0x00f507b3.
Lemma D_1d150 : decode_any W_1d150 = Some (Op ALU_ADD 15 10 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d154 : bv 32 := 0x0007e783.
Lemma D_1d154 : decode_any W_1d154 = Some (Load SZ4 false 15 15 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d158 : bv 32 := 0x00875713.
Lemma D_1d158 : decode_any W_1d158 = Some (ShiftImm ALU_SRL 14 14 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d15c : bv 32 := 0x00158813.
Lemma D_1d15c : decode_any W_1d15c = Some (OpImm ALU_ADD 16 11 1, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d160 : bv 32 := 0x00f74733.
Lemma D_1d160 : decode_any W_1d160 = Some (Op ALU_XOR 14 14 15, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d164 : bv 32 := 0x00080593.
Lemma D_1d164 : decode_any W_1d164 = Some (OpImm ALU_ADD 11 16 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d168 : bv 32 := 0xfcc81ce3.
Lemma D_1d168 : decode_any W_1d168 = Some (Branch BC_NE 16 12 8152, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d16c : bv 32 := 0x00d74533.
Lemma D_1d16c : decode_any W_1d16c = Some (Op ALU_XOR 10 14 13, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d170 : bv 32 := 0x04813403.
Lemma D_1d170 : decode_any W_1d170 = Some (Load SZ8 true 8 2 72, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d174 : bv 32 := 0x04013483.
Lemma D_1d174 : decode_any W_1d174 = Some (Load SZ8 true 9 2 64, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d178 : bv 32 := 0x03813903.
Lemma D_1d178 : decode_any W_1d178 = Some (Load SZ8 true 18 2 56, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d17c : bv 32 := 0x03013983.
Lemma D_1d17c : decode_any W_1d17c = Some (Load SZ8 true 19 2 48, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d180 : bv 32 := 0x02813a03.
Lemma D_1d180 : decode_any W_1d180 = Some (Load SZ8 true 20 2 40, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d184 : bv 32 := 0x02013a83.
Lemma D_1d184 : decode_any W_1d184 = Some (Load SZ8 true 21 2 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d188 : bv 32 := 0x01813b03.
Lemma D_1d188 : decode_any W_1d188 = Some (Load SZ8 true 22 2 24, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d18c : bv 32 := 0x01013b83.
Lemma D_1d18c : decode_any W_1d18c = Some (Load SZ8 true 23 2 16, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d190 : bv 32 := 0x00813c03.
Lemma D_1d190 : decode_any W_1d190 = Some (Load SZ8 true 24 2 8, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d194 : bv 32 := 0x05010113.
Lemma D_1d194 : decode_any W_1d194 = Some (OpImm ALU_ADD 2 2 80, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d198 : bv 32 := 0x00008067.
Lemma D_1d198 : decode_any W_1d198 = Some (Jalr 0 1 0, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d19c : bv 32 := 0x02061613.
Lemma D_1d19c : decode_any W_1d19c = Some (ShiftImm ALU_SLL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d1a0 : bv 32 := 0x02065613.
Lemma D_1d1a0 : decode_any W_1d1a0 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z).
Proof. vm_refl. Qed.

Definition W_1d1a4 : bv 32 := 0x995ff06f.
Lemma D_1d1a4 : decode_any W_1d1a4 = Some (Jal 0 2095508, 4%Z).
Proof. vm_refl. Qed.
