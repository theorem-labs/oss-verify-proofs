(* REGEN r1 (                                  ,           ): every entry regenerated at the r2 plain image by
   symbol plus offset (SymR2P.s_<fn> + <off>, rs2's form), word from the pinned r2 twin,         facts by Rocq's own
   is_ecall / decode_any; the entry names and the statement shapes are the generated text's. *)
(* AUTO-GENERATED decode cache:           gen (md5         ), pc-risk -- DO NOT EDIT BY HAND; regenerate.
   Spec:                                                                                       (md5         ): 451 instructions in 1 functions
   Table:                                                                                         (md5         ; build the DELIVERED plain image (the issued program + patch 17b); decode cache made at the delivered image (pc-inflate           ))
   Image:                                                                                                                                       (md5         )
   Segs:   Src_zlib_checksum_fuzzer_dsl.M.loaded_segments
   Names:  <fn>_x<off> = the instruction at the table's f_<fn> + 0x<off> (never a raw address), so a walk
   citing a fact survives any build where fn's code is unchanged (           fdiff SAME / MOVED).
   Every word is the memimage's (RiscvSemantics.fetch_word); every decode is Rocq's own decode_any,
   re-checked by vm_compute when this file compiles.
   Style i6u (chunk 0 of 1): RF_<n> : fetch_word R_segs (w64 PC) = Some WORD; RE_<n> : is_ecall WORD = ..
   ; RD_<n> : decode_any WORD = Some (..). Dispatch by pc: i6p_code.Rfd pc k.
*)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From Stdlib Require Import NArith ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require Import ZStep.
Import ListNotations.
Open Scope bv_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition R_segs : list Segment := Src_zlib_checksum_fuzzer_dsl.M.loaded_segments.
End FXG.
Global Strategy 200 [R_segs].

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* inflate_table+0x0 *)
Lemma RF_inflate_table_x0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x0)%Z)) : word) = Some 4093706515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x0 : is_ecall 4093706515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x0 : decode_any 4093706515 = Some (OpImm ALU_ADD 2 2 3904, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4 *)
Lemma RF_inflate_table_x4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4)%Z)) : word) = Some 168901667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4 : is_ecall 168901667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4 : decode_any 168901667 = Some (Store SZ8 2 1 184, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8 *)
Lemma RF_inflate_table_x8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x8)%Z)) : word) = Some 176240675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8 : is_ecall 176240675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8 : decode_any 176240675 = Some (Store SZ8 2 8 176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc *)
Lemma RF_inflate_table_xc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xc)%Z)) : word) = Some 177288227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc : is_ecall 177288227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc : decode_any 177288227 = Some (Store SZ8 2 9 168, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x10 *)
Lemma RF_inflate_table_x10 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x10)%Z)) : word) = Some 186724387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x10 : is_ecall 186724387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x10 : decode_any 186724387 = Some (Store SZ8 2 18 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x14 *)
Lemma RF_inflate_table_x14 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x14)%Z)) : word) = Some 154221603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x14 : is_ecall 154221603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x14 : decode_any 154221603 = Some (Store SZ8 2 19 152, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x18 *)
Lemma RF_inflate_table_x18 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x18)%Z)) : word) = Some 155269155. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x18 : is_ecall 155269155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x18 : decode_any 155269155 = Some (Store SZ8 2 20 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c *)
Lemma RF_inflate_table_x1c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1c)%Z)) : word) = Some 156316707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c : is_ecall 156316707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c : decode_any 156316707 = Some (Store SZ8 2 21 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x20 *)
Lemma RF_inflate_table_x20 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x20)%Z)) : word) = Some 157364259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x20 : is_ecall 157364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x20 : decode_any 157364259 = Some (Store SZ8 2 22 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x24 *)
Lemma RF_inflate_table_x24 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x24)%Z)) : word) = Some 124861475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x24 : is_ecall 124861475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x24 : decode_any 124861475 = Some (Store SZ8 2 23 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x28 *)
Lemma RF_inflate_table_x28 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x28)%Z)) : word) = Some 125909027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x28 : is_ecall 125909027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x28 : decode_any 125909027 = Some (Store SZ8 2 24 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c *)
Lemma RF_inflate_table_x2c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2c)%Z)) : word) = Some 126956579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c : is_ecall 126956579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c : decode_any 126956579 = Some (Store SZ8 2 25 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x30 *)
Lemma RF_inflate_table_x30 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x30)%Z)) : word) = Some 128004131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x30 : is_ecall 128004131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x30 : decode_any 128004131 = Some (Store SZ8 2 26 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x34 *)
Lemma RF_inflate_table_x34 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x34)%Z)) : word) = Some 95501347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x34 : is_ecall 95501347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x34 : decode_any 95501347 = Some (Store SZ8 2 27 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x38 *)
Lemma RF_inflate_table_x38 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x38)%Z)) : word) = Some 33635363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x38 : is_ecall 33635363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x38 : decode_any 33635363 = Some (Store SZ8 2 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c *)
Lemma RF_inflate_table_x3c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3c)%Z)) : word) = Some 67186723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c : is_ecall 67186723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c : decode_any 67186723 = Some (Store SZ8 2 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x40 *)
Lemma RF_inflate_table_x40 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x40)%Z)) : word) = Some 67187747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x40 : is_ecall 67187747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x40 : decode_any 67187747 = Some (Store SZ8 2 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x44 *)
Lemma RF_inflate_table_x44 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x44)%Z)) : word) = Some 67188771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x44 : is_ecall 67188771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x44 : decode_any 67188771 = Some (Store SZ8 2 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x48 *)
Lemma RF_inflate_table_x48 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x48)%Z)) : word) = Some 67503715. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x48 : is_ecall 67503715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x48 : decode_any 67503715 = Some (Branch BC_EQ 12 0 76, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c *)
Lemma RF_inflate_table_x4c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4c)%Z)) : word) = Some 33953811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c : is_ecall 33953811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c : decode_any 33953811 = Some (ShiftImm ALU_SLL 16 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x50 *)
Lemma RF_inflate_table_x50 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x50)%Z)) : word) = Some 33052691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x50 : is_ecall 33052691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x50 : decode_any 33052691 = Some (ShiftImm ALU_SRL 16 16 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x54 *)
Lemma RF_inflate_table_x54 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x54)%Z)) : word) = Some 17139763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x54 : is_ecall 17139763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x54 : decode_any 17139763 = Some (Op ALU_ADD 16 11 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x58 *)
Lemma RF_inflate_table_x58 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x58)%Z)) : word) = Some 58787987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x58 : is_ecall 58787987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x58 : decode_any 58787987 = Some (OpImm ALU_ADD 17 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c *)
Lemma RF_inflate_table_x5c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5c)%Z)) : word) = Some 361107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c : is_ecall 361107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c : decode_any 361107 = Some (OpImm ALU_ADD 5 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x60 *)
Lemma RF_inflate_table_x60 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x60)%Z)) : word) = Some 185091. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x60 : is_ecall 185091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x60 : decode_any 185091 = Some (Load SZ2 false 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x64 *)
Lemma RF_inflate_table_x64 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x64)%Z)) : word) = Some 2261651. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x64 : is_ecall 2261651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x64 : decode_any 2261651 = Some (OpImm ALU_ADD 5 5 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x68 *)
Lemma RF_inflate_table_x68 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x68)%Z)) : word) = Some 1250067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x68 : is_ecall 1250067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x68 : decode_any 1250067 = Some (ShiftImm ALU_SLL 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c *)
Lemma RF_inflate_table_x6c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6c)%Z)) : word) = Some 6849331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c : is_ecall 6849331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c : decode_any 6849331 = Some (Op ALU_ADD 6 17 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x70 *)
Lemma RF_inflate_table_x70 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x70)%Z)) : word) = Some 201603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x70 : is_ecall 201603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x70 : decode_any 201603 = Some (Load SZ2 true 7 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x74 *)
Lemma RF_inflate_table_x74 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x74)%Z)) : word) = Some 1278867. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x74 : is_ecall 1278867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x74 : decode_any 1278867 = Some (OpImm ALU_ADD 7 7 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x78 *)
Lemma RF_inflate_table_x78 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x78)%Z)) : word) = Some 7540771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x78 : is_ecall 7540771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x78 : decode_any 7540771 = Some (Store SZ2 6 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7c *)
Lemma RF_inflate_table_x7c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x7c)%Z)) : word) = Some 4278358755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7c : is_ecall 4278358755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7c : decode_any 4278358755 = Some (Branch BC_NE 5 16 8164, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x80 *)
Lemma RF_inflate_table_x80 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x80)%Z)) : word) = Some 90264451. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x80 : is_ecall 90264451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x80 : decode_any 90264451 = Some (Load SZ2 false 7 2 86, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x84 *)
Lemma RF_inflate_table_x84 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x84)%Z)) : word) = Some 469123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x84 : is_ecall 469123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x84 : decode_any 469123 = Some (Load SZ4 true 17 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x88 *)
Lemma RF_inflate_table_x88 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x88)%Z)) : word) = Some 231523. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x88 : is_ecall 231523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x88 : decode_any 231523 = Some (Branch BC_EQ 7 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8c *)
Lemma RF_inflate_table_x8c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x8c)%Z)) : word) = Some 15729299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8c : is_ecall 15729299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8c : decode_any 15729299 = Some (OpImm ALU_ADD 5 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x90 *)
Lemma RF_inflate_table_x90 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x90)%Z)) : word) = Some 276824175. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x90 : is_ecall 276824175 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x90 : decode_any 276824175 = Some (Jal 0 264, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x94 *)
Lemma RF_inflate_table_x94 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x94)%Z)) : word) = Some 469123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x94 : is_ecall 469123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x94 : decode_any 469123 = Some (Load SZ4 true 17 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x98 *)
Lemma RF_inflate_table_x98 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x98)%Z)) : word) = Some 88168451. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x98 : is_ecall 88168451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x98 : decode_any 88168451 = Some (Load SZ2 false 16 2 84, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x9c *)
Lemma RF_inflate_table_x9c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x9c)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x9c : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x9c : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xa0 *)
Lemma RF_inflate_table_xa0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xa0)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xa0 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xa0 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xa4 *)
Lemma RF_inflate_table_xa4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xa4)%Z)) : word) = Some 14680723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xa4 : is_ecall 14680723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xa4 : decode_any 14680723 = Some (OpImm ALU_ADD 5 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xa8 *)
Lemma RF_inflate_table_xa8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xa8)%Z)) : word) = Some 251658351. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xa8 : is_ecall 251658351 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xa8 : decode_any 251658351 = Some (Jal 0 240, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xac *)
Lemma RF_inflate_table_xac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xac)%Z)) : word) = Some 86071299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xac : is_ecall 86071299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xac : decode_any 86071299 = Some (Load SZ2 false 16 2 82, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xb0 *)
Lemma RF_inflate_table_xb0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xb0)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xb0 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xb0 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xb4 *)
Lemma RF_inflate_table_xb4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xb4)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xb4 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xb4 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xb8 *)
Lemma RF_inflate_table_xb8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xb8)%Z)) : word) = Some 13632147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xb8 : is_ecall 13632147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xb8 : decode_any 13632147 = Some (OpImm ALU_ADD 5 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xbc *)
Lemma RF_inflate_table_xbc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xbc)%Z)) : word) = Some 230686831. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xbc : is_ecall 230686831 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xbc : decode_any 230686831 = Some (Jal 0 220, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc0 *)
Lemma RF_inflate_table_xc0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xc0)%Z)) : word) = Some 83974147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc0 : is_ecall 83974147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc0 : decode_any 83974147 = Some (Load SZ2 false 16 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc4 *)
Lemma RF_inflate_table_xc4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xc4)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc4 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc4 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc8 *)
Lemma RF_inflate_table_xc8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xc8)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc8 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc8 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xcc *)
Lemma RF_inflate_table_xcc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xcc)%Z)) : word) = Some 12583571. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xcc : is_ecall 12583571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xcc : decode_any 12583571 = Some (OpImm ALU_ADD 5 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xd0 *)
Lemma RF_inflate_table_xd0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xd0)%Z)) : word) = Some 209715311. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xd0 : is_ecall 209715311 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xd0 : decode_any 209715311 = Some (Jal 0 200, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xd4 *)
Lemma RF_inflate_table_xd4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xd4)%Z)) : word) = Some 81876995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xd4 : is_ecall 81876995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xd4 : decode_any 81876995 = Some (Load SZ2 false 16 2 78, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xd8 *)
Lemma RF_inflate_table_xd8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xd8)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xd8 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xd8 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xdc *)
Lemma RF_inflate_table_xdc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xdc)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xdc : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xdc : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xe0 *)
Lemma RF_inflate_table_xe0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xe0)%Z)) : word) = Some 11534995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xe0 : is_ecall 11534995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xe0 : decode_any 11534995 = Some (OpImm ALU_ADD 5 0 11, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xe4 *)
Lemma RF_inflate_table_xe4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xe4)%Z)) : word) = Some 188743791. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xe4 : is_ecall 188743791 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xe4 : decode_any 188743791 = Some (Jal 0 180, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xe8 *)
Lemma RF_inflate_table_xe8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xe8)%Z)) : word) = Some 79779843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xe8 : is_ecall 79779843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xe8 : decode_any 79779843 = Some (Load SZ2 false 16 2 76, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xec *)
Lemma RF_inflate_table_xec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xec)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xec : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xec : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xf0 *)
Lemma RF_inflate_table_xf0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xf0)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xf0 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xf0 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xf4 *)
Lemma RF_inflate_table_xf4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xf4)%Z)) : word) = Some 10486419. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xf4 : is_ecall 10486419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xf4 : decode_any 10486419 = Some (OpImm ALU_ADD 5 0 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xf8 *)
Lemma RF_inflate_table_xf8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xf8)%Z)) : word) = Some 167772271. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xf8 : is_ecall 167772271 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xf8 : decode_any 167772271 = Some (Jal 0 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xfc *)
Lemma RF_inflate_table_xfc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0xfc)%Z)) : word) = Some 77682691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xfc : is_ecall 77682691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xfc : decode_any 77682691 = Some (Load SZ2 false 16 2 74, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x100 *)
Lemma RF_inflate_table_x100 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x100)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x100 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x100 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x104 *)
Lemma RF_inflate_table_x104 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x104)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x104 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x104 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x108 *)
Lemma RF_inflate_table_x108 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x108)%Z)) : word) = Some 9437843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x108 : is_ecall 9437843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x108 : decode_any 9437843 = Some (OpImm ALU_ADD 5 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x10c *)
Lemma RF_inflate_table_x10c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x10c)%Z)) : word) = Some 146800751. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x10c : is_ecall 146800751 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x10c : decode_any 146800751 = Some (Jal 0 140, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x110 *)
Lemma RF_inflate_table_x110 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x110)%Z)) : word) = Some 75585539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x110 : is_ecall 75585539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x110 : decode_any 75585539 = Some (Load SZ2 false 16 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x114 *)
Lemma RF_inflate_table_x114 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x114)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x114 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x114 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x118 *)
Lemma RF_inflate_table_x118 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x118)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x118 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x118 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x11c *)
Lemma RF_inflate_table_x11c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x11c)%Z)) : word) = Some 8389267. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x11c : is_ecall 8389267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x11c : decode_any 8389267 = Some (OpImm ALU_ADD 5 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x120 *)
Lemma RF_inflate_table_x120 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x120)%Z)) : word) = Some 125829231. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x120 : is_ecall 125829231 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x120 : decode_any 125829231 = Some (Jal 0 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x124 *)
Lemma RF_inflate_table_x124 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x124)%Z)) : word) = Some 73488387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x124 : is_ecall 73488387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x124 : decode_any 73488387 = Some (Load SZ2 false 16 2 70, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x128 *)
Lemma RF_inflate_table_x128 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x128)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x128 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x128 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x12c *)
Lemma RF_inflate_table_x12c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x12c)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x12c : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x12c : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x130 *)
Lemma RF_inflate_table_x130 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x130)%Z)) : word) = Some 7340691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x130 : is_ecall 7340691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x130 : decode_any 7340691 = Some (OpImm ALU_ADD 5 0 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x134 *)
Lemma RF_inflate_table_x134 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x134)%Z)) : word) = Some 104857711. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x134 : is_ecall 104857711 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x134 : decode_any 104857711 = Some (Jal 0 100, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x138 *)
Lemma RF_inflate_table_x138 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x138)%Z)) : word) = Some 71391235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x138 : is_ecall 71391235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x138 : decode_any 71391235 = Some (Load SZ2 false 16 2 68, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x13c *)
Lemma RF_inflate_table_x13c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x13c)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x13c : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x13c : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x140 *)
Lemma RF_inflate_table_x140 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x140)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x140 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x140 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x144 *)
Lemma RF_inflate_table_x144 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x144)%Z)) : word) = Some 6292115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x144 : is_ecall 6292115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x144 : decode_any 6292115 = Some (OpImm ALU_ADD 5 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x148 *)
Lemma RF_inflate_table_x148 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x148)%Z)) : word) = Some 83886191. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x148 : is_ecall 83886191 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x148 : decode_any 83886191 = Some (Jal 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x14c *)
Lemma RF_inflate_table_x14c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x14c)%Z)) : word) = Some 69294083. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x14c : is_ecall 69294083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x14c : decode_any 69294083 = Some (Load SZ2 false 16 2 66, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x150 *)
Lemma RF_inflate_table_x150 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x150)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x150 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x150 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x154 *)
Lemma RF_inflate_table_x154 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x154)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x154 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x154 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x158 *)
Lemma RF_inflate_table_x158 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x158)%Z)) : word) = Some 5243539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x158 : is_ecall 5243539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x158 : decode_any 5243539 = Some (OpImm ALU_ADD 5 0 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x15c *)
Lemma RF_inflate_table_x15c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x15c)%Z)) : word) = Some 62914671. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x15c : is_ecall 62914671 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x15c : decode_any 62914671 = Some (Jal 0 60, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x160 *)
Lemma RF_inflate_table_x160 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x160)%Z)) : word) = Some 67196931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x160 : is_ecall 67196931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x160 : decode_any 67196931 = Some (Load SZ2 false 16 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x164 *)
Lemma RF_inflate_table_x164 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x164)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x164 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x164 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x168 *)
Lemma RF_inflate_table_x168 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x168)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x168 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x168 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x16c *)
Lemma RF_inflate_table_x16c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x16c)%Z)) : word) = Some 4194963. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x16c : is_ecall 4194963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x16c : decode_any 4194963 = Some (OpImm ALU_ADD 5 0 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x170 *)
Lemma RF_inflate_table_x170 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x170)%Z)) : word) = Some 41943151. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x170 : is_ecall 41943151 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x170 : decode_any 41943151 = Some (Jal 0 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x174 *)
Lemma RF_inflate_table_x174 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x174)%Z)) : word) = Some 65099779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x174 : is_ecall 65099779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x174 : decode_any 65099779 = Some (Load SZ2 false 16 2 62, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x178 *)
Lemma RF_inflate_table_x178 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x178)%Z)) : word) = Some 526435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x178 : is_ecall 526435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x178 : decode_any 526435 = Some (Branch BC_EQ 16 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x17c *)
Lemma RF_inflate_table_x17c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x17c)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x17c : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x17c : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x180 *)
Lemma RF_inflate_table_x180 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x180)%Z)) : word) = Some 3146387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x180 : is_ecall 3146387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x180 : decode_any 3146387 = Some (OpImm ALU_ADD 5 0 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x184 *)
Lemma RF_inflate_table_x184 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x184)%Z)) : word) = Some 20971631. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x184 : is_ecall 20971631 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x184 : decode_any 20971631 = Some (Jal 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x188 *)
Lemma RF_inflate_table_x188 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x188)%Z)) : word) = Some 63002627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x188 : is_ecall 63002627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x188 : decode_any 63002627 = Some (Load SZ2 false 16 2 60, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x18c *)
Lemma RF_inflate_table_x18c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x18c)%Z)) : word) = Some 1376257123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x18c : is_ecall 1376257123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x18c : decode_any 1376257123 = Some (Branch BC_EQ 16 0 1320, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x190 *)
Lemma RF_inflate_table_x190 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x190)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x190 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x190 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x194 *)
Lemma RF_inflate_table_x194 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x194)%Z)) : word) = Some 2097811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x194 : is_ecall 2097811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x194 : decode_any 2097811 = Some (OpImm ALU_ADD 5 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x198 *)
Lemma RF_inflate_table_x198 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x198)%Z)) : word) = Some 5825635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x198 : is_ecall 5825635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x198 : decode_any 5825635 = Some (Branch BC_LTU 17 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x19c *)
Lemma RF_inflate_table_x19c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x19c)%Z)) : word) = Some 166035. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x19c : is_ecall 166035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x19c : decode_any 166035 = Some (OpImm ALU_ADD 17 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1a0 *)
Lemma RF_inflate_table_x1a0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1a0)%Z)) : word) = Some 60885011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1a0 : is_ecall 60885011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1a0 : decode_any 60885011 = Some (OpImm ALU_ADD 16 2 58, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1a4 *)
Lemma RF_inflate_table_x1a4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1a4)%Z)) : word) = Some 4294086291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1a4 : is_ecall 4294086291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1a4 : decode_any 4294086291 = Some (OpImm ALU_ADD 29 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1a8 *)
Lemma RF_inflate_table_x1a8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1a8)%Z)) : word) = Some 1052179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1a8 : is_ecall 1052179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1a8 : decode_any 1052179 = Some (OpImm ALU_ADD 28 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1ac *)
Lemma RF_inflate_table_x1ac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1ac)%Z)) : word) = Some 1049363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1ac : is_ecall 1049363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1ac : decode_any 1049363 = Some (OpImm ALU_ADD 6 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1b0 *)
Lemma RF_inflate_table_x1b0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1b0)%Z)) : word) = Some 548611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1b0 : is_ecall 548611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1b0 : decode_any 548611 = Some (Load SZ2 false 30 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1b4 *)
Lemma RF_inflate_table_x1b4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1b4)%Z)) : word) = Some 990307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1b4 : is_ecall 990307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1b4 : decode_any 990307 = Some (Branch BC_NE 30 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1b8 *)
Lemma RF_inflate_table_x1b8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1b8)%Z)) : word) = Some 1245979. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1b8 : is_ecall 1245979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1b8 : decode_any 1245979 = Some (OpImm32 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1bc *)
Lemma RF_inflate_table_x1bc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1bc)%Z)) : word) = Some 4294872723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1bc : is_ecall 4294872723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1bc : decode_any 4294872723 = Some (OpImm ALU_ADD 29 29 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c0 *)
Lemma RF_inflate_table_x1c0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1c0)%Z)) : word) = Some 2623507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c0 : is_ecall 2623507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c0 : decode_any 2623507 = Some (OpImm ALU_ADD 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c4 *)
Lemma RF_inflate_table_x1c4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1c4)%Z)) : word) = Some 4262368995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c4 : is_ecall 4262368995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c4 : decode_any 4262368995 = Some (Branch BC_NE 29 0 8172, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c8 *)
Lemma RF_inflate_table_x1c8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1c8)%Z)) : word) = Some 164627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c8 : is_ecall 164627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c8 : decode_any 164627 = Some (OpImm ALU_ADD 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1cc *)
Lemma RF_inflate_table_x1cc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1cc)%Z)) : word) = Some 18048099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1cc : is_ecall 18048099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1cc : decode_any 18048099 = Some (Branch BC_LTU 6 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1d0 *)
Lemma RF_inflate_table_x1d0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1d0)%Z)) : word) = Some 198803. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1d0 : is_ecall 198803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1d0 : decode_any 198803 = Some (OpImm ALU_ADD 17 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1d4 *)
Lemma RF_inflate_table_x1d4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1d4)%Z)) : word) = Some 60907139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1d4 : is_ecall 60907139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1d4 : decode_any 60907139 = Some (Load SZ2 false 29 2 58, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1d8 *)
Lemma RF_inflate_table_x1d8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1d8)%Z)) : word) = Some 2101011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1d8 : is_ecall 2101011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1d8 : decode_any 2101011 = Some (OpImm ALU_ADD 30 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1dc *)
Lemma RF_inflate_table_x1dc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1dc)%Z)) : word) = Some 4293920787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1dc : is_ecall 4293920787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1dc : decode_any 4293920787 = Some (OpImm ALU_ADD 16 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1e0 *)
Lemma RF_inflate_table_x1e0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1e0)%Z)) : word) = Some 1239378531. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1e0 : is_ecall 1239378531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1e0 : decode_any 1239378531 = Some (Branch BC_LTU 30 29 1172, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1e4 *)
Lemma RF_inflate_table_x1e4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1e4)%Z)) : word) = Some 2006931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1e4 : is_ecall 2006931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1e4 : decode_any 2006931 = Some (ShiftImm ALU_SLL 31 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1e8 *)
Lemma RF_inflate_table_x1e8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1e8)%Z)) : word) = Some 4195347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1e8 : is_ecall 4195347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1e8 : decode_any 4195347 = Some (OpImm ALU_ADD 8 0 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1ec *)
Lemma RF_inflate_table_x1ec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1ec)%Z)) : word) = Some 63004419. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1ec : is_ecall 63004419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1ec : decode_any 63004419 = Some (Load SZ2 false 30 2 60, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1f0 *)
Lemma RF_inflate_table_x1f0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1f0)%Z)) : word) = Some 1106513851. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1f0 : is_ecall 1106513851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1f0 : decode_any 1106513851 = Some (Op32 ALU_SUB 31 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1f4 *)
Lemma RF_inflate_table_x1f4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1f4)%Z)) : word) = Some 51355539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1f4 : is_ecall 51355539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1f4 : decode_any 51355539 = Some (ShiftImm ALU_SLL 31 31 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1f8 *)
Lemma RF_inflate_table_x1f8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1f8)%Z)) : word) = Some 51371923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1f8 : is_ecall 51371923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1f8 : decode_any 51371923 = Some (ShiftImm ALU_SRL 31 31 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1fc *)
Lemma RF_inflate_table_x1fc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x1fc)%Z)) : word) = Some 1106215987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1fc : is_ecall 1106215987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1fc : decode_any 1106215987 = Some (Op ALU_SUB 8 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x200 *)
Lemma RF_inflate_table_x200 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x200)%Z)) : word) = Some 1174686307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x200 : is_ecall 1174686307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x200 : decode_any 1174686307 = Some (Branch BC_LT 8 0 1140, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x204 *)
Lemma RF_inflate_table_x204 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x204)%Z)) : word) = Some 65101699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x204 : is_ecall 65101699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x204 : decode_any 65101699 = Some (Load SZ2 false 31 2 62, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x208 *)
Lemma RF_inflate_table_x208 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x208)%Z)) : word) = Some 1315859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x208 : is_ecall 1315859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x208 : decode_any 1315859 = Some (ShiftImm ALU_SLL 8 8 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x20c *)
Lemma RF_inflate_table_x20c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x20c)%Z)) : word) = Some 1106511027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x20c : is_ecall 1106511027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x20c : decode_any 1106511027 = Some (Op ALU_SUB 9 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x210 *)
Lemma RF_inflate_table_x210 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x210)%Z)) : word) = Some 1174717027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x210 : is_ecall 1174717027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x210 : decode_any 1174717027 = Some (Branch BC_LT 9 0 1124, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x214 *)
Lemma RF_inflate_table_x214 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x214)%Z)) : word) = Some 67195907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x214 : is_ecall 67195907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x214 : decode_any 67195907 = Some (Load SZ2 false 8 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x218 *)
Lemma RF_inflate_table_x218 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x218)%Z)) : word) = Some 1348755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x218 : is_ecall 1348755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x218 : decode_any 1348755 = Some (ShiftImm ALU_SLL 9 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x21c *)
Lemma RF_inflate_table_x21c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x21c)%Z)) : word) = Some 1082427699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x21c : is_ecall 1082427699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x21c : decode_any 1082427699 = Some (Op ALU_SUB 18 9 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x220 *)
Lemma RF_inflate_table_x220 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x220)%Z)) : word) = Some 1141459555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x220 : is_ecall 1141459555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x220 : decode_any 1141459555 = Some (Branch BC_LT 18 0 1108, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x224 *)
Lemma RF_inflate_table_x224 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x224)%Z)) : word) = Some 69293187. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x224 : is_ecall 69293187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x224 : decode_any 69293187 = Some (Load SZ2 false 9 2 66, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x228 *)
Lemma RF_inflate_table_x228 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x228)%Z)) : word) = Some 1644819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x228 : is_ecall 1644819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x228 : decode_any 1644819 = Some (ShiftImm ALU_SLL 18 18 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x22c *)
Lemma RF_inflate_table_x22c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x22c)%Z)) : word) = Some 1083771315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x22c : is_ecall 1083771315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x22c : decode_any 1083771315 = Some (Op ALU_SUB 19 18 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x230 *)
Lemma RF_inflate_table_x230 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x230)%Z)) : word) = Some 1141490275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x230 : is_ecall 1141490275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x230 : decode_any 1141490275 = Some (Branch BC_LT 19 0 1092, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x234 *)
Lemma RF_inflate_table_x234 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x234)%Z)) : word) = Some 71391491. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x234 : is_ecall 71391491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x234 : decode_any 71391491 = Some (Load SZ2 false 18 2 68, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x238 *)
Lemma RF_inflate_table_x238 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x238)%Z)) : word) = Some 1677715. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x238 : is_ecall 1677715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x238 : decode_any 1677715 = Some (ShiftImm ALU_SLL 19 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x23c *)
Lemma RF_inflate_table_x23c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x23c)%Z)) : word) = Some 1093241395. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x23c : is_ecall 1093241395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x23c : decode_any 1093241395 = Some (Op ALU_SUB 20 19 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x240 *)
Lemma RF_inflate_table_x240 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x240)%Z)) : word) = Some 1107970659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x240 : is_ecall 1107970659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x240 : decode_any 1107970659 = Some (Branch BC_LT 20 0 1076, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x244 *)
Lemma RF_inflate_table_x244 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x244)%Z)) : word) = Some 73488771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x244 : is_ecall 73488771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x244 : decode_any 73488771 = Some (Load SZ2 false 19 2 70, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x248 *)
Lemma RF_inflate_table_x248 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x248)%Z)) : word) = Some 1710611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x248 : is_ecall 1710611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x248 : decode_any 1710611 = Some (ShiftImm ALU_SLL 20 20 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x24c *)
Lemma RF_inflate_table_x24c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x24c)%Z)) : word) = Some 1094322867. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x24c : is_ecall 1094322867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x24c : decode_any 1094322867 = Some (Op ALU_SUB 21 20 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x250 *)
Lemma RF_inflate_table_x250 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x250)%Z)) : word) = Some 1108001379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x250 : is_ecall 1108001379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x250 : decode_any 1108001379 = Some (Branch BC_LT 21 0 1060, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x254 *)
Lemma RF_inflate_table_x254 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x254)%Z)) : word) = Some 75586051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x254 : is_ecall 75586051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x254 : decode_any 75586051 = Some (Load SZ2 false 20 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x258 *)
Lemma RF_inflate_table_x258 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x258)%Z)) : word) = Some 1743507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x258 : is_ecall 1743507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x258 : decode_any 1743507 = Some (ShiftImm ALU_SLL 21 21 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x25c *)
Lemma RF_inflate_table_x25c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x25c)%Z)) : word) = Some 1095404339. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x25c : is_ecall 1095404339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x25c : decode_any 1095404339 = Some (Op ALU_SUB 22 21 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x260 *)
Lemma RF_inflate_table_x260 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x260)%Z)) : word) = Some 1074481763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x260 : is_ecall 1074481763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x260 : decode_any 1074481763 = Some (Branch BC_LT 22 0 1044, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x264 *)
Lemma RF_inflate_table_x264 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x264)%Z)) : word) = Some 77683331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x264 : is_ecall 77683331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x264 : decode_any 77683331 = Some (Load SZ2 false 21 2 74, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x268 *)
Lemma RF_inflate_table_x268 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x268)%Z)) : word) = Some 1776403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x268 : is_ecall 1776403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x268 : decode_any 1776403 = Some (ShiftImm ALU_SLL 22 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x26c *)
Lemma RF_inflate_table_x26c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x26c)%Z)) : word) = Some 1096485811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x26c : is_ecall 1096485811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x26c : decode_any 1096485811 = Some (Op ALU_SUB 23 22 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x270 *)
Lemma RF_inflate_table_x270 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x270)%Z)) : word) = Some 1074512483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x270 : is_ecall 1074512483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x270 : decode_any 1074512483 = Some (Branch BC_LT 23 0 1028, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x274 *)
Lemma RF_inflate_table_x274 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x274)%Z)) : word) = Some 79780611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x274 : is_ecall 79780611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x274 : decode_any 79780611 = Some (Load SZ2 false 22 2 76, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x278 *)
Lemma RF_inflate_table_x278 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x278)%Z)) : word) = Some 1809299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x278 : is_ecall 1809299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x278 : decode_any 1809299 = Some (ShiftImm ALU_SLL 23 23 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x27c *)
Lemma RF_inflate_table_x27c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x27c)%Z)) : word) = Some 1097567291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x27c : is_ecall 1097567291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x27c : decode_any 1097567291 = Some (Op32 ALU_SUB 24 23 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x280 *)
Lemma RF_inflate_table_x280 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x280)%Z)) : word) = Some 1040992867. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x280 : is_ecall 1040992867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x280 : decode_any 1040992867 = Some (Branch BC_LT 24 0 1012, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x284 *)
Lemma RF_inflate_table_x284 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x284)%Z)) : word) = Some 81877891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x284 : is_ecall 81877891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x284 : decode_any 81877891 = Some (Load SZ2 false 23 2 78, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x288 *)
Lemma RF_inflate_table_x288 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x288)%Z)) : word) = Some 1842195. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x288 : is_ecall 1842195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x288 : decode_any 1842195 = Some (ShiftImm ALU_SLL 24 24 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x28c *)
Lemma RF_inflate_table_x28c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x28c)%Z)) : word) = Some 1098648763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x28c : is_ecall 1098648763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x28c : decode_any 1098648763 = Some (Op32 ALU_SUB 25 24 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x290 *)
Lemma RF_inflate_table_x290 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x290)%Z)) : word) = Some 1041023587. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x290 : is_ecall 1041023587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x290 : decode_any 1041023587 = Some (Branch BC_LT 25 0 996, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x294 *)
Lemma RF_inflate_table_x294 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x294)%Z)) : word) = Some 83975171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x294 : is_ecall 83975171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x294 : decode_any 83975171 = Some (Load SZ2 false 24 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x298 *)
Lemma RF_inflate_table_x298 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x298)%Z)) : word) = Some 1875091. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x298 : is_ecall 1875091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x298 : decode_any 1875091 = Some (ShiftImm ALU_SLL 25 25 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x29c *)
Lemma RF_inflate_table_x29c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x29c)%Z)) : word) = Some 1099730235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x29c : is_ecall 1099730235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x29c : decode_any 1099730235 = Some (Op32 ALU_SUB 26 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2a0 *)
Lemma RF_inflate_table_x2a0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2a0)%Z)) : word) = Some 1007503971. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2a0 : is_ecall 1007503971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2a0 : decode_any 1007503971 = Some (Branch BC_LT 26 0 980, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2a4 *)
Lemma RF_inflate_table_x2a4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2a4)%Z)) : word) = Some 86072451. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2a4 : is_ecall 86072451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2a4 : decode_any 86072451 = Some (Load SZ2 false 25 2 82, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2a8 *)
Lemma RF_inflate_table_x2a8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2a8)%Z)) : word) = Some 1907987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2a8 : is_ecall 1907987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2a8 : decode_any 1907987 = Some (ShiftImm ALU_SLL 26 26 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2ac *)
Lemma RF_inflate_table_x2ac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2ac)%Z)) : word) = Some 1100811707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2ac : is_ecall 1100811707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2ac : decode_any 1100811707 = Some (Op32 ALU_SUB 27 26 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2b0 *)
Lemma RF_inflate_table_x2b0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2b0)%Z)) : word) = Some 1007534691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2b0 : is_ecall 1007534691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2b0 : decode_any 1007534691 = Some (Branch BC_LT 27 0 964, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2b4 *)
Lemma RF_inflate_table_x2b4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2b4)%Z)) : word) = Some 88169731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2b4 : is_ecall 88169731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2b4 : decode_any 88169731 = Some (Load SZ2 false 26 2 84, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2b8 *)
Lemma RF_inflate_table_x2b8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2b8)%Z)) : word) = Some 1940883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2b8 : is_ecall 1940883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2b8 : decode_any 1940883 = Some (ShiftImm ALU_SLL 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2bc *)
Lemma RF_inflate_table_x2bc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2bc)%Z)) : word) = Some 1101893051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2bc : is_ecall 1101893051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2bc : decode_any 1101893051 = Some (Op32 ALU_SUB 27 27 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c0 *)
Lemma RF_inflate_table_x2c0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2c0)%Z)) : word) = Some 973982307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c0 : is_ecall 973982307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c0 : decode_any 973982307 = Some (Branch BC_LT 27 0 948, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c4 *)
Lemma RF_inflate_table_x2c4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2c4)%Z)) : word) = Some 1940891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c4 : is_ecall 1940891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c4 : decode_any 1940891 = Some (ShiftImm32 ALU_SLL 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c8 *)
Lemma RF_inflate_table_x2c8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2c8)%Z)) : word) = Some 981329507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c8 : is_ecall 981329507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c8 : decode_any 981329507 = Some (Branch BC_LTU 27 7 940, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2cc *)
Lemma RF_inflate_table_x2cc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2cc)%Z)) : word) = Some 8226915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2cc : is_ecall 8226915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2cc : decode_any 8226915 = Some (Branch BC_EQ 27 7 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2d0 *)
Lemma RF_inflate_table_x2d0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2d0)%Z)) : word) = Some 1389459. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2d0 : is_ecall 1389459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2d0 : decode_any 1389459 = Some (OpImm ALU_SLTU 7 10 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2d4 *)
Lemma RF_inflate_table_x2d4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2d4)%Z)) : word) = Some 29615027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2d4 : is_ecall 29615027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2d4 : decode_any 29615027 = Some (Op ALU_OR 7 7 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2d8 *)
Lemma RF_inflate_table_x2d8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2d8)%Z)) : word) = Some 939761251. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2d8 : is_ecall 939761251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2d8 : decode_any 939761251 = Some (Branch BC_NE 7 0 924, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2dc *)
Lemma RF_inflate_table_x2dc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2dc)%Z)) : word) = Some 31395635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2dc : is_ecall 31395635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2dc : decode_any 31395635 = Some (Op ALU_ADD 30 30 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2e0 *)
Lemma RF_inflate_table_x2e0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2e0)%Z)) : word) = Some 32477107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2e0 : is_ecall 32477107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2e0 : decode_any 32477107 = Some (Op ALU_ADD 31 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2e4 *)
Lemma RF_inflate_table_x2e4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2e4)%Z)) : word) = Some 72995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2e4 : is_ecall 72995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2e4 : decode_any 72995 = Some (Store SZ2 2 0 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2e8 *)
Lemma RF_inflate_table_x2e8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2e8)%Z)) : word) = Some 30481955. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2e8 : is_ecall 30481955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2e8 : decode_any 30481955 = Some (Store SZ2 2 29 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2ec *)
Lemma RF_inflate_table_x2ec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2ec)%Z)) : word) = Some 31530787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2ec : is_ecall 31530787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2ec : decode_any 31530787 = Some (Store SZ2 2 30 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2f0 *)
Lemma RF_inflate_table_x2f0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2f0)%Z)) : word) = Some 66129955. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2f0 : is_ecall 66129955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2f0 : decode_any 66129955 = Some (Store SZ2 2 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2f4 *)
Lemma RF_inflate_table_x2f4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2f4)%Z)) : word) = Some 32772019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2f4 : is_ecall 32772019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2f4 : decode_any 32772019 = Some (Op ALU_ADD 31 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2f8 *)
Lemma RF_inflate_table_x2f8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2f8)%Z)) : word) = Some 32801971. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2f8 : is_ecall 32801971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2f8 : decode_any 32801971 = Some (Op ALU_ADD 9 9 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2fc *)
Lemma RF_inflate_table_x2fc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x2fc)%Z)) : word) = Some 10029363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2fc : is_ecall 10029363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2fc : decode_any 10029363 = Some (Op ALU_ADD 18 18 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x300 *)
Lemma RF_inflate_table_x300 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x300)%Z)) : word) = Some 19499443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x300 : is_ecall 19499443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x300 : decode_any 19499443 = Some (Op ALU_ADD 19 19 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x304 *)
Lemma RF_inflate_table_x304 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x304)%Z)) : word) = Some 66130211. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x304 : is_ecall 66130211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x304 : decode_any 66130211 = Some (Store SZ2 2 31 34, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x308 *)
Lemma RF_inflate_table_x308 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x308)%Z)) : word) = Some 43061795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x308 : is_ecall 43061795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x308 : decode_any 43061795 = Some (Store SZ2 2 9 36, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x30c *)
Lemma RF_inflate_table_x30c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x30c)%Z)) : word) = Some 52499235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x30c : is_ecall 52499235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x30c : decode_any 52499235 = Some (Store SZ2 2 18 38, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x310 *)
Lemma RF_inflate_table_x310 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x310)%Z)) : word) = Some 53548067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x310 : is_ecall 53548067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x310 : decode_any 53548067 = Some (Store SZ2 2 19 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x314 *)
Lemma RF_inflate_table_x314 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x314)%Z)) : word) = Some 20580787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x314 : is_ecall 20580787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x314 : decode_any 20580787 = Some (Op ALU_ADD 19 20 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x318 *)
Lemma RF_inflate_table_x318 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x318)%Z)) : word) = Some 20613811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x318 : is_ecall 20613811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x318 : decode_any 20613811 = Some (Op ALU_ADD 21 21 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x31c *)
Lemma RF_inflate_table_x31c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x31c)%Z)) : word) = Some 22743859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x31c : is_ecall 22743859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x31c : decode_any 22743859 = Some (Op ALU_ADD 22 22 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x320 *)
Lemma RF_inflate_table_x320 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x320)%Z)) : word) = Some 23825331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x320 : is_ecall 23825331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x320 : decode_any 23825331 = Some (Op ALU_ADD 23 23 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x324 *)
Lemma RF_inflate_table_x324 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x324)%Z)) : word) = Some 53548323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x324 : is_ecall 53548323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x324 : decode_any 53548323 = Some (Store SZ2 2 19 42, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x328 *)
Lemma RF_inflate_table_x328 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x328)%Z)) : word) = Some 55645731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x328 : is_ecall 55645731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x328 : decode_any 55645731 = Some (Store SZ2 2 21 44, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x32c *)
Lemma RF_inflate_table_x32c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x32c)%Z)) : word) = Some 56694563. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x32c : is_ecall 56694563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x32c : decode_any 56694563 = Some (Store SZ2 2 22 46, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x330 *)
Lemma RF_inflate_table_x330 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x330)%Z)) : word) = Some 57743395. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x330 : is_ecall 57743395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x330 : decode_any 57743395 = Some (Store SZ2 2 23 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x334 *)
Lemma RF_inflate_table_x334 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x334)%Z)) : word) = Some 24906675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x334 : is_ecall 24906675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x334 : decode_any 24906675 = Some (Op ALU_ADD 23 24 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x338 *)
Lemma RF_inflate_table_x338 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x338)%Z)) : word) = Some 24939699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x338 : is_ecall 24939699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x338 : decode_any 24939699 = Some (Op ALU_ADD 25 25 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x33c *)
Lemma RF_inflate_table_x33c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x33c)%Z)) : word) = Some 27069747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x33c : is_ecall 27069747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x33c : decode_any 27069747 = Some (Op ALU_ADD 26 26 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x340 *)
Lemma RF_inflate_table_x340 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x340)%Z)) : word) = Some 57743651. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x340 : is_ecall 57743651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x340 : decode_any 57743651 = Some (Store SZ2 2 23 50, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x344 *)
Lemma RF_inflate_table_x344 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x344)%Z)) : word) = Some 59841059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x344 : is_ecall 59841059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x344 : decode_any 59841059 = Some (Store SZ2 2 25 52, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x348 *)
Lemma RF_inflate_table_x348 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x348)%Z)) : word) = Some 60889891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x348 : is_ecall 60889891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x348 : decode_any 60889891 = Some (Store SZ2 2 26 54, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x34c *)
Lemma RF_inflate_table_x34c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x34c)%Z)) : word) = Some 67504739. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x34c : is_ecall 67504739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x34c : decode_any 67504739 = Some (Branch BC_EQ 12 0 84, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x350 *)
Lemma RF_inflate_table_x350 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x350)%Z)) : word) = Some 2067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x350 : is_ecall 2067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x350 : decode_any 2067 = Some (OpImm ALU_ADD 16 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x354 *)
Lemma RF_inflate_table_x354 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x354)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x354 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x354 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x358 *)
Lemma RF_inflate_table_x358 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x358)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x358 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x358 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x35c *)
Lemma RF_inflate_table_x35c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x35c)%Z)) : word) = Some 25232275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x35c : is_ecall 25232275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x35c : decode_any 25232275 = Some (OpImm ALU_ADD 7 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x360 *)
Lemma RF_inflate_table_x360 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x360)%Z)) : word) = Some 364051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x360 : is_ecall 364051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x360 : decode_any 364051 = Some (OpImm ALU_ADD 28 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x364 *)
Lemma RF_inflate_table_x364 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x364)%Z)) : word) = Some 16777327. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x364 : is_ecall 16777327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x364 : decode_any 16777327 = Some (Jal 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x368 *)
Lemma RF_inflate_table_x368 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x368)%Z)) : word) = Some 1574931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x368 : is_ecall 1574931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x368 : decode_any 1574931 = Some (OpImm ALU_ADD 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x36c *)
Lemma RF_inflate_table_x36c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x36c)%Z)) : word) = Some 3018259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x36c : is_ecall 3018259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x36c : decode_any 3018259 = Some (OpImm ALU_ADD 28 28 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x370 *)
Lemma RF_inflate_table_x370 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x370)%Z)) : word) = Some 50727011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x370 : is_ecall 50727011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x370 : decode_any 50727011 = Some (Branch BC_EQ 12 16 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x374 *)
Lemma RF_inflate_table_x374 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x374)%Z)) : word) = Some 941699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x374 : is_ecall 941699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x374 : decode_any 941699 = Some (Load SZ2 false 29 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x378 *)
Lemma RF_inflate_table_x378 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x378)%Z)) : word) = Some 4262365411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x378 : is_ecall 4262365411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x378 : decode_any 4262365411 = Some (Branch BC_EQ 29 0 8176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x37c *)
Lemma RF_inflate_table_x37c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x37c)%Z)) : word) = Some 2006675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x37c : is_ecall 2006675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x37c : decode_any 2006675 = Some (ShiftImm ALU_SLL 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x380 *)
Lemma RF_inflate_table_x380 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x380)%Z)) : word) = Some 30641843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x380 : is_ecall 30641843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x380 : decode_any 30641843 = Some (Op ALU_ADD 29 7 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x384 *)
Lemma RF_inflate_table_x384 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x384)%Z)) : word) = Some 974595. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x384 : is_ecall 974595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x384 : decode_any 974595 = Some (Load SZ2 false 30 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x388 *)
Lemma RF_inflate_table_x388 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x388)%Z)) : word) = Some 2035603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x388 : is_ecall 2035603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x388 : decode_any 2035603 = Some (OpImm ALU_ADD 31 30 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x38c *)
Lemma RF_inflate_table_x38c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x38c)%Z)) : word) = Some 2039571. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x38c : is_ecall 2039571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x38c : decode_any 2039571 = Some (ShiftImm ALU_SLL 30 30 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x390 *)
Lemma RF_inflate_table_x390 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x390)%Z)) : word) = Some 33460259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x390 : is_ecall 33460259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x390 : decode_any 33460259 = Some (Store SZ2 29 31 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x394 *)
Lemma RF_inflate_table_x394 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x394)%Z)) : word) = Some 31952691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x394 : is_ecall 31952691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x394 : decode_any 31952691 = Some (Op ALU_ADD 30 15 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x398 *)
Lemma RF_inflate_table_x398 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x398)%Z)) : word) = Some 17764387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x398 : is_ecall 17764387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x398 : decode_any 17764387 = Some (Store SZ2 30 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x39c *)
Lemma RF_inflate_table_x39c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x39c)%Z)) : word) = Some 4242534511. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x39c : is_ecall 4242534511 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x39c : decode_any 4242534511 = Some (Jal 0 2097100, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3a0 *)
Lemma RF_inflate_table_x3a0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3a0)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3a0 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3a0 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3a4 *)
Lemma RF_inflate_table_x3a4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3a4)%Z)) : word) = Some 80022115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3a4 : is_ecall 80022115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3a4 : decode_any 80022115 = Some (Branch BC_EQ 10 12 84, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3a8 *)
Lemma RF_inflate_table_x3a8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3a8)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3a8 : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3a8 : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3ac *)
Lemma RF_inflate_table_x3ac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3ac)%Z)) : word) = Some 50659427. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3ac : is_ecall 50659427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3ac : decode_any 50659427 = Some (Branch BC_EQ 10 16 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3b0 *)
Lemma RF_inflate_table_x3b0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3b0)%Z)) : word) = Some 100998243. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3b0 : is_ecall 100998243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3b0 : decode_any 100998243 = Some (Branch BC_NE 10 0 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3b4 *)
Lemma RF_inflate_table_x3b4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3b4)%Z)) : word) = Some 78883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3b4 : is_ecall 78883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3b4 : decode_any 78883 = Some (Store SZ8 2 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3b8 *)
Lemma RF_inflate_table_x3b8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3b8)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3b8 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3b8 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3bc *)
Lemma RF_inflate_table_x3bc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3bc)%Z)) : word) = Some 3603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3bc : is_ecall 3603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3bc : decode_any 3603 = Some (OpImm ALU_ADD 28 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c0 *)
Lemma RF_inflate_table_x3c0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3c0)%Z)) : word) = Some 79907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c0 : is_ecall 79907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c0 : decode_any 79907 = Some (Store SZ8 2 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c4 *)
Lemma RF_inflate_table_x3c4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3c4)%Z)) : word) = Some 20972819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c4 : is_ecall 20972819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c4 : decode_any 20972819 = Some (OpImm ALU_ADD 10 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c8 *)
Lemma RF_inflate_table_x3c8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3c8)%Z)) : word) = Some 121634927. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c8 : is_ecall 121634927 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c8 : decode_any 121634927 = Some (Jal 0 116, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3cc *)
Lemma RF_inflate_table_x3cc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3cc)%Z)) : word) = Some 9438483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3cc : is_ecall 9438483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3cc : decode_any 9438483 = Some (OpImm ALU_ADD 10 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3d0 *)
Lemma RF_inflate_table_x3d0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3d0)%Z)) : word) = Some 722821731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3d0 : is_ecall 722821731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3d0 : decode_any 722821731 = Some (Branch BC_LTU 10 17 676, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3d4 *)
Lemma RF_inflate_table_x3d4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3d4)%Z)) : word) = Some 78883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3d4 : is_ecall 78883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3d4 : decode_any 78883 = Some (Store SZ8 2 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3d8 *)
Lemma RF_inflate_table_x3d8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3d8)%Z)) : word) = Some 269485331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3d8 : is_ecall 269485331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3d8 : decode_any 269485331 = Some (OpImm ALU_ADD 10 0 257, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3dc *)
Lemma RF_inflate_table_x3dc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3dc)%Z)) : word) = Some 4294886935. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3dc : is_ecall 4294886935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3dc : decode_any 4294886935 = Some (Auipc 12 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3e0 *)
Lemma RF_inflate_table_x3e0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3e0)%Z)) : word) = Some 4294887447. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3e0 : is_ecall 4294887447 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3e0 : decode_any 4294887447 = Some (Auipc 16 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3e4 *)
Lemma RF_inflate_table_x3e4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3e4)%Z)) : word) = Some 1585843731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3e4 : is_ecall 1585843731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3e4 : decode_any 1585843731 = Some (OpImm ALU_ADD 28 12 1512, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3e8 *)
Lemma RF_inflate_table_x3e8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3e8)%Z)) : word) = Some 1516766099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3e8 : is_ecall 1516766099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3e8 : decode_any 1516766099 = Some (OpImm ALU_ADD 7 16 1446, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3ec *)
Lemma RF_inflate_table_x3ec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3ec)%Z)) : word) = Some 1050131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3ec : is_ecall 1050131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3ec : decode_any 1050131 = Some (OpImm ALU_ADD 12 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3f0 *)
Lemma RF_inflate_table_x3f0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3f0)%Z)) : word) = Some 12662819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3f0 : is_ecall 12662819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3f0 : decode_any 12662819 = Some (Store SZ8 2 12 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3f4 *)
Lemma RF_inflate_table_x3f4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3f4)%Z)) : word) = Some 75497583. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3f4 : is_ecall 75497583 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3f4 : decode_any 75497583 = Some (Jal 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3f8 *)
Lemma RF_inflate_table_x3f8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3f8)%Z)) : word) = Some 9438483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3f8 : is_ecall 9438483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3f8 : decode_any 9438483 = Some (OpImm ALU_ADD 10 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3fc *)
Lemma RF_inflate_table_x3fc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x3fc)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3fc : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3fc : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x400 *)
Lemma RF_inflate_table_x400 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x400)%Z)) : word) = Some 655714915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x400 : is_ecall 655714915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x400 : decode_any 655714915 = Some (Branch BC_LTU 10 17 628, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x404 *)
Lemma RF_inflate_table_x404 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x404)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x404 : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x404 : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x408 *)
Lemma RF_inflate_table_x408 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x408)%Z)) : word) = Some 79907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x408 : is_ecall 79907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x408 : decode_any 79907 = Some (Store SZ8 2 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x40c *)
Lemma RF_inflate_table_x40c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x40c)%Z)) : word) = Some 4294886935. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x40c : is_ecall 4294886935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x40c : decode_any 4294886935 = Some (Auipc 12 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x410 *)
Lemma RF_inflate_table_x410 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x410)%Z)) : word) = Some 4294887447. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x410 : is_ecall 4294887447 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x410 : decode_any 4294887447 = Some (Auipc 16 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x414 *)
Lemma RF_inflate_table_x414 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x414)%Z)) : word) = Some 1667632659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x414 : is_ecall 1667632659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x414 : decode_any 1667632659 = Some (OpImm ALU_ADD 28 12 1590, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x418 *)
Lemma RF_inflate_table_x418 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x418)%Z)) : word) = Some 1596457875. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x418 : is_ecall 1596457875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x418 : decode_any 1596457875 = Some (OpImm ALU_ADD 7 16 1522, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x41c *)
Lemma RF_inflate_table_x41c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x41c)%Z)) : word) = Some 1050131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x41c : is_ecall 1050131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x41c : decode_any 1050131 = Some (OpImm ALU_ADD 12 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x420 *)
Lemma RF_inflate_table_x420 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x420)%Z)) : word) = Some 12661795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x420 : is_ecall 12661795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x420 : decode_any 12661795 = Some (Store SZ8 2 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x424 *)
Lemma RF_inflate_table_x424 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x424)%Z)) : word) = Some 25165935. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x424 : is_ecall 25165935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x424 : decode_any 25165935 = Some (Jal 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x428 *)
Lemma RF_inflate_table_x428 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x428)%Z)) : word) = Some 78883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x428 : is_ecall 78883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x428 : decode_any 78883 = Some (Store SZ8 2 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x42c *)
Lemma RF_inflate_table_x42c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x42c)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x42c : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x42c : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x430 *)
Lemma RF_inflate_table_x430 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x430)%Z)) : word) = Some 3603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x430 : is_ecall 3603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x430 : decode_any 3603 = Some (OpImm ALU_ADD 28 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x434 *)
Lemma RF_inflate_table_x434 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x434)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x434 : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x434 : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x438 *)
Lemma RF_inflate_table_x438 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x438)%Z)) : word) = Some 79907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x438 : is_ecall 79907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x438 : decode_any 79907 = Some (Store SZ8 2 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x43c *)
Lemma RF_inflate_table_x43c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x43c)%Z)) : word) = Some 3987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x43c : is_ecall 3987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x43c : decode_any 3987 = Some (OpImm ALU_ADD 31 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x440 *)
Lemma RF_inflate_table_x440 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x440)%Z)) : word) = Some 2067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x440 : is_ecall 2067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x440 : decode_any 2067 = Some (OpImm ALU_ADD 16 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x444 *)
Lemma RF_inflate_table_x444 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x444)%Z)) : word) = Some 1171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x444 : is_ecall 1171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x444 : decode_any 1171 = Some (OpImm ALU_ADD 9 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x448 *)
Lemma RF_inflate_table_x448 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x448)%Z)) : word) = Some 1050899. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x448 : is_ecall 1050899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x448 : decode_any 1050899 = Some (OpImm ALU_ADD 18 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x44c *)
Lemma RF_inflate_table_x44c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x44c)%Z)) : word) = Some 439299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x44c : is_ecall 439299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x44c : decode_any 439299 = Some (Load SZ8 true 8 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x450 *)
Lemma RF_inflate_table_x450 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x450)%Z)) : word) = Some 4293921171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x450 : is_ecall 4293921171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x450 : decode_any 4293921171 = Some (OpImm ALU_ADD 19 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x454 *)
Lemma RF_inflate_table_x454 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x454)%Z)) : word) = Some 18423611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x454 : is_ecall 18423611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x454 : decode_any 18423611 = Some (Op32 ALU_SLL 30 18 17, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x458 *)
Lemma RF_inflate_table_x458 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x458)%Z)) : word) = Some 4294904347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x458 : is_ecall 4294904347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x458 : decode_any 4294904347 = Some (OpImm32 20 30 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x45c *)
Lemma RF_inflate_table_x45c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x45c)%Z)) : word) = Some 58788499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x45c : is_ecall 58788499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x45c : decode_any 58788499 = Some (OpImm ALU_ADD 21 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x460 *)
Lemma RF_inflate_table_x460 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x460)%Z)) : word) = Some 560019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x460 : is_ecall 560019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x460 : decode_any 560019 = Some (OpImm ALU_ADD 23 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x464 *)
Lemma RF_inflate_table_x464 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x464)%Z)) : word) = Some 4293921811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x464 : is_ecall 4293921811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x464 : decode_any 4293921811 = Some (OpImm ALU_ADD 24 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x468 *)
Lemma RF_inflate_table_x468 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x468)%Z)) : word) = Some 24712763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x468 : is_ecall 24712763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x468 : decode_any 24712763 = Some (Op32 ALU_SLL 12 18 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x46c *)
Lemma RF_inflate_table_x46c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x46c)%Z)) : word) = Some 789403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x46c : is_ecall 789403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x46c : decode_any 789403 = Some (OpImm32 23 24 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x470 *)
Lemma RF_inflate_table_x470 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x470)%Z)) : word) = Some 34577171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x470 : is_ecall 34577171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x470 : decode_any 34577171 = Some (ShiftImm ALU_SLL 22 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x474 *)
Lemma RF_inflate_table_x474 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x474)%Z)) : word) = Some 33250067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x474 : is_ecall 33250067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x474 : decode_any 33250067 = Some (ShiftImm ALU_SRL 22 22 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x478 *)
Lemma RF_inflate_table_x478 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x478)%Z)) : word) = Some 23563059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x478 : is_ecall 23563059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x478 : decode_any 23563059 = Some (Op ALU_ADD 22 15 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x47c *)
Lemma RF_inflate_table_x47c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x47c)%Z)) : word) = Some 744579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x47c : is_ecall 744579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x47c : decode_any 744579 = Some (Load SZ2 false 25 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x480 *)
Lemma RF_inflate_table_x480 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x480)%Z)) : word) = Some 1870611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x480 : is_ecall 1870611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x480 : decode_any 1870611 = Some (OpImm ALU_ADD 22 25 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x484 *)
Lemma RF_inflate_table_x484 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x484)%Z)) : word) = Some 11236963. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x484 : is_ecall 11236963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x484 : decode_any 11236963 = Some (Branch BC_GEU 22 10 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x488 *)
Lemma RF_inflate_table_x488 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x488)%Z)) : word) = Some 3347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x488 : is_ecall 3347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x488 : decode_any 3347 = Some (OpImm ALU_ADD 26 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x48c *)
Lemma RF_inflate_table_x48c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x48c)%Z)) : word) = Some 50331759. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x48c : is_ecall 50331759 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x48c : decode_any 50331759 = Some (Jal 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x490 *)
Lemma RF_inflate_table_x490 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x490)%Z)) : word) = Some 11335779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x490 : is_ecall 11335779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x490 : decode_any 11335779 = Some (Branch BC_GEU 25 10 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x494 *)
Lemma RF_inflate_table_x494 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x494)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x494 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x494 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x498 *)
Lemma RF_inflate_table_x498 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x498)%Z)) : word) = Some 100666643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x498 : is_ecall 100666643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x498 : decode_any 100666643 = Some (OpImm ALU_ADD 26 0 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x49c *)
Lemma RF_inflate_table_x49c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x49c)%Z)) : word) = Some 33554543. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x49c : is_ecall 33554543 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x49c : decode_any 33554543 = Some (Jal 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4a0 *)
Lemma RF_inflate_table_x4a0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4a0)%Z)) : word) = Some 1085049659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4a0 : is_ecall 1085049659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4a0 : decode_any 1085049659 = Some (Op32 ALU_SUB 22 25 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4a4 *)
Lemma RF_inflate_table_x4a4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4a4)%Z)) : word) = Some 34282259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4a4 : is_ecall 34282259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4a4 : decode_any 34282259 = Some (ShiftImm ALU_SLL 22 22 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4a8 *)
Lemma RF_inflate_table_x4a8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4a8)%Z)) : word) = Some 33250067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4a8 : is_ecall 33250067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4a8 : decode_any 33250067 = Some (ShiftImm ALU_SRL 22 22 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4ac *)
Lemma RF_inflate_table_x4ac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4ac)%Z)) : word) = Some 23989299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4ac : is_ecall 23989299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4ac : decode_any 23989299 = Some (Op ALU_ADD 24 28 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4b0 *)
Lemma RF_inflate_table_x4b0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4b0)%Z)) : word) = Some 23300915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4b0 : is_ecall 23300915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4b0 : decode_any 23300915 = Some (Op ALU_ADD 22 7 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4b4 *)
Lemma RF_inflate_table_x4b4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4b4)%Z)) : word) = Some 806147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4b4 : is_ecall 806147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4b4 : decode_any 806147 = Some (Load SZ1 false 26 24 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4b8 *)
Lemma RF_inflate_table_x4b8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4b8)%Z)) : word) = Some 744579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4b8 : is_ecall 744579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4b8 : decode_any 744579 = Some (Load SZ2 false 25 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4bc *)
Lemma RF_inflate_table_x4bc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4bc)%Z)) : word) = Some 1090718779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4bc : is_ecall 1090718779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4bc : decode_any 1090718779 = Some (Op32 ALU_SUB 24 6 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c0 *)
Lemma RF_inflate_table_x4c0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4c0)%Z)) : word) = Some 25796027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c0 : is_ecall 25796027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c0 : decode_any 25796027 = Some (Op32 ALU_SLL 27 19 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c4 *)
Lemma RF_inflate_table_x4c4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4c4)%Z)) : word) = Some 17092795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c4 : is_ecall 17092795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c4 : decode_any 17092795 = Some (Op32 ALU_SRL 1 9 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c8 *)
Lemma RF_inflate_table_x4c8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4c8)%Z)) : word) = Some 28344499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c8 : is_ecall 28344499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c8 : decode_any 28344499 = Some (Op ALU_ADD 1 1 27, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4cc *)
Lemma RF_inflate_table_x4cc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4cc)%Z)) : word) = Some 396051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4cc : is_ecall 396051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4cc : decode_any 396051 = Some (OpImm ALU_ADD 22 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4d0 *)
Lemma RF_inflate_table_x4d0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4d0)%Z)) : word) = Some 29036219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4d0 : is_ecall 29036219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4d0 : decode_any 29036219 = Some (Op32 ALU_ADD 29 22 27, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4d4 *)
Lemma RF_inflate_table_x4d4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4d4)%Z)) : word) = Some 23104307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4d4 : is_ecall 23104307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4d4 : decode_any 23104307 = Some (Op ALU_ADD 22 1 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4d8 *)
Lemma RF_inflate_table_x4d8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4d8)%Z)) : word) = Some 34282259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4d8 : is_ecall 34282259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4d8 : decode_any 34282259 = Some (ShiftImm ALU_SLL 22 22 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4dc *)
Lemma RF_inflate_table_x4dc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4dc)%Z)) : word) = Some 32201491. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4dc : is_ecall 32201491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4dc : decode_any 32201491 = Some (ShiftImm ALU_SRL 22 22 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4e0 *)
Lemma RF_inflate_table_x4e0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4e0)%Z)) : word) = Some 23333683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4e0 : is_ecall 23333683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4e0 : decode_any 23333683 = Some (Op ALU_ADD 22 8 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4e4 *)
Lemma RF_inflate_table_x4e4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4e4)%Z)) : word) = Some 27983907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4e4 : is_ecall 27983907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4e4 : decode_any 27983907 = Some (Store SZ1 22 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4e8 *)
Lemma RF_inflate_table_x4e8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4e8)%Z)) : word) = Some 25886883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4e8 : is_ecall 25886883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4e8 : decode_any 25886883 = Some (Store SZ1 22 24 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4ec *)
Lemma RF_inflate_table_x4ec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4ec)%Z)) : word) = Some 26939683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4ec : is_ecall 26939683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4ec : decode_any 26939683 = Some (Store SZ2 22 25 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4f0 *)
Lemma RF_inflate_table_x4f0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4f0)%Z)) : word) = Some 953107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4f0 : is_ecall 953107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4f0 : decode_any 953107 = Some (OpImm ALU_ADD 22 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4f4 *)
Lemma RF_inflate_table_x4f4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4f4)%Z)) : word) = Some 4228816611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4f4 : is_ecall 4228816611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4f4 : decode_any 4228816611 = Some (Branch BC_NE 29 0 8156, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4f8 *)
Lemma RF_inflate_table_x4f8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4f8)%Z)) : word) = Some 4294119059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4f8 : is_ecall 4294119059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4f8 : decode_any 4294119059 = Some (OpImm ALU_ADD 29 6 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4fc *)
Lemma RF_inflate_table_x4fc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x4fc)%Z)) : word) = Some 31005499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4fc : is_ecall 31005499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4fc : decode_any 31005499 = Some (Op32 ALU_SLL 22 18 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x500 *)
Lemma RF_inflate_table_x500 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x500)%Z)) : word) = Some 724115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x500 : is_ecall 724115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x500 : decode_any 724115 = Some (OpImm ALU_ADD 25 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x504 *)
Lemma RF_inflate_table_x504 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x504)%Z)) : word) = Some 10190515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x504 : is_ecall 10190515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x504 : decode_any 10190515 = Some (Op ALU_AND 29 22 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x508 *)
Lemma RF_inflate_table_x508 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x508)%Z)) : word) = Some 954011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x508 : is_ecall 954011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x508 : decode_any 954011 = Some (OpImm32 29 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x50c *)
Lemma RF_inflate_table_x50c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x50c)%Z)) : word) = Some 1792795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x50c : is_ecall 1792795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x50c : decode_any 1792795 = Some (ShiftImm32 ALU_SRL 22 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x510 *)
Lemma RF_inflate_table_x510 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x510)%Z)) : word) = Some 4262369507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x510 : is_ecall 4262369507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x510 : decode_any 4262369507 = Some (Branch BC_NE 29 0 8176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x514 *)
Lemma RF_inflate_table_x514 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x514)%Z)) : word) = Some 1883795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x514 : is_ecall 1883795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x514 : decode_any 1883795 = Some (OpImm ALU_SLTU 29 25 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x518 *)
Lemma RF_inflate_table_x518 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x518)%Z)) : word) = Some 4294740755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x518 : is_ecall 4294740755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x518 : decode_any 4294740755 = Some (OpImm ALU_ADD 22 25 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x51c *)
Lemma RF_inflate_table_x51c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x51c)%Z)) : word) = Some 33758483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x51c : is_ecall 33758483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x51c : decode_any 33758483 = Some (ShiftImm ALU_SLL 26 6 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x520 *)
Lemma RF_inflate_table_x520 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x520)%Z)) : word) = Some 10187955. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x520 : is_ecall 10187955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x520 : decode_any 10187955 = Some (Op ALU_AND 9 22 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x524 *)
Lemma RF_inflate_table_x524 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x524)%Z)) : word) = Some 33381139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x524 : is_ecall 33381139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x524 : decode_any 33381139 = Some (ShiftImm ALU_SRL 22 26 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x528 *)
Lemma RF_inflate_table_x528 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x528)%Z)) : word) = Some 26510523. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x528 : is_ecall 26510523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x528 : decode_any 26510523 = Some (Op32 ALU_ADD 9 9 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x52c *)
Lemma RF_inflate_table_x52c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x52c)%Z)) : word) = Some 23759667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x52c : is_ecall 23759667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x52c : decode_any 23759667 = Some (Op ALU_ADD 22 21 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x530 *)
Lemma RF_inflate_table_x530 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x530)%Z)) : word) = Some 728195. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x530 : is_ecall 728195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x530 : decode_any 728195 = Some (Load SZ2 true 25 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x534 *)
Lemma RF_inflate_table_x534 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x534)%Z)) : word) = Some 50961683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x534 : is_ecall 50961683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x534 : decode_any 50961683 = Some (ShiftImm ALU_SLL 26 19 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x538 *)
Lemma RF_inflate_table_x538 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x538)%Z)) : word) = Some 4294872723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x538 : is_ecall 4294872723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x538 : decode_any 4294872723 = Some (OpImm ALU_ADD 29 29 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x53c *)
Lemma RF_inflate_table_x53c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x53c)%Z)) : word) = Some 10417331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x53c : is_ecall 10417331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x53c : decode_any 10417331 = Some (Op ALU_AND 9 29 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x540 *)
Lemma RF_inflate_table_x540 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x540)%Z)) : word) = Some 51158675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x540 : is_ecall 51158675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x540 : decode_any 51158675 = Some (ShiftImm ALU_SLL 29 25 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x544 *)
Lemma RF_inflate_table_x544 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x544)%Z)) : word) = Some 28217011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x544 : is_ecall 28217011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x544 : decode_any 28217011 = Some (Op ALU_ADD 29 29 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x548 *)
Lemma RF_inflate_table_x548 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x548)%Z)) : word) = Some 2068371. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x548 : is_ecall 2068371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x548 : decode_any 2068371 = Some (OpImm ALU_ADD 31 31 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x54c *)
Lemma RF_inflate_table_x54c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x54c)%Z)) : word) = Some 4294741139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x54c : is_ecall 4294741139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x54c : decode_any 4294741139 = Some (OpImm ALU_ADD 25 25 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x550 *)
Lemma RF_inflate_table_x550 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x550)%Z)) : word) = Some 26939427. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x550 : is_ecall 26939427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x550 : decode_any 26939427 = Some (Store SZ2 22 25 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x554 *)
Lemma RF_inflate_table_x554 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x554)%Z)) : word) = Some 34509411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x554 : is_ecall 34509411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x554 : decode_any 34509411 = Some (Branch BC_NE 29 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x558 *)
Lemma RF_inflate_table_x558 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x558)%Z)) : word) = Some 240320611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x558 : is_ecall 240320611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x558 : decode_any 240320611 = Some (Branch BC_EQ 6 5 224, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x55c *)
Lemma RF_inflate_table_x55c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x55c)%Z)) : word) = Some 34575123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x55c : is_ecall 34575123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x55c : decode_any 34575123 = Some (ShiftImm ALU_SLL 6 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x560 *)
Lemma RF_inflate_table_x560 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x560)%Z)) : word) = Some 32723731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x560 : is_ecall 32723731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x560 : decode_any 32723731 = Some (ShiftImm ALU_SRL 6 6 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x564 *)
Lemma RF_inflate_table_x564 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x564)%Z)) : word) = Some 6783795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x564 : is_ecall 6783795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x564 : decode_any 6783795 = Some (Op ALU_ADD 6 15 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x568 *)
Lemma RF_inflate_table_x568 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x568)%Z)) : word) = Some 217859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x568 : is_ecall 217859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x568 : decode_any 217859 = Some (Load SZ2 false 6 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x56c *)
Lemma RF_inflate_table_x56c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x56c)%Z)) : word) = Some 1250067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x56c : is_ecall 1250067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x56c : decode_any 1250067 = Some (ShiftImm ALU_SLL 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x570 *)
Lemma RF_inflate_table_x570 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x570)%Z)) : word) = Some 6652723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x570 : is_ecall 6652723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x570 : decode_any 6652723 = Some (Op ALU_ADD 6 11 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x574 *)
Lemma RF_inflate_table_x574 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x574)%Z)) : word) = Some 217859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x574 : is_ecall 217859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x574 : decode_any 217859 = Some (Load SZ2 false 6 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x578 *)
Lemma RF_inflate_table_x578 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x578)%Z)) : word) = Some 3999857891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x578 : is_ecall 3999857891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x578 : decode_any 3999857891 = Some (Branch BC_GEU 17 6 7928, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x57c *)
Lemma RF_inflate_table_x57c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x57c)%Z)) : word) = Some 21298227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x57c : is_ecall 21298227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x57c : decode_any 21298227 = Some (Op ALU_AND 24 9 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x580 *)
Lemma RF_inflate_table_x580 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x580)%Z)) : word) = Some 4017883363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x580 : is_ecall 4017883363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x580 : decode_any 4017883363 = Some (Branch BC_EQ 24 23 7920, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x584 *)
Lemma RF_inflate_table_x584 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x584)%Z)) : word) = Some 560275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x584 : is_ecall 560275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x584 : decode_any 560275 = Some (OpImm ALU_ADD 25 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x588 *)
Lemma RF_inflate_table_x588 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x588)%Z)) : word) = Some 525411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x588 : is_ecall 525411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x588 : decode_any 525411 = Some (Branch BC_EQ 16 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x58c *)
Lemma RF_inflate_table_x58c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x58c)%Z)) : word) = Some 527507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x58c : is_ecall 527507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x58c : decode_any 527507 = Some (OpImm ALU_ADD 25 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x590 *)
Lemma RF_inflate_table_x590 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x590)%Z)) : word) = Some 1100155835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x590 : is_ecall 1100155835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x590 : decode_any 1100155835 = Some (Op32 ALU_SUB 23 6 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x594 *)
Lemma RF_inflate_table_x594 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x594)%Z)) : word) = Some 24713275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x594 : is_ecall 24713275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x594 : decode_any 24713275 = Some (Op32 ALU_SLL 16 18 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x598 *)
Lemma RF_inflate_table_x598 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x598)%Z)) : word) = Some 39026275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x598 : is_ecall 39026275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x598 : decode_any 39026275 = Some (Branch BC_GEU 6 5 60, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x59c *)
Lemma RF_inflate_table_x59c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x59c)%Z)) : word) = Some 1100123067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x59c : is_ecall 1100123067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x59c : decode_any 1100123067 = Some (Op32 ALU_SUB 23 5 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5a0 *)
Lemma RF_inflate_table_x5a0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5a0)%Z)) : word) = Some 199955. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5a0 : is_ecall 199955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5a0 : decode_any 199955 = Some (OpImm ALU_ADD 26 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5a4 *)
Lemma RF_inflate_table_x5a4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5a4)%Z)) : word) = Some 34414227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5a4 : is_ecall 34414227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5a4 : decode_any 34414227 = Some (ShiftImm ALU_SLL 29 26 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5a8 *)
Lemma RF_inflate_table_x5a8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5a8)%Z)) : word) = Some 33480339. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5a8 : is_ecall 33480339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5a8 : decode_any 33480339 = Some (ShiftImm ALU_SRL 29 29 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5ac *)
Lemma RF_inflate_table_x5ac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5ac)%Z)) : word) = Some 31100595. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5ac : is_ecall 31100595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5ac : decode_any 31100595 = Some (Op ALU_ADD 29 21 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5b0 *)
Lemma RF_inflate_table_x5b0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5b0)%Z)) : word) = Some 974467. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5b0 : is_ecall 974467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5b0 : decode_any 974467 = Some (Load SZ2 false 29 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5b4 *)
Lemma RF_inflate_table_x5b4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5b4)%Z)) : word) = Some 1104676923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5b4 : is_ecall 1104676923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5b4 : decode_any 1104676923 = Some (Op32 ALU_SUB 16 16 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5b8 *)
Lemma RF_inflate_table_x5b8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5b8)%Z)) : word) = Some 16800355. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5b8 : is_ecall 16800355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5b8 : decode_any 16800355 = Some (Branch BC_GE 0 16 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5bc *)
Lemma RF_inflate_table_x5bc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5bc)%Z)) : word) = Some 1903899. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5bc : is_ecall 1903899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5bc : decode_any 1903899 = Some (OpImm32 26 26 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c0 *)
Lemma RF_inflate_table_x5c0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5c0)%Z)) : word) = Some 1579027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c0 : is_ecall 1579027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c0 : decode_any 1579027 = Some (ShiftImm ALU_SLL 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c4 *)
Lemma RF_inflate_table_x5c4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5c4)%Z)) : word) = Some 4267532515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c4 : is_ecall 4267532515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c4 : decode_any 4267532515 = Some (Branch BC_LTU 26 5 8160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c8 *)
Lemma RF_inflate_table_x5c8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5c8)%Z)) : word) = Some 8388719. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c8 : is_ecall 8388719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c8 : decode_any 8388719 = Some (Jal 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5cc *)
Lemma RF_inflate_table_x5cc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5cc)%Z)) : word) = Some 1100811195. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5cc : is_ecall 1100811195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5cc : decode_any 1100811195 = Some (Op32 ALU_SUB 23 26 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5d0 *)
Lemma RF_inflate_table_x5d0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5d0)%Z)) : word) = Some 24713275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5d0 : is_ecall 24713275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5d0 : decode_any 24713275 = Some (Op32 ALU_SLL 16 18 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5d4 *)
Lemma RF_inflate_table_x5d4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5d4)%Z)) : word) = Some 31985467. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5d4 : is_ecall 31985467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5d4 : decode_any 31985467 = Some (Op32 ALU_ADD 30 16 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5d8 *)
Lemma RF_inflate_table_x5d8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5d8)%Z)) : word) = Some 895432723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5d8 : is_ecall 895432723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5d8 : decode_any 895432723 = Some (OpImm ALU_SLTU 16 30 853, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5dc *)
Lemma RF_inflate_table_x5dc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5dc)%Z)) : word) = Some 1591315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5dc : is_ecall 1591315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5dc : decode_any 1591315 = Some (OpImm ALU_XOR 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5e0 *)
Lemma RF_inflate_table_x5e0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5e0)%Z)) : word) = Some 16858755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5e0 : is_ecall 16858755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5e0 : decode_any 16858755 = Some (Load SZ8 true 29 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5e4 *)
Lemma RF_inflate_table_x5e4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5e4)%Z)) : word) = Some 17759923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5e4 : is_ecall 17759923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5e4 : decode_any 17759923 = Some (Op ALU_AND 29 29 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5e8 *)
Lemma RF_inflate_table_x5e8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5e8)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5e8 : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5e8 : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5ec *)
Lemma RF_inflate_table_x5ec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5ec)%Z)) : word) = Some 135173219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5ec : is_ecall 135173219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5ec : decode_any 135173219 = Some (Branch BC_NE 29 0 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5f0 *)
Lemma RF_inflate_table_x5f0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5f0)%Z)) : word) = Some 622804627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5f0 : is_ecall 622804627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5f0 : decode_any 622804627 = Some (OpImm ALU_SLTU 29 30 593, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5f4 *)
Lemma RF_inflate_table_x5f4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5f4)%Z)) : word) = Some 2018963. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5f4 : is_ecall 2018963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5f4 : decode_any 2018963 = Some (OpImm ALU_XOR 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5f8 *)
Lemma RF_inflate_table_x5f8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5f8)%Z)) : word) = Some 8469251. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5f8 : is_ecall 8469251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5f8 : decode_any 8469251 = Some (Load SZ8 true 22 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5fc *)
Lemma RF_inflate_table_x5fc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x5fc)%Z)) : word) = Some 31162035. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5fc : is_ecall 31162035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5fc : decode_any 31162035 = Some (Op ALU_AND 29 22 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x600 *)
Lemma RF_inflate_table_x600 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x600)%Z)) : word) = Some 101620323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x600 : is_ecall 101620323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x600 : decode_any 101620323 = Some (Branch BC_NE 29 0 116, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x604 *)
Lemma RF_inflate_table_x604 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x604)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x604 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x604 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x608 *)
Lemma RF_inflate_table_x608 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x608)%Z)) : word) = Some 440323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x608 : is_ecall 440323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x608 : decode_any 440323 = Some (Load SZ8 true 16 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x60c *)
Lemma RF_inflate_table_x60c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x60c)%Z)) : word) = Some 31872531. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x60c : is_ecall 31872531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x60c : decode_any 31872531 = Some (ShiftImm ALU_SRL 12 12 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x610 *)
Lemma RF_inflate_table_x610 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x610)%Z)) : word) = Some 12846131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x610 : is_ecall 12846131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x610 : decode_any 12846131 = Some (Op ALU_ADD 8 8 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x614 *)
Lemma RF_inflate_table_x614 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x614)%Z)) : word) = Some 2889235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x614 : is_ecall 2889235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x614 : decode_any 2889235 = Some (ShiftImm ALU_SLL 12 24 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x618 *)
Lemma RF_inflate_table_x618 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x618)%Z)) : word) = Some 13108787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x618 : is_ecall 13108787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x618 : decode_any 13108787 = Some (Op ALU_ADD 12 16 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x61c *)
Lemma RF_inflate_table_x61c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x61c)%Z)) : word) = Some 1090783291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x61c : is_ecall 1090783291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x61c : decode_any 1090783291 = Some (Op32 ALU_SUB 16 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x620 *)
Lemma RF_inflate_table_x620 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x620)%Z)) : word) = Some 2643987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x620 : is_ecall 2643987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x620 : decode_any 2643987 = Some (ShiftImm ALU_SRL 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x624 *)
Lemma RF_inflate_table_x624 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x624)%Z)) : word) = Some 24510499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x624 : is_ecall 24510499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x624 : decode_any 24510499 = Some (Store SZ1 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x628 *)
Lemma RF_inflate_table_x628 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x628)%Z)) : word) = Some 18219171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x628 : is_ecall 18219171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x628 : decode_any 18219171 = Some (Store SZ1 12 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x62c *)
Lemma RF_inflate_table_x62c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x62c)%Z)) : word) = Some 17174819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x62c : is_ecall 17174819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x62c : decode_any 17174819 = Some (Store SZ2 12 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x630 *)
Lemma RF_inflate_table_x630 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x630)%Z)) : word) = Some 821267. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x630 : is_ecall 821267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x630 : decode_any 821267 = Some (OpImm ALU_ADD 16 25 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x634 *)
Lemma RF_inflate_table_x634 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x634)%Z)) : word) = Some 3814715503. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x634 : is_ecall 3814715503 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x634 : decode_any 3814715503 = Some (Jal 0 2096692, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x638 *)
Lemma RF_inflate_table_x638 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x638)%Z)) : word) = Some 33849443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x638 : is_ecall 33849443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x638 : decode_any 33849443 = Some (Branch BC_EQ 9 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x63c *)
Lemma RF_inflate_table_x63c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x63c)%Z)) : word) = Some 33854611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x63c : is_ecall 33854611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x63c : decode_any 33854611 = Some (ShiftImm ALU_SLL 9 9 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x640 *)
Lemma RF_inflate_table_x640 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x640)%Z)) : word) = Some 31773843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x640 : is_ecall 31773843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x640 : decode_any 31773843 = Some (ShiftImm ALU_SRL 9 9 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x644 *)
Lemma RF_inflate_table_x644 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x644)%Z)) : word) = Some 9700403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x644 : is_ecall 9700403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x644 : decode_any 9700403 = Some (Op ALU_ADD 8 8 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x648 *)
Lemma RF_inflate_table_x648 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x648)%Z)) : word) = Some 67110163. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x648 : is_ecall 67110163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x648 : decode_any 67110163 = Some (OpImm ALU_ADD 10 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x64c *)
Lemma RF_inflate_table_x64c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x64c)%Z)) : word) = Some 10747939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x64c : is_ecall 10747939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x64c : decode_any 10747939 = Some (Store SZ1 8 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x650 *)
Lemma RF_inflate_table_x650 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x650)%Z)) : word) = Some 25428131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x650 : is_ecall 25428131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x650 : decode_any 25428131 = Some (Store SZ1 8 24 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x654 *)
Lemma RF_inflate_table_x654 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x654)%Z)) : word) = Some 266531. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x654 : is_ecall 266531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x654 : decode_any 266531 = Some (Store SZ2 8 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x658 *)
Lemma RF_inflate_table_x658 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x658)%Z)) : word) = Some 439555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x658 : is_ecall 439555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x658 : decode_any 439555 = Some (Load SZ8 true 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x65c *)
Lemma RF_inflate_table_x65c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x65c)%Z)) : word) = Some 34545427. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x65c : is_ecall 34545427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x65c : decode_any 34545427 = Some (ShiftImm ALU_SLL 30 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x660 *)
Lemma RF_inflate_table_x660 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x660)%Z)) : word) = Some 32462227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x660 : is_ecall 32462227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x660 : decode_any 32462227 = Some (ShiftImm ALU_SRL 11 30 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x664 *)
Lemma RF_inflate_table_x664 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x664)%Z)) : word) = Some 11863347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x664 : is_ecall 11863347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x664 : decode_any 11863347 = Some (Op ALU_ADD 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x668 *)
Lemma RF_inflate_table_x668 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x668)%Z)) : word) = Some 10924067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x668 : is_ecall 10924067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x668 : decode_any 10924067 = Some (Store SZ8 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x66c *)
Lemma RF_inflate_table_x66c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x66c)%Z)) : word) = Some 2067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x66c : is_ecall 2067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x66c : decode_any 2067 = Some (OpImm ALU_ADD 16 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x670 *)
Lemma RF_inflate_table_x670 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x670)%Z)) : word) = Some 18292771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x670 : is_ecall 18292771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x670 : decode_any 18292771 = Some (Store SZ4 14 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x674 *)
Lemma RF_inflate_table_x674 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x674)%Z)) : word) = Some 525587. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x674 : is_ecall 525587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x674 : decode_any 525587 = Some (OpImm ALU_ADD 10 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x678 *)
Lemma RF_inflate_table_x678 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x678)%Z)) : word) = Some 193015939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x678 : is_ecall 193015939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x678 : decode_any 193015939 = Some (Load SZ8 true 1 2 184, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x67c *)
Lemma RF_inflate_table_x67c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x67c)%Z)) : word) = Some 184628227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x67c : is_ecall 184628227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x67c : decode_any 184628227 = Some (Load SZ8 true 8 2 176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x680 *)
Lemma RF_inflate_table_x680 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x680)%Z)) : word) = Some 176239747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x680 : is_ecall 176239747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x680 : decode_any 176239747 = Some (Load SZ8 true 9 2 168, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x684 *)
Lemma RF_inflate_table_x684 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x684)%Z)) : word) = Some 167852291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x684 : is_ecall 167852291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x684 : decode_any 167852291 = Some (Load SZ8 true 18 2 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x688 *)
Lemma RF_inflate_table_x688 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x688)%Z)) : word) = Some 159463811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x688 : is_ecall 159463811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x688 : decode_any 159463811 = Some (Load SZ8 true 19 2 152, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x68c *)
Lemma RF_inflate_table_x68c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x68c)%Z)) : word) = Some 151075331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x68c : is_ecall 151075331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x68c : decode_any 151075331 = Some (Load SZ8 true 20 2 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x690 *)
Lemma RF_inflate_table_x690 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x690)%Z)) : word) = Some 142686851. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x690 : is_ecall 142686851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x690 : decode_any 142686851 = Some (Load SZ8 true 21 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x694 *)
Lemma RF_inflate_table_x694 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x694)%Z)) : word) = Some 134298371. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x694 : is_ecall 134298371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x694 : decode_any 134298371 = Some (Load SZ8 true 22 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x698 *)
Lemma RF_inflate_table_x698 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x698)%Z)) : word) = Some 125909891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x698 : is_ecall 125909891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x698 : decode_any 125909891 = Some (Load SZ8 true 23 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x69c *)
Lemma RF_inflate_table_x69c : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x69c)%Z)) : word) = Some 117521411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x69c : is_ecall 117521411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x69c : decode_any 117521411 = Some (Load SZ8 true 24 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6a0 *)
Lemma RF_inflate_table_x6a0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6a0)%Z)) : word) = Some 109132931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6a0 : is_ecall 109132931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6a0 : decode_any 109132931 = Some (Load SZ8 true 25 2 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6a4 *)
Lemma RF_inflate_table_x6a4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6a4)%Z)) : word) = Some 100744451. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6a4 : is_ecall 100744451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6a4 : decode_any 100744451 = Some (Load SZ8 true 26 2 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6a8 *)
Lemma RF_inflate_table_x6a8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6a8)%Z)) : word) = Some 92355971. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6a8 : is_ecall 92355971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6a8 : decode_any 92355971 = Some (Load SZ8 true 27 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6ac *)
Lemma RF_inflate_table_x6ac : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6ac)%Z)) : word) = Some 201392403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6ac : is_ecall 201392403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6ac : decode_any 201392403 = Some (OpImm ALU_ADD 2 2 192, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6b0 *)
Lemma RF_inflate_table_x6b0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6b0)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6b0 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6b0 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6b4 *)
Lemma RF_inflate_table_x6b4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6b4)%Z)) : word) = Some 60905475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6b4 : is_ecall 60905475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6b4 : decode_any 60905475 = Some (Load SZ2 false 16 2 58, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6b8 *)
Lemma RF_inflate_table_x6b8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6b8)%Z)) : word) = Some 34078819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6b8 : is_ecall 34078819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6b8 : decode_any 34078819 = Some (Branch BC_EQ 16 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6bc *)
Lemma RF_inflate_table_x6bc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6bc)%Z)) : word) = Some 3603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6bc : is_ecall 3603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6bc : decode_any 3603 = Some (OpImm ALU_ADD 28 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c0 *)
Lemma RF_inflate_table_x6c0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6c0)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c0 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c0 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c4 *)
Lemma RF_inflate_table_x6c4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6c4)%Z)) : word) = Some 17840307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c4 : is_ecall 17840307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c4 : decode_any 17840307 = Some (Op ALU_SLTU 17 0 17, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c8 *)
Lemma RF_inflate_table_x6c8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6c8)%Z)) : word) = Some 1049235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c8 : is_ecall 1049235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c8 : decode_any 1049235 = Some (OpImm ALU_ADD 5 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6cc *)
Lemma RF_inflate_table_x6cc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6cc)%Z)) : word) = Some 1049363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6cc : is_ecall 1049363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6cc : decode_any 1049363 = Some (OpImm ALU_ADD 6 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6d0 *)
Lemma RF_inflate_table_x6d0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6d0)%Z)) : word) = Some 2970841315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6d0 : is_ecall 2970841315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6d0 : decode_any 2970841315 = Some (Branch BC_GEU 6 17 6912, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6d4 *)
Lemma RF_inflate_table_x6d4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6d4)%Z)) : word) = Some 2954883183. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6d4 : is_ecall 2954883183 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6d4 : decode_any 2954883183 = Some (Jal 0 2095872, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6d8 *)
Lemma RF_inflate_table_x6d8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6d8)%Z)) : word) = Some 439555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6d8 : is_ecall 439555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6d8 : decode_any 439555 = Some (Load SZ8 true 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6dc *)
Lemma RF_inflate_table_x6dc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6dc)%Z)) : word) = Some 335545747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6dc : is_ecall 335545747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6dc : decode_any 335545747 = Some (OpImm ALU_ADD 11 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6e0 *)
Lemma RF_inflate_table_x6e0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6e0)%Z)) : word) = Some 4523539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6e0 : is_ecall 4523539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6e0 : decode_any 4523539 = Some (OpImm ALU_ADD 12 10 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6e4 *)
Lemma RF_inflate_table_x6e4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6e4)%Z)) : word) = Some 13021219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6e4 : is_ecall 13021219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6e4 : decode_any 13021219 = Some (Store SZ8 13 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6e8 *)
Lemma RF_inflate_table_x6e8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6e8)%Z)) : word) = Some 11866147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6e8 : is_ecall 11866147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6e8 : decode_any 11866147 = Some (Store SZ2 10 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6ec *)
Lemma RF_inflate_table_x6ec : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6ec)%Z)) : word) = Some 439811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6ec : is_ecall 439811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6ec : decode_any 439811 = Some (Load SZ8 true 12 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6f0 *)
Lemma RF_inflate_table_x6f0 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6f0)%Z)) : word) = Some 332067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6f0 : is_ecall 332067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6f0 : decode_any 332067 = Some (Store SZ2 10 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6f4 *)
Lemma RF_inflate_table_x6f4 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6f4)%Z)) : word) = Some 4588819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6f4 : is_ecall 4588819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6f4 : decode_any 4588819 = Some (OpImm ALU_ADD 10 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6f8 *)
Lemma RF_inflate_table_x6f8 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6f8)%Z)) : word) = Some 10924067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6f8 : is_ecall 10924067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6f8 : decode_any 10924067 = Some (Store SZ8 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6fc *)
Lemma RF_inflate_table_x6fc : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x6fc)%Z)) : word) = Some 11931683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6fc : is_ecall 11931683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6fc : decode_any 11931683 = Some (Store SZ2 12 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x700 *)
Lemma RF_inflate_table_x700 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x700)%Z)) : word) = Some 397603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x700 : is_ecall 397603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x700 : decode_any 397603 = Some (Store SZ2 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x704 *)
Lemma RF_inflate_table_x704 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x704)%Z)) : word) = Some 1050771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x704 : is_ecall 1050771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x704 : decode_any 1050771 = Some (OpImm ALU_ADD 17 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x708 *)
Lemma RF_inflate_table_x708 : fetch_word R_segs ((symaddr ((SymR2P.s_inflate_table + 0x708)%Z)) : word) = Some 4133482607. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x708 : is_ecall 4133482607 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x708 : decode_any 4133482607 = Some (Jal 0 2096996, 4%Z). Proof. vm_refl. Qed.
End FXG.
