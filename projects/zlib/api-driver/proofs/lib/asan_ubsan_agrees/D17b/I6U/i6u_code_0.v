(* REGEN r1 (                                  ,           ): every entry regenerated at the r2 ubsan image by
   symbol plus offset (SymR2U.s_<fn> + <off>, rs2's form), word from the pinned r2 twin,         facts by Rocq's own
   is_ecall / decode_any; the entry names and the statement shapes are the generated text's. *)
(* AUTO-GENERATED decode cache:           gen (md5         ), pc-risk -- DO NOT EDIT BY HAND; regenerate.
   Spec:                                                                                      (md5         ): 4601 instructions in 12 functions
   Table:                                                                                         (md5         ; build the DELIVERED UBSan image (the issued program + patch 17b); decode cache made at the delivered image (pc-inflate           ))
   Image:                                                                                                                              (md5 54270015)
   Segs:   Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments
   Names:  <fn>_x<off> = the instruction at the table's f_<fn> + 0x<off> (never a raw address), so a walk
   citing a fact survives any build where fn's code is unchanged (           fdiff SAME / MOVED).
   Every word is the memimage's (RiscvSemantics.fetch_word); every decode is Rocq's own decode_any,
   re-checked by vm_compute when this file compiles.
   Style i6u (chunk 0 of 5): RF_<n> : fetch_word R_segs (w64 PC) = Some WORD; RE_<n> : is_ecall WORD = ..
   ; RD_<n> : decode_any WORD = Some (..). Dispatch by pc: i6u_code.Rfd pc k.
*)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From Stdlib Require Import NArith ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require Import ZStep.
Import ListNotations.
Open Scope bv_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Definition R_segs : list Segment := Tgt_checksum_fuzzer_dsl_ubsan.M.loaded_segments.
End FXG.
Global Strategy 200 [R_segs].

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* adler32_z+0x0 *)
Lemma RF_adler32_z_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x0)%Z)) : word) = Some 4160815379. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x0 : is_ecall 4160815379 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x0 : decode_any 4160815379 = Some (OpImm ALU_ADD 2 2 3968, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4 *)
Lemma RF_adler32_z_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4)%Z)) : word) = Some 101792803. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4 : is_ecall 101792803 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4 : decode_any 101792803 = Some (Store SZ8 2 1 120, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x8 *)
Lemma RF_adler32_z_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x8)%Z)) : word) = Some 109131811. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x8 : is_ecall 109131811 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x8 : decode_any 109131811 = Some (Store SZ8 2 8 112, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xc *)
Lemma RF_adler32_z_xc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xc)%Z)) : word) = Some 110179363. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xc : is_ecall 110179363 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xc : decode_any 110179363 = Some (Store SZ8 2 9 104, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x10 *)
Lemma RF_adler32_z_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x10)%Z)) : word) = Some 119615523. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x10 : is_ecall 119615523 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x10 : decode_any 119615523 = Some (Store SZ8 2 18 96, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x14 *)
Lemma RF_adler32_z_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x14)%Z)) : word) = Some 87112739. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x14 : is_ecall 87112739 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x14 : decode_any 87112739 = Some (Store SZ8 2 19 88, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x18 *)
Lemma RF_adler32_z_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x18)%Z)) : word) = Some 88160291. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x18 : is_ecall 88160291 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x18 : decode_any 88160291 = Some (Store SZ8 2 20 80, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1c *)
Lemma RF_adler32_z_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1c)%Z)) : word) = Some 89207843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1c : is_ecall 89207843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1c : decode_any 89207843 = Some (Store SZ8 2 21 72, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x20 *)
Lemma RF_adler32_z_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x20)%Z)) : word) = Some 90255395. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x20 : is_ecall 90255395 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x20 : decode_any 90255395 = Some (Store SZ8 2 22 64, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x24 *)
Lemma RF_adler32_z_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x24)%Z)) : word) = Some 57752611. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x24 : is_ecall 57752611 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x24 : decode_any 57752611 = Some (Store SZ8 2 23 56, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x28 *)
Lemma RF_adler32_z_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x28)%Z)) : word) = Some 58800163. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x28 : is_ecall 58800163 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x28 : decode_any 58800163 = Some (Store SZ8 2 24 48, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2c *)
Lemma RF_adler32_z_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2c)%Z)) : word) = Some 59847715. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2c : is_ecall 59847715 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2c : decode_any 59847715 = Some (Store SZ8 2 25 40, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x30 *)
Lemma RF_adler32_z_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x30)%Z)) : word) = Some 60895267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x30 : is_ecall 60895267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x30 : decode_any 60895267 = Some (Store SZ8 2 26 32, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x34 *)
Lemma RF_adler32_z_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x34)%Z)) : word) = Some 28392483. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x34 : is_ecall 28392483 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x34 : decode_any 28392483 = Some (Store SZ8 2 27 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x38 *)
Lemma RF_adler32_z_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x38)%Z)) : word) = Some 17127067. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x38 : is_ecall 17127067 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x38 : decode_any 17127067 = Some (ShiftImm32 ALU_SRL 13 10 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3c *)
Lemma RF_adler32_z_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3c)%Z)) : word) = Some 50665235. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3c : is_ecall 50665235 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3c : decode_any 50665235 = Some (ShiftImm ALU_SLL 14 10 48, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x40 *)
Lemma RF_adler32_z_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x40)%Z)) : word) = Some 1049875. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x40 : is_ecall 1049875 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x40 : decode_any 1049875 = Some (OpImm ALU_ADD 10 0 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x44 *)
Lemma RF_adler32_z_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x44)%Z)) : word) = Some 50812691. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x44 : is_ecall 50812691 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x44 : decode_any 50812691 = Some (ShiftImm ALU_SRL 14 14 48, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x48 *)
Lemma RF_adler32_z_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x48)%Z)) : word) = Some 77995107. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x48 : is_ecall 77995107 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x48 : decode_any 77995107 = Some (Branch BC_NE 12 10 88, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4c *)
Lemma RF_adler32_z_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4c)%Z)) : word) = Some 1308983395. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4c : is_ecall 1308983395 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4c : decode_any 1308983395 = Some (Branch BC_EQ 11 0 1248, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x50 *)
Lemma RF_adler32_z_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x50)%Z)) : word) = Some 378115. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x50 : is_ecall 378115 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x50 : decode_any 378115 = Some (Load SZ1 false 10 11 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x54 *)
Lemma RF_adler32_z_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x54)%Z)) : word) = Some 66999. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x54 : is_ecall 66999 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x54 : decode_any 66999 = Some (Lui 11 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x58 *)
Lemma RF_adler32_z_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x58)%Z)) : word) = Some 4294903351. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x58 : is_ecall 4294903351 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x58 : decode_any 4294903351 = Some (Lui 12 1048560, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x5c *)
Lemma RF_adler32_z_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x5c)%Z)) : word) = Some 4278551963. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x5c : is_ecall 4278551963 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x5c : decode_any 4278551963 = Some (OpImm32 11 11 4080, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x60 *)
Lemma RF_adler32_z_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x60)%Z)) : word) = Some 16123419. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x60 : is_ecall 16123419 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x60 : decode_any 16123419 = Some (OpImm32 12 12 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x64 *)
Lemma RF_adler32_z_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x64)%Z)) : word) = Some 10945843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x64 : is_ecall 10945843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x64 : decode_any 10945843 = Some (Op ALU_ADD 10 14 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x68 *)
Lemma RF_adler32_z_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x68)%Z)) : word) = Some 10860339. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x68 : is_ecall 10860339 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x68 : decode_any 10860339 = Some (Op ALU_SLTU 14 11 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x6c *)
Lemma RF_adler32_z_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x6c)%Z)) : word) = Some 1088423731. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x6c : is_ecall 1088423731 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x6c : decode_any 1088423731 = Some (Op ALU_SUB 14 0 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x70 *)
Lemma RF_adler32_z_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x70)%Z)) : word) = Some 13071923. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x70 : is_ecall 13071923 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x70 : decode_any 13071923 = Some (Op ALU_AND 12 14 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x74 *)
Lemma RF_adler32_z_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x74)%Z)) : word) = Some 4026595127. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x74 : is_ecall 4026595127 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x74 : decode_any 4026595127 = Some (Lui 14 983055, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x78 *)
Lemma RF_adler32_z_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x78)%Z)) : word) = Some 12911923. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x78 : is_ecall 12911923 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x78 : decode_any 12911923 = Some (Op ALU_ADD 10 10 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x7c *)
Lemma RF_adler32_z_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x7c)%Z)) : word) = Some 13960883. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x7c : is_ecall 13960883 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x7c : decode_any 13960883 = Some (Op ALU_ADD 13 10 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x80 *)
Lemma RF_adler32_z_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x80)%Z)) : word) = Some 14005683. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x80 : is_ecall 14005683 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x80 : decode_any 14005683 = Some (Op ALU_SLTU 11 11 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x84 *)
Lemma RF_adler32_z_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x84)%Z)) : word) = Some 17208979. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x84 : is_ecall 17208979 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x84 : decode_any 17208979 = Some (ShiftImm ALU_SLL 13 13 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x88 *)
Lemma RF_adler32_z_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x88)%Z)) : word) = Some 1085277619. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x88 : is_ecall 1085277619 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x88 : decode_any 1085277619 = Some (Op ALU_SUB 11 0 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x8c *)
Lemma RF_adler32_z_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x8c)%Z)) : word) = Some 4658963. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x8c : is_ecall 4658963 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x8c : decode_any 4658963 = Some (ShiftImm ALU_SLL 14 14 4, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x90 *)
Lemma RF_adler32_z_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x90)%Z)) : word) = Some 15070643. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x90 : is_ecall 15070643 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x90 : decode_any 15070643 = Some (Op ALU_AND 11 11 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x94 *)
Lemma RF_adler32_z_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x94)%Z)) : word) = Some 11961779. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x94 : is_ecall 11961779 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x94 : decode_any 11961779 = Some (Op ALU_ADD 11 13 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x98 *)
Lemma RF_adler32_z_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x98)%Z)) : word) = Some 10872115. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x98 : is_ecall 10872115 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x98 : decode_any 10872115 = Some (Op ALU_OR 10 11 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x9c *)
Lemma RF_adler32_z_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x9c)%Z)) : word) = Some 1161822319. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x9c : is_ecall 1161822319 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x9c : decode_any 1161822319 = Some (Jal 0 1108, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xa0 *)
Lemma RF_adler32_z_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xa0)%Z)) : word) = Some 1141213283. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xa0 : is_ecall 1141213283 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xa0 : decode_any 1141213283 = Some (Branch BC_EQ 11 0 1104, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xa4 *)
Lemma RF_adler32_z_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xa4)%Z)) : word) = Some 16778515. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xa4 : is_ecall 16778515 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xa4 : decode_any 16778515 = Some (OpImm ALU_ADD 10 0 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xa8 *)
Lemma RF_adler32_z_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xa8)%Z)) : word) = Some 145128035. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xa8 : is_ecall 145128035 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xa8 : decode_any 145128035 = Some (Branch BC_GEU 12 10 148, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xac *)
Lemma RF_adler32_z_xac : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xac)%Z)) : word) = Some 33951331. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xac : is_ecall 33951331 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xac : decode_any 33951331 = Some (Branch BC_EQ 12 0 60, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xb0 *)
Lemma RF_adler32_z_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xb0)%Z)) : word) = Some 4294296851. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xb0 : is_ecall 4294296851 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xb0 : decode_any 4294296851 = Some (OpImm ALU_XOR 10 11 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xb4 *)
Lemma RF_adler32_z_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xb4)%Z)) : word) = Some 4294313491. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xb4 : is_ecall 4294313491 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xb4 : decode_any 4294313491 = Some (OpImm ALU_ADD 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xb8 *)
Lemma RF_adler32_z_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xb8)%Z)) : word) = Some 12936291. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xb8 : is_ecall 12936291 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xb8 : decode_any 12936291 = Some (Branch BC_LTU 10 12 8, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xbc *)
Lemma RF_adler32_z_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xbc)%Z)) : word) = Some 394515. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xbc : is_ecall 394515 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xbc : decode_any 394515 = Some (OpImm ALU_ADD 10 12 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xc0 *)
Lemma RF_adler32_z_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xc0)%Z)) : word) = Some 11863347. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xc0 : is_ecall 11863347 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xc0 : decode_any 11863347 = Some (Op ALU_ADD 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xc4 *)
Lemma RF_adler32_z_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xc4)%Z)) : word) = Some 1377555. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xc4 : is_ecall 1377555 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xc4 : decode_any 1377555 = Some (OpImm ALU_ADD 10 10 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xc8 *)
Lemma RF_adler32_z_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xc8)%Z)) : word) = Some 4293920275. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xc8 : is_ecall 4293920275 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xc8 : decode_any 4293920275 = Some (OpImm ALU_ADD 12 0 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xcc *)
Lemma RF_adler32_z_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xcc)%Z)) : word) = Some 1187348579. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xcc : is_ecall 1187348579 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xcc : decode_any 1187348579 = Some (Branch BC_EQ 11 12 1120, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xd0 *)
Lemma RF_adler32_z_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xd0)%Z)) : word) = Some 378755. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xd0 : is_ecall 378755 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xd0 : decode_any 378755 = Some (Load SZ1 false 15 11 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xd4 *)
Lemma RF_adler32_z_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xd4)%Z)) : word) = Some 1411091. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xd4 : is_ecall 1411091 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xd4 : decode_any 1411091 = Some (OpImm ALU_ADD 16 11 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xd8 *)
Lemma RF_adler32_z_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xd8)%Z)) : word) = Some 16189235. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xd8 : is_ecall 16189235 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xd8 : decode_any 16189235 = Some (Op ALU_ADD 14 14 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xdc *)
Lemma RF_adler32_z_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xdc)%Z)) : word) = Some 14091955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xdc : is_ecall 14091955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xdc : decode_any 14091955 = Some (Op ALU_ADD 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xe0 *)
Lemma RF_adler32_z_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xe0)%Z)) : word) = Some 525715. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xe0 : is_ecall 525715 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xe0 : decode_any 525715 = Some (OpImm ALU_ADD 11 16 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xe4 *)
Lemma RF_adler32_z_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xe4)%Z)) : word) = Some 4272428259. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xe4 : is_ecall 4272428259 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xe4 : decode_any 4272428259 = Some (Branch BC_NE 16 10 8168, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xe8 *)
Lemma RF_adler32_z_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xe8)%Z)) : word) = Some 66871. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xe8 : is_ecall 66871 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xe8 : decode_any 66871 = Some (Lui 10 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xec *)
Lemma RF_adler32_z_xec : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xec)%Z)) : word) = Some 4294903223. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xec : is_ecall 4294903223 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xec : decode_any 4294903223 = Some (Lui 11 1048560, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xf0 *)
Lemma RF_adler32_z_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xf0)%Z)) : word) = Some 4294927895. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xf0 : is_ecall 4294927895 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xf0 : decode_any 4294927895 = Some (Auipc 12 1048566, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xf4 *)
Lemma RF_adler32_z_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xf4)%Z)) : word) = Some 4278519707. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xf4 : is_ecall 4278519707 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xf4 : decode_any 4278519707 = Some (OpImm32 15 10 4080, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xf8 *)
Lemma RF_adler32_z_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xf8)%Z)) : word) = Some 16090523. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xf8 : is_ecall 16090523 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xf8 : decode_any 16090523 = Some (OpImm32 11 11 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0xfc *)
Lemma RF_adler32_z_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0xfc)%Z)) : word) = Some 2340828675. Proof. vm_refl. Qed.
Lemma RE_adler32_z_xfc : is_ecall 2340828675 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_xfc : decode_any 2340828675 = Some (Load SZ8 true 12 12 2232, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x100 *)
Lemma RF_adler32_z_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x100)%Z)) : word) = Some 15185843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x100 : is_ecall 15185843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x100 : decode_any 15185843 = Some (Op ALU_SLTU 15 15 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x104 *)
Lemma RF_adler32_z_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x104)%Z)) : word) = Some 1089472435. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x104 : is_ecall 1089472435 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x104 : decode_any 1089472435 = Some (Op ALU_SUB 15 0 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x108 *)
Lemma RF_adler32_z_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x108)%Z)) : word) = Some 12055987. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x108 : is_ecall 12055987 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x108 : decode_any 12055987 = Some (Op ALU_AND 11 15 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x10c *)
Lemma RF_adler32_z_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x10c)%Z)) : word) = Some 11994547. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x10c : is_ecall 11994547 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x10c : decode_any 11994547 = Some (Op ALU_ADD 11 14 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x110 *)
Lemma RF_adler32_z_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x110)%Z)) : word) = Some 46577203. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x110 : is_ecall 46577203 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x110 : decode_any 46577203 = Some (Mul M_MULHU 12 13 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x114 *)
Lemma RF_adler32_z_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x114)%Z)) : word) = Some 1086752563. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x114 : is_ecall 1086752563 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x114 : decode_any 1086752563 = Some (Op ALU_SUB 14 13 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x118 *)
Lemma RF_adler32_z_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x118)%Z)) : word) = Some 1529619. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x118 : is_ecall 1529619 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x118 : decode_any 1529619 = Some (ShiftImm ALU_SRL 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x11c *)
Lemma RF_adler32_z_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x11c)%Z)) : word) = Some 13043251. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x11c : is_ecall 13043251 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x11c : decode_any 13043251 = Some (Op ALU_ADD 12 14 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x120 *)
Lemma RF_adler32_z_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x120)%Z)) : word) = Some 16143891. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x120 : is_ecall 16143891 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x120 : decode_any 16143891 = Some (ShiftImm ALU_SRL 12 12 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x124 *)
Lemma RF_adler32_z_x124 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x124)%Z)) : word) = Some 4279567643. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x124 : is_ecall 4279567643 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x124 : decode_any 4279567643 = Some (OpImm32 10 10 4081, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x128 *)
Lemma RF_adler32_z_x128 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x128)%Z)) : word) = Some 44434739. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x128 : is_ecall 44434739 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x128 : decode_any 44434739 = Some (Mul M_MUL 10 12 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x12c *)
Lemma RF_adler32_z_x12c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x12c)%Z)) : word) = Some 1084655283. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x12c : is_ecall 1084655283 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x12c : decode_any 1084655283 = Some (Op ALU_SUB 13 13 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x130 *)
Lemma RF_adler32_z_x130 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x130)%Z)) : word) = Some 17208595. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x130 : is_ecall 17208595 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x130 : decode_any 17208595 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x134 *)
Lemma RF_adler32_z_x134 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x134)%Z)) : word) = Some 11887923. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x134 : is_ecall 11887923 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x134 : decode_any 11887923 = Some (Op ALU_OR 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x138 *)
Lemma RF_adler32_z_x138 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x138)%Z)) : word) = Some 998244463. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x138 : is_ecall 998244463 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x138 : decode_any 998244463 = Some (Jal 0 952, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x13c *)
Lemma RF_adler32_z_x13c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x13c)%Z)) : word) = Some 4609299. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x13c : is_ecall 4609299 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x13c : decode_any 4609299 = Some (ShiftImm ALU_SRL 10 12 4, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x140 *)
Lemma RF_adler32_z_x140 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x140)%Z)) : word) = Some 363857811. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x140 : is_ecall 363857811 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x140 : decode_any 363857811 = Some (OpImm ALU_ADD 15 0 347, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x144 *)
Lemma RF_adler32_z_x144 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x144)%Z)) : word) = Some 519397475. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x144 : is_ecall 519397475 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x144 : decode_any 519397475 = Some (Branch BC_LTU 10 15 480, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x148 *)
Lemma RF_adler32_z_x148 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x148)%Z)) : word) = Some 4294965943. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x148 : is_ecall 4294965943 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x148 : decode_any 4294965943 = Some (Lui 21 1048575, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x14c *)
Lemma RF_adler32_z_x14c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x14c)%Z)) : word) = Some 6967. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x14c : is_ecall 6967 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x14c : decode_any 6967 = Some (Lui 22 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x150 *)
Lemma RF_adler32_z_x150 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x150)%Z)) : word) = Some 4293920019. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x150 : is_ecall 4293920019 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x150 : decode_any 4293920019 = Some (OpImm ALU_ADD 10 0 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x154 *)
Lemma RF_adler32_z_x154 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x154)%Z)) : word) = Some 4291823507. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x154 : is_ecall 4291823507 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x154 : decode_any 4291823507 = Some (OpImm ALU_ADD 15 0 4093, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x158 *)
Lemma RF_adler32_z_x158 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x158)%Z)) : word) = Some 4290775059. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x158 : is_ecall 4290775059 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x158 : decode_any 4290775059 = Some (OpImm ALU_ADD 16 0 4092, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x15c *)
Lemma RF_adler32_z_x15c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x15c)%Z)) : word) = Some 4289726611. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x15c : is_ecall 4289726611 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x15c : decode_any 4289726611 = Some (OpImm ALU_ADD 17 0 4091, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x160 *)
Lemma RF_adler32_z_x160 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x160)%Z)) : word) = Some 4288676499. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x160 : is_ecall 4288676499 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x160 : decode_any 4288676499 = Some (OpImm ALU_ADD 5 0 4090, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x164 *)
Lemma RF_adler32_z_x164 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x164)%Z)) : word) = Some 4287628051. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x164 : is_ecall 4287628051 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x164 : decode_any 4287628051 = Some (OpImm ALU_ADD 6 0 4089, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x168 *)
Lemma RF_adler32_z_x168 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x168)%Z)) : word) = Some 4286579603. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x168 : is_ecall 4286579603 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x168 : decode_any 4286579603 = Some (OpImm ALU_ADD 7 0 4088, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x16c *)
Lemma RF_adler32_z_x16c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x16c)%Z)) : word) = Some 4285533715. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x16c : is_ecall 4285533715 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x16c : decode_any 4285533715 = Some (OpImm ALU_ADD 28 0 4087, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x170 *)
Lemma RF_adler32_z_x170 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x170)%Z)) : word) = Some 4284485267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x170 : is_ecall 4284485267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x170 : decode_any 4284485267 = Some (OpImm ALU_ADD 29 0 4086, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x174 *)
Lemma RF_adler32_z_x174 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x174)%Z)) : word) = Some 4283436819. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x174 : is_ecall 4283436819 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x174 : decode_any 4283436819 = Some (OpImm ALU_ADD 30 0 4085, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x178 *)
Lemma RF_adler32_z_x178 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x178)%Z)) : word) = Some 4282388371. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x178 : is_ecall 4282388371 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x178 : decode_any 4282388371 = Some (OpImm ALU_ADD 31 0 4084, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x17c *)
Lemma RF_adler32_z_x17c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x17c)%Z)) : word) = Some 4281336851. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x17c : is_ecall 4281336851 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x17c : decode_any 4281336851 = Some (OpImm ALU_ADD 8 0 4083, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x180 *)
Lemma RF_adler32_z_x180 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x180)%Z)) : word) = Some 4280288403. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x180 : is_ecall 4280288403 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x180 : decode_any 4280288403 = Some (OpImm ALU_ADD 9 0 4082, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x184 *)
Lemma RF_adler32_z_x184 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x184)%Z)) : word) = Some 4279240979. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x184 : is_ecall 4279240979 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x184 : decode_any 4279240979 = Some (OpImm ALU_ADD 18 0 4081, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x188 *)
Lemma RF_adler32_z_x188 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x188)%Z)) : word) = Some 4278192531. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x188 : is_ecall 4278192531 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x188 : decode_any 4278192531 = Some (OpImm ALU_ADD 19 0 4080, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x18c *)
Lemma RF_adler32_z_x18c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x18c)%Z)) : word) = Some 4277144083. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x18c : is_ecall 4277144083 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x18c : decode_any 4277144083 = Some (OpImm ALU_ADD 20 0 4079, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x190 *)
Lemma RF_adler32_z_x190 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x190)%Z)) : word) = Some 4294929303. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x190 : is_ecall 4294929303 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x190 : decode_any 4294929303 = Some (Auipc 23 1048566, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x194 *)
Lemma RF_adler32_z_x194 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x194)%Z)) : word) = Some 2768931483. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x194 : is_ecall 2768931483 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x194 : decode_any 2768931483 = Some (OpImm32 21 21 2640, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x198 *)
Lemma RF_adler32_z_x198 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x198)%Z)) : word) = Some 22100003. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x198 : is_ecall 22100003 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x198 : decode_any 22100003 = Some (Store SZ8 2 21 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x19c *)
Lemma RF_adler32_z_x19c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x19c)%Z)) : word) = Some 1527450267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x19c : is_ecall 1527450267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x19c : decode_any 1527450267 = Some (OpImm32 21 22 1456, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1a0 *)
Lemma RF_adler32_z_x1a0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1a0)%Z)) : word) = Some 22098979. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1a0 : is_ecall 22098979 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1a0 : decode_any 22098979 = Some (Store SZ8 2 21 8, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1a4 *)
Lemma RF_adler32_z_x1a4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1a4)%Z)) : word) = Some 2173418371. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1a4 : is_ecall 2173418371 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1a4 : decode_any 2173418371 = Some (Load SZ8 true 23 23 2072, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1a8 *)
Lemma RF_adler32_z_x1a8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1a8)%Z)) : word) = Some 68663. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1a8 : is_ecall 68663 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1a8 : decode_any 68663 = Some (Lui 24 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1ac *)
Lemma RF_adler32_z_x1ac : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1ac)%Z)) : word) = Some 4280028187. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1ac : is_ecall 4280028187 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1ac : decode_any 4280028187 = Some (OpImm32 24 24 4081, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1b0 *)
Lemma RF_adler32_z_x1b0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1b0)%Z)) : word) = Some 363795. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1b0 : is_ecall 363795 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1b0 : decode_any 363795 = Some (OpImm ALU_ADD 26 11 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1b4 *)
Lemma RF_adler32_z_x1b4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1b4)%Z)) : word) = Some 16856451. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1b4 : is_ecall 16856451 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1b4 : decode_any 16856451 = Some (Load SZ8 true 11 2 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1b8 *)
Lemma RF_adler32_z_x1b8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1b8)%Z)) : word) = Some 11929139. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1b8 : is_ecall 11929139 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1b8 : decode_any 11929139 = Some (Op ALU_ADD 12 12 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1bc *)
Lemma RF_adler32_z_x1bc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1bc)%Z)) : word) = Some 8467843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1bc : is_ecall 8467843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1bc : decode_any 8467843 = Some (Load SZ8 true 11 2 8, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1c0 *)
Lemma RF_adler32_z_x1c0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1c0)%Z)) : word) = Some 12387763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1c0 : is_ecall 12387763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1c0 : decode_any 12387763 = Some (Op ALU_ADD 11 26 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1c4 *)
Lemma RF_adler32_z_x1c4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1c4)%Z)) : word) = Some 3931114899. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1c4 : is_ecall 3931114899 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1c4 : decode_any 3931114899 = Some (OpImm ALU_ADD 27 0 3749, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1c8 *)
Lemma RF_adler32_z_x1c8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1c8)%Z)) : word) = Some 917308003. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1c8 : is_ecall 917308003 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1c8 : decode_any 917308003 = Some (Branch BC_EQ 26 10 868, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1cc *)
Lemma RF_adler32_z_x1cc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1cc)%Z)) : word) = Some 933748835. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1cc : is_ecall 933748835 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1cc : decode_any 933748835 = Some (Branch BC_LTU 15 26 864, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1d0 *)
Lemma RF_adler32_z_x1d0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1d0)%Z)) : word) = Some 900230755. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1d0 : is_ecall 900230755 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1d0 : decode_any 900230755 = Some (Branch BC_LTU 16 26 860, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1d4 *)
Lemma RF_adler32_z_x1d4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1d4)%Z)) : word) = Some 900263011. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1d4 : is_ecall 900263011 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1d4 : decode_any 900263011 = Some (Branch BC_LTU 17 26 856, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1d8 *)
Lemma RF_adler32_z_x1d8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1d8)%Z)) : word) = Some 899869283. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1d8 : is_ecall 899869283 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1d8 : decode_any 899869283 = Some (Branch BC_LTU 5 26 852, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1dc *)
Lemma RF_adler32_z_x1dc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1dc)%Z)) : word) = Some 899901539. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1dc : is_ecall 899901539 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1dc : decode_any 899901539 = Some (Branch BC_LTU 6 26 848, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1e0 *)
Lemma RF_adler32_z_x1e0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1e0)%Z)) : word) = Some 899933795. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1e0 : is_ecall 899933795 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1e0 : decode_any 899933795 = Some (Branch BC_LTU 7 26 844, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1e4 *)
Lemma RF_adler32_z_x1e4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1e4)%Z)) : word) = Some 900621411. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1e4 : is_ecall 900621411 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1e4 : decode_any 900621411 = Some (Branch BC_LTU 28 26 840, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1e8 *)
Lemma RF_adler32_z_x1e8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1e8)%Z)) : word) = Some 900653667. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1e8 : is_ecall 900653667 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1e8 : decode_any 900653667 = Some (Branch BC_LTU 29 26 836, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1ec *)
Lemma RF_adler32_z_x1ec : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1ec)%Z)) : word) = Some 900685923. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1ec : is_ecall 900685923 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1ec : decode_any 900685923 = Some (Branch BC_LTU 30 26 832, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1f0 *)
Lemma RF_adler32_z_x1f0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1f0)%Z)) : word) = Some 867167843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1f0 : is_ecall 867167843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1f0 : decode_any 867167843 = Some (Branch BC_LTU 31 26 828, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1f4 *)
Lemma RF_adler32_z_x1f4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1f4)%Z)) : word) = Some 866413667. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1f4 : is_ecall 866413667 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1f4 : decode_any 866413667 = Some (Branch BC_LTU 8 26 824, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1f8 *)
Lemma RF_adler32_z_x1f8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1f8)%Z)) : word) = Some 866445923. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1f8 : is_ecall 866445923 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1f8 : decode_any 866445923 = Some (Branch BC_LTU 9 26 820, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x1fc *)
Lemma RF_adler32_z_x1fc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x1fc)%Z)) : word) = Some 866740323. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x1fc : is_ecall 866740323 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x1fc : decode_any 866740323 = Some (Branch BC_LTU 18 26 816, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x200 *)
Lemma RF_adler32_z_x200 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x200)%Z)) : word) = Some 866772579. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x200 : is_ecall 866772579 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x200 : decode_any 866772579 = Some (Branch BC_LTU 19 26 812, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x204 *)
Lemma RF_adler32_z_x204 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x204)%Z)) : word) = Some 866804835. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x204 : is_ecall 866804835 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x204 : decode_any 866804835 = Some (Branch BC_LTU 20 26 808, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x208 *)
Lemma RF_adler32_z_x208 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x208)%Z)) : word) = Some 868483. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x208 : is_ecall 868483 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x208 : decode_any 868483 = Some (Load SZ1 false 1 26 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x20c *)
Lemma RF_adler32_z_x20c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x20c)%Z)) : word) = Some 1920131. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x20c : is_ecall 1920131 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x20c : decode_any 1920131 = Some (Load SZ1 false 25 26 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x210 *)
Lemma RF_adler32_z_x210 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x210)%Z)) : word) = Some 2968195. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x210 : is_ecall 2968195 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x210 : decode_any 2968195 = Some (Load SZ1 false 21 26 2, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x214 *)
Lemma RF_adler32_z_x214 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x214)%Z)) : word) = Some 4016899. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x214 : is_ecall 4016899 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x214 : decode_any 4016899 = Some (Load SZ1 false 22 26 3, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x218 *)
Lemma RF_adler32_z_x218 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x218)%Z)) : word) = Some 1509171. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x218 : is_ecall 1509171 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x218 : decode_any 1509171 = Some (Op ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x21c *)
Lemma RF_adler32_z_x21c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x21c)%Z)) : word) = Some 14091955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x21c : is_ecall 14091955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x21c : decode_any 14091955 = Some (Op ALU_ADD 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x220 *)
Lemma RF_adler32_z_x220 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x220)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x220 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x220 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x224 *)
Lemma RF_adler32_z_x224 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x224)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x224 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x224 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x228 *)
Lemma RF_adler32_z_x228 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x228)%Z)) : word) = Some 22480691. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x228 : is_ecall 22480691 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x228 : decode_any 22480691 = Some (Op ALU_ADD 14 14 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x22c *)
Lemma RF_adler32_z_x22c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x22c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x22c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x22c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x230 *)
Lemma RF_adler32_z_x230 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x230)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x230 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x230 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x234 *)
Lemma RF_adler32_z_x234 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x234)%Z)) : word) = Some 5065347. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x234 : is_ecall 5065347 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x234 : decode_any 5065347 = Some (Load SZ1 false 21 26 4, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x238 *)
Lemma RF_adler32_z_x238 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x238)%Z)) : word) = Some 6114051. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x238 : is_ecall 6114051 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x238 : decode_any 6114051 = Some (Load SZ1 false 22 26 5, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x23c *)
Lemma RF_adler32_z_x23c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x23c)%Z)) : word) = Some 7163011. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x23c : is_ecall 7163011 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x23c : decode_any 7163011 = Some (Load SZ1 false 25 26 6, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x240 *)
Lemma RF_adler32_z_x240 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x240)%Z)) : word) = Some 8208515. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x240 : is_ecall 8208515 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x240 : decode_any 8208515 = Some (Load SZ1 false 1 26 7, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x244 *)
Lemma RF_adler32_z_x244 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x244)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x244 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x244 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x248 *)
Lemma RF_adler32_z_x248 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x248)%Z)) : word) = Some 22480691. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x248 : is_ecall 22480691 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x248 : decode_any 22480691 = Some (Op ALU_ADD 14 14 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x24c *)
Lemma RF_adler32_z_x24c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x24c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x24c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x24c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x250 *)
Lemma RF_adler32_z_x250 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x250)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x250 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x250 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x254 *)
Lemma RF_adler32_z_x254 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x254)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x254 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x254 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x258 *)
Lemma RF_adler32_z_x258 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x258)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x258 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x258 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x25c *)
Lemma RF_adler32_z_x25c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x25c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x25c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x25c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x260 *)
Lemma RF_adler32_z_x260 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x260)%Z)) : word) = Some 1509171. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x260 : is_ecall 1509171 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x260 : decode_any 1509171 = Some (Op ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x264 *)
Lemma RF_adler32_z_x264 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x264)%Z)) : word) = Some 9259651. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x264 : is_ecall 9259651 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x264 : decode_any 9259651 = Some (Load SZ1 false 21 26 8, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x268 *)
Lemma RF_adler32_z_x268 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x268)%Z)) : word) = Some 10308355. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x268 : is_ecall 10308355 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x268 : decode_any 10308355 = Some (Load SZ1 false 22 26 9, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x26c *)
Lemma RF_adler32_z_x26c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x26c)%Z)) : word) = Some 11357315. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x26c : is_ecall 11357315 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x26c : decode_any 11357315 = Some (Load SZ1 false 25 26 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x270 *)
Lemma RF_adler32_z_x270 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x270)%Z)) : word) = Some 12402819. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x270 : is_ecall 12402819 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x270 : decode_any 12402819 = Some (Load SZ1 false 1 26 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x274 *)
Lemma RF_adler32_z_x274 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x274)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x274 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x274 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x278 *)
Lemma RF_adler32_z_x278 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x278)%Z)) : word) = Some 22480691. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x278 : is_ecall 22480691 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x278 : decode_any 22480691 = Some (Op ALU_ADD 14 14 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x27c *)
Lemma RF_adler32_z_x27c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x27c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x27c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x27c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x280 *)
Lemma RF_adler32_z_x280 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x280)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x280 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x280 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x284 *)
Lemma RF_adler32_z_x284 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x284)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x284 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x284 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x288 *)
Lemma RF_adler32_z_x288 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x288)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x288 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x288 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x28c *)
Lemma RF_adler32_z_x28c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x28c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x28c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x28c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x290 *)
Lemma RF_adler32_z_x290 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x290)%Z)) : word) = Some 1509171. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x290 : is_ecall 1509171 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x290 : decode_any 1509171 = Some (Op ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x294 *)
Lemma RF_adler32_z_x294 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x294)%Z)) : word) = Some 13453955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x294 : is_ecall 13453955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x294 : decode_any 13453955 = Some (Load SZ1 false 21 26 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x298 *)
Lemma RF_adler32_z_x298 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x298)%Z)) : word) = Some 14502659. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x298 : is_ecall 14502659 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x298 : decode_any 14502659 = Some (Load SZ1 false 22 26 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x29c *)
Lemma RF_adler32_z_x29c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x29c)%Z)) : word) = Some 15551619. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x29c : is_ecall 15551619 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x29c : decode_any 15551619 = Some (Load SZ1 false 25 26 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2a0 *)
Lemma RF_adler32_z_x2a0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2a0)%Z)) : word) = Some 16597123. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2a0 : is_ecall 16597123 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2a0 : decode_any 16597123 = Some (Load SZ1 false 1 26 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2a4 *)
Lemma RF_adler32_z_x2a4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2a4)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2a4 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2a4 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2a8 *)
Lemma RF_adler32_z_x2a8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2a8)%Z)) : word) = Some 22480691. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2a8 : is_ecall 22480691 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2a8 : decode_any 22480691 = Some (Op ALU_ADD 14 14 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2ac *)
Lemma RF_adler32_z_x2ac : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2ac)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2ac : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2ac : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2b0 *)
Lemma RF_adler32_z_x2b0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2b0)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2b0 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2b0 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2b4 *)
Lemma RF_adler32_z_x2b4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2b4)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2b4 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2b4 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2b8 *)
Lemma RF_adler32_z_x2b8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2b8)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2b8 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2b8 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2bc *)
Lemma RF_adler32_z_x2bc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2bc)%Z)) : word) = Some 1936795. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2bc : is_ecall 1936795 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2bc : decode_any 1936795 = Some (OpImm32 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2c0 *)
Lemma RF_adler32_z_x2c0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2c0)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2c0 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2c0 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2c4 *)
Lemma RF_adler32_z_x2c4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2c4)%Z)) : word) = Some 1509171. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2c4 : is_ecall 1509171 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2c4 : decode_any 1509171 = Some (Op ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2c8 *)
Lemma RF_adler32_z_x2c8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2c8)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2c8 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2c8 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2cc *)
Lemma RF_adler32_z_x2cc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2cc)%Z)) : word) = Some 17632531. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2cc : is_ecall 17632531 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2cc : decode_any 17632531 = Some (OpImm ALU_ADD 26 26 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2d0 *)
Lemma RF_adler32_z_x2d0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2d0)%Z)) : word) = Some 3993869539. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2d0 : is_ecall 3993869539 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2d0 : decode_any 3993869539 = Some (Branch BC_NE 27 0 7928, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2d4 *)
Lemma RF_adler32_z_x2d4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2d4)%Z)) : word) = Some 58145459. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2d4 : is_ecall 58145459 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2d4 : decode_any 58145459 = Some (Mul M_MULHU 21 14 23, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2d8 *)
Lemma RF_adler32_z_x2d8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2d8)%Z)) : word) = Some 58112819. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2d8 : is_ecall 58112819 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2d8 : decode_any 58112819 = Some (Mul M_MULHU 22 13 23, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2dc *)
Lemma RF_adler32_z_x2dc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2dc)%Z)) : word) = Some 1096223923. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2dc : is_ecall 1096223923 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2dc : decode_any 1096223923 = Some (Op ALU_SUB 25 14 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2e0 *)
Lemma RF_adler32_z_x2e0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2e0)%Z)) : word) = Some 1891475. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2e0 : is_ecall 1891475 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2e0 : decode_any 1891475 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2e4 *)
Lemma RF_adler32_z_x2e4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2e4)%Z)) : word) = Some 22842035. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2e4 : is_ecall 22842035 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2e4 : decode_any 22842035 = Some (Op ALU_ADD 21 25 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2e8 *)
Lemma RF_adler32_z_x2e8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2e8)%Z)) : word) = Some 1097239731. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2e8 : is_ecall 1097239731 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2e8 : decode_any 1097239731 = Some (Op ALU_SUB 25 13 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2ec *)
Lemma RF_adler32_z_x2ec : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2ec)%Z)) : word) = Some 1891475. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2ec : is_ecall 1891475 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2ec : decode_any 1891475 = Some (ShiftImm ALU_SRL 25 25 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2f0 *)
Lemma RF_adler32_z_x2f0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2f0)%Z)) : word) = Some 23890739. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2f0 : is_ecall 23890739 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2f0 : decode_any 23890739 = Some (Op ALU_ADD 22 25 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2f4 *)
Lemma RF_adler32_z_x2f4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2f4)%Z)) : word) = Some 16439955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2f4 : is_ecall 16439955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2f4 : decode_any 16439955 = Some (ShiftImm ALU_SRL 21 21 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2f8 *)
Lemma RF_adler32_z_x2f8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2f8)%Z)) : word) = Some 59411123. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2f8 : is_ecall 59411123 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2f8 : decode_any 59411123 = Some (Mul M_MUL 21 21 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x2fc *)
Lemma RF_adler32_z_x2fc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x2fc)%Z)) : word) = Some 1096222515. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x2fc : is_ecall 1096222515 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x2fc : decode_any 1096222515 = Some (Op ALU_SUB 14 14 21, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x300 *)
Lemma RF_adler32_z_x300 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x300)%Z)) : word) = Some 4610707. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x300 : is_ecall 4610707 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x300 : decode_any 4610707 = Some (ShiftImm ALU_SRL 21 12 4, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x304 *)
Lemma RF_adler32_z_x304 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x304)%Z)) : word) = Some 16472851. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x304 : is_ecall 16472851 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x304 : decode_any 16472851 = Some (ShiftImm ALU_SRL 22 22 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x308 *)
Lemma RF_adler32_z_x308 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x308)%Z)) : word) = Some 59444019. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x308 : is_ecall 59444019 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x308 : decode_any 59444019 = Some (Mul M_MUL 22 22 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x30c *)
Lemma RF_adler32_z_x30c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x30c)%Z)) : word) = Some 1097238195. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x30c : is_ecall 1097238195 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x30c : decode_any 1097238195 = Some (Op ALU_SUB 13 13 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x310 *)
Lemma RF_adler32_z_x310 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x310)%Z)) : word) = Some 362810131. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x310 : is_ecall 362810131 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x310 : decode_any 362810131 = Some (OpImm ALU_ADD 22 0 346, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x314 *)
Lemma RF_adler32_z_x314 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x314)%Z)) : word) = Some 3915083491. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x314 : is_ecall 3915083491 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x314 : decode_any 3915083491 = Some (Branch BC_LTU 22 21 7836, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x318 *)
Lemma RF_adler32_z_x318 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x318)%Z)) : word) = Some 470157411. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x318 : is_ecall 470157411 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x318 : decode_any 470157411 = Some (Branch BC_EQ 12 0 464, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x31c *)
Lemma RF_adler32_z_x31c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x31c)%Z)) : word) = Some 16778515. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x31c : is_ecall 16778515 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x31c : decode_any 16778515 = Some (OpImm ALU_ADD 10 0 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x320 *)
Lemma RF_adler32_z_x320 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x320)%Z)) : word) = Some 380002403. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x320 : is_ecall 380002403 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x320 : decode_any 380002403 = Some (Branch BC_LTU 12 10 352, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x324 *)
Lemma RF_adler32_z_x324 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x324)%Z)) : word) = Some 4293920019. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x324 : is_ecall 4293920019 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x324 : decode_any 4293920019 = Some (OpImm ALU_ADD 10 0 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x328 *)
Lemma RF_adler32_z_x328 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x328)%Z)) : word) = Some 4291823507. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x328 : is_ecall 4291823507 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x328 : decode_any 4291823507 = Some (OpImm ALU_ADD 15 0 4093, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x32c *)
Lemma RF_adler32_z_x32c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x32c)%Z)) : word) = Some 4290775059. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x32c : is_ecall 4290775059 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x32c : decode_any 4290775059 = Some (OpImm ALU_ADD 16 0 4092, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x330 *)
Lemma RF_adler32_z_x330 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x330)%Z)) : word) = Some 4289726611. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x330 : is_ecall 4289726611 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x330 : decode_any 4289726611 = Some (OpImm ALU_ADD 17 0 4091, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x334 *)
Lemma RF_adler32_z_x334 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x334)%Z)) : word) = Some 4288676499. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x334 : is_ecall 4288676499 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x334 : decode_any 4288676499 = Some (OpImm ALU_ADD 5 0 4090, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x338 *)
Lemma RF_adler32_z_x338 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x338)%Z)) : word) = Some 4287628051. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x338 : is_ecall 4287628051 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x338 : decode_any 4287628051 = Some (OpImm ALU_ADD 6 0 4089, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x33c *)
Lemma RF_adler32_z_x33c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x33c)%Z)) : word) = Some 4286579603. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x33c : is_ecall 4286579603 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x33c : decode_any 4286579603 = Some (OpImm ALU_ADD 7 0 4088, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x340 *)
Lemma RF_adler32_z_x340 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x340)%Z)) : word) = Some 4285533715. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x340 : is_ecall 4285533715 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x340 : decode_any 4285533715 = Some (OpImm ALU_ADD 28 0 4087, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x344 *)
Lemma RF_adler32_z_x344 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x344)%Z)) : word) = Some 4284485267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x344 : is_ecall 4284485267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x344 : decode_any 4284485267 = Some (OpImm ALU_ADD 29 0 4086, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x348 *)
Lemma RF_adler32_z_x348 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x348)%Z)) : word) = Some 4283436819. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x348 : is_ecall 4283436819 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x348 : decode_any 4283436819 = Some (OpImm ALU_ADD 30 0 4085, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x34c *)
Lemma RF_adler32_z_x34c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x34c)%Z)) : word) = Some 4282388371. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x34c : is_ecall 4282388371 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x34c : decode_any 4282388371 = Some (OpImm ALU_ADD 31 0 4084, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x350 *)
Lemma RF_adler32_z_x350 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x350)%Z)) : word) = Some 4281336851. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x350 : is_ecall 4281336851 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x350 : decode_any 4281336851 = Some (OpImm ALU_ADD 8 0 4083, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x354 *)
Lemma RF_adler32_z_x354 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x354)%Z)) : word) = Some 4280288403. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x354 : is_ecall 4280288403 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x354 : decode_any 4280288403 = Some (OpImm ALU_ADD 9 0 4082, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x358 *)
Lemma RF_adler32_z_x358 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x358)%Z)) : word) = Some 4279240979. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x358 : is_ecall 4279240979 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x358 : decode_any 4279240979 = Some (OpImm ALU_ADD 18 0 4081, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x35c *)
Lemma RF_adler32_z_x35c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x35c)%Z)) : word) = Some 4278192531. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x35c : is_ecall 4278192531 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x35c : decode_any 4278192531 = Some (OpImm ALU_ADD 19 0 4080, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x360 *)
Lemma RF_adler32_z_x360 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x360)%Z)) : word) = Some 4277144083. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x360 : is_ecall 4277144083 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x360 : decode_any 4277144083 = Some (OpImm ALU_ADD 20 0 4079, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x364 *)
Lemma RF_adler32_z_x364 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x364)%Z)) : word) = Some 15731347. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x364 : is_ecall 15731347 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x364 : decode_any 15731347 = Some (OpImm ALU_ADD 21 0 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x368 *)
Lemma RF_adler32_z_x368 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x368)%Z)) : word) = Some 480608867. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x368 : is_ecall 480608867 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x368 : decode_any 480608867 = Some (Branch BC_EQ 11 10 452, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x36c *)
Lemma RF_adler32_z_x36c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x36c)%Z)) : word) = Some 481812579. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x36c : is_ecall 481812579 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x36c : decode_any 481812579 = Some (Branch BC_LTU 15 11 448, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x370 *)
Lemma RF_adler32_z_x370 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x370)%Z)) : word) = Some 448294499. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x370 : is_ecall 448294499 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x370 : decode_any 448294499 = Some (Branch BC_LTU 16 11 444, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x374 *)
Lemma RF_adler32_z_x374 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x374)%Z)) : word) = Some 448326755. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x374 : is_ecall 448326755 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x374 : decode_any 448326755 = Some (Branch BC_LTU 17 11 440, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x378 *)
Lemma RF_adler32_z_x378 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x378)%Z)) : word) = Some 447933027. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x378 : is_ecall 447933027 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x378 : decode_any 447933027 = Some (Branch BC_LTU 5 11 436, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x37c *)
Lemma RF_adler32_z_x37c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x37c)%Z)) : word) = Some 447965283. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x37c : is_ecall 447965283 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x37c : decode_any 447965283 = Some (Branch BC_LTU 6 11 432, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x380 *)
Lemma RF_adler32_z_x380 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x380)%Z)) : word) = Some 447997539. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x380 : is_ecall 447997539 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x380 : decode_any 447997539 = Some (Branch BC_LTU 7 11 428, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x384 *)
Lemma RF_adler32_z_x384 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x384)%Z)) : word) = Some 448685155. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x384 : is_ecall 448685155 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x384 : decode_any 448685155 = Some (Branch BC_LTU 28 11 424, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x388 *)
Lemma RF_adler32_z_x388 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x388)%Z)) : word) = Some 448717411. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x388 : is_ecall 448717411 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x388 : decode_any 448717411 = Some (Branch BC_LTU 29 11 420, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x38c *)
Lemma RF_adler32_z_x38c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x38c)%Z)) : word) = Some 448749667. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x38c : is_ecall 448749667 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x38c : decode_any 448749667 = Some (Branch BC_LTU 30 11 416, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x390 *)
Lemma RF_adler32_z_x390 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x390)%Z)) : word) = Some 415231587. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x390 : is_ecall 415231587 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x390 : decode_any 415231587 = Some (Branch BC_LTU 31 11 412, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x394 *)
Lemma RF_adler32_z_x394 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x394)%Z)) : word) = Some 414477411. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x394 : is_ecall 414477411 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x394 : decode_any 414477411 = Some (Branch BC_LTU 8 11 408, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x398 *)
Lemma RF_adler32_z_x398 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x398)%Z)) : word) = Some 414509667. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x398 : is_ecall 414509667 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x398 : decode_any 414509667 = Some (Branch BC_LTU 9 11 404, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x39c *)
Lemma RF_adler32_z_x39c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x39c)%Z)) : word) = Some 414804067. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x39c : is_ecall 414804067 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x39c : decode_any 414804067 = Some (Branch BC_LTU 18 11 400, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3a0 *)
Lemma RF_adler32_z_x3a0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3a0)%Z)) : word) = Some 414836323. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3a0 : is_ecall 414836323 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3a0 : decode_any 414836323 = Some (Branch BC_LTU 19 11 396, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3a4 *)
Lemma RF_adler32_z_x3a4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3a4)%Z)) : word) = Some 414868579. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3a4 : is_ecall 414868579 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3a4 : decode_any 414868579 = Some (Branch BC_LTU 20 11 392, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3a8 *)
Lemma RF_adler32_z_x3a8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3a8)%Z)) : word) = Some 379651. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3a8 : is_ecall 379651 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3a8 : decode_any 379651 = Some (Load SZ1 false 22 11 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3ac *)
Lemma RF_adler32_z_x3ac : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3ac)%Z)) : word) = Some 1428355. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3ac : is_ecall 1428355 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3ac : decode_any 1428355 = Some (Load SZ1 false 23 11 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3b0 *)
Lemma RF_adler32_z_x3b0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3b0)%Z)) : word) = Some 2477059. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3b0 : is_ecall 2477059 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3b0 : decode_any 2477059 = Some (Load SZ1 false 24 11 2, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3b4 *)
Lemma RF_adler32_z_x3b4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3b4)%Z)) : word) = Some 3525763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3b4 : is_ecall 3525763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3b4 : decode_any 3525763 = Some (Load SZ1 false 25 11 3, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3b8 *)
Lemma RF_adler32_z_x3b8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3b8)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3b8 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3b8 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3bc *)
Lemma RF_adler32_z_x3bc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3bc)%Z)) : word) = Some 14091955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3bc : is_ecall 14091955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3bc : decode_any 14091955 = Some (Op ALU_ADD 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3c0 *)
Lemma RF_adler32_z_x3c0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3c0)%Z)) : word) = Some 24577843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3c0 : is_ecall 24577843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3c0 : decode_any 24577843 = Some (Op ALU_ADD 14 14 23, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3c4 *)
Lemma RF_adler32_z_x3c4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3c4)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3c4 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3c4 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3c8 *)
Lemma RF_adler32_z_x3c8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3c8)%Z)) : word) = Some 25626419. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3c8 : is_ecall 25626419 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3c8 : decode_any 25626419 = Some (Op ALU_ADD 14 14 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3cc *)
Lemma RF_adler32_z_x3cc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3cc)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3cc : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3cc : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3d0 *)
Lemma RF_adler32_z_x3d0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3d0)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3d0 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3d0 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3d4 *)
Lemma RF_adler32_z_x3d4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3d4)%Z)) : word) = Some 4573955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3d4 : is_ecall 4573955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3d4 : decode_any 4573955 = Some (Load SZ1 false 22 11 4, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3d8 *)
Lemma RF_adler32_z_x3d8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3d8)%Z)) : word) = Some 5622659. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3d8 : is_ecall 5622659 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3d8 : decode_any 5622659 = Some (Load SZ1 false 23 11 5, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3dc *)
Lemma RF_adler32_z_x3dc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3dc)%Z)) : word) = Some 6671363. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3dc : is_ecall 6671363 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3dc : decode_any 6671363 = Some (Load SZ1 false 24 11 6, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3e0 *)
Lemma RF_adler32_z_x3e0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3e0)%Z)) : word) = Some 7720067. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3e0 : is_ecall 7720067 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3e0 : decode_any 7720067 = Some (Load SZ1 false 25 11 7, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3e4 *)
Lemma RF_adler32_z_x3e4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3e4)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3e4 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3e4 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3e8 *)
Lemma RF_adler32_z_x3e8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3e8)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3e8 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3e8 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3ec *)
Lemma RF_adler32_z_x3ec : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3ec)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3ec : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3ec : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3f0 *)
Lemma RF_adler32_z_x3f0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3f0)%Z)) : word) = Some 24577843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3f0 : is_ecall 24577843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3f0 : decode_any 24577843 = Some (Op ALU_ADD 14 14 23, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3f4 *)
Lemma RF_adler32_z_x3f4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3f4)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3f4 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3f4 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3f8 *)
Lemma RF_adler32_z_x3f8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3f8)%Z)) : word) = Some 25626419. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3f8 : is_ecall 25626419 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3f8 : decode_any 25626419 = Some (Op ALU_ADD 14 14 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x3fc *)
Lemma RF_adler32_z_x3fc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x3fc)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x3fc : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x3fc : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x400 *)
Lemma RF_adler32_z_x400 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x400)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x400 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x400 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x404 *)
Lemma RF_adler32_z_x404 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x404)%Z)) : word) = Some 8768259. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x404 : is_ecall 8768259 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x404 : decode_any 8768259 = Some (Load SZ1 false 22 11 8, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x408 *)
Lemma RF_adler32_z_x408 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x408)%Z)) : word) = Some 9816963. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x408 : is_ecall 9816963 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x408 : decode_any 9816963 = Some (Load SZ1 false 23 11 9, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x40c *)
Lemma RF_adler32_z_x40c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x40c)%Z)) : word) = Some 10865667. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x40c : is_ecall 10865667 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x40c : decode_any 10865667 = Some (Load SZ1 false 24 11 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x410 *)
Lemma RF_adler32_z_x410 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x410)%Z)) : word) = Some 11914371. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x410 : is_ecall 11914371 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x410 : decode_any 11914371 = Some (Load SZ1 false 25 11 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x414 *)
Lemma RF_adler32_z_x414 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x414)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x414 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x414 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x418 *)
Lemma RF_adler32_z_x418 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x418)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x418 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x418 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x41c *)
Lemma RF_adler32_z_x41c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x41c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x41c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x41c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x420 *)
Lemma RF_adler32_z_x420 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x420)%Z)) : word) = Some 24577843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x420 : is_ecall 24577843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x420 : decode_any 24577843 = Some (Op ALU_ADD 14 14 23, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x424 *)
Lemma RF_adler32_z_x424 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x424)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x424 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x424 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x428 *)
Lemma RF_adler32_z_x428 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x428)%Z)) : word) = Some 25626419. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x428 : is_ecall 25626419 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x428 : decode_any 25626419 = Some (Op ALU_ADD 14 14 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x42c *)
Lemma RF_adler32_z_x42c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x42c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x42c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x42c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x430 *)
Lemma RF_adler32_z_x430 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x430)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x430 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x430 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x434 *)
Lemma RF_adler32_z_x434 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x434)%Z)) : word) = Some 12962563. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x434 : is_ecall 12962563 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x434 : decode_any 12962563 = Some (Load SZ1 false 22 11 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x438 *)
Lemma RF_adler32_z_x438 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x438)%Z)) : word) = Some 14011267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x438 : is_ecall 14011267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x438 : decode_any 14011267 = Some (Load SZ1 false 23 11 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x43c *)
Lemma RF_adler32_z_x43c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x43c)%Z)) : word) = Some 15059971. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x43c : is_ecall 15059971 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x43c : decode_any 15059971 = Some (Load SZ1 false 24 11 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x440 *)
Lemma RF_adler32_z_x440 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x440)%Z)) : word) = Some 16108675. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x440 : is_ecall 16108675 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x440 : decode_any 16108675 = Some (Load SZ1 false 25 11 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x444 *)
Lemma RF_adler32_z_x444 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x444)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x444 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x444 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x448 *)
Lemma RF_adler32_z_x448 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x448)%Z)) : word) = Some 23529267. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x448 : is_ecall 23529267 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x448 : decode_any 23529267 = Some (Op ALU_ADD 14 14 22, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x44c *)
Lemma RF_adler32_z_x44c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x44c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x44c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x44c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x450 *)
Lemma RF_adler32_z_x450 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x450)%Z)) : word) = Some 24577843. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x450 : is_ecall 24577843 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x450 : decode_any 24577843 = Some (Op ALU_ADD 14 14 23, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x454 *)
Lemma RF_adler32_z_x454 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x454)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x454 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x454 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x458 *)
Lemma RF_adler32_z_x458 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x458)%Z)) : word) = Some 25626419. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x458 : is_ecall 25626419 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x458 : decode_any 25626419 = Some (Op ALU_ADD 14 14 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x45c *)
Lemma RF_adler32_z_x45c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x45c)%Z)) : word) = Some 4278584851. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x45c : is_ecall 4278584851 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x45c : decode_any 4278584851 = Some (OpImm ALU_ADD 12 12 4080, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x460 *)
Lemma RF_adler32_z_x460 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x460)%Z)) : word) = Some 17140499. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x460 : is_ecall 17140499 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x460 : decode_any 17140499 = Some (OpImm ALU_ADD 22 11 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x464 *)
Lemma RF_adler32_z_x464 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x464)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x464 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x464 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x468 *)
Lemma RF_adler32_z_x468 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x468)%Z)) : word) = Some 26674995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x468 : is_ecall 26674995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x468 : decode_any 26674995 = Some (Op ALU_ADD 14 14 25, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x46c *)
Lemma RF_adler32_z_x46c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x46c)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x46c : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x46c : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x470 *)
Lemma RF_adler32_z_x470 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x470)%Z)) : word) = Some 722323. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x470 : is_ecall 722323 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x470 : decode_any 722323 = Some (OpImm ALU_ADD 11 22 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x474 *)
Lemma RF_adler32_z_x474 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x474)%Z)) : word) = Some 4006275811. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x474 : is_ecall 4006275811 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x474 : decode_any 4006275811 = Some (Branch BC_LTU 21 12 7924, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x478 *)
Lemma RF_adler32_z_x478 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x478)%Z)) : word) = Some 722323. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x478 : is_ecall 722323 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x478 : decode_any 722323 = Some (OpImm ALU_ADD 11 22 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x47c *)
Lemma RF_adler32_z_x47c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x47c)%Z)) : word) = Some 33948259. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x47c : is_ecall 33948259 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x47c : decode_any 33948259 = Some (Branch BC_EQ 12 0 36, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x480 *)
Lemma RF_adler32_z_x480 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x480)%Z)) : word) = Some 4293920019. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x480 : is_ecall 4293920019 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x480 : decode_any 4293920019 = Some (OpImm ALU_ADD 10 0 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x484 *)
Lemma RF_adler32_z_x484 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x484)%Z)) : word) = Some 178619491. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x484 : is_ecall 178619491 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x484 : decode_any 178619491 = Some (Branch BC_EQ 11 10 168, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x488 *)
Lemma RF_adler32_z_x488 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x488)%Z)) : word) = Some 378755. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x488 : is_ecall 378755 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x488 : decode_any 378755 = Some (Load SZ1 false 15 11 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x48c *)
Lemma RF_adler32_z_x48c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x48c)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x48c : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x48c : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x490 *)
Lemma RF_adler32_z_x490 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x490)%Z)) : word) = Some 4294313491. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x490 : is_ecall 4294313491 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x490 : decode_any 4294313491 = Some (OpImm ALU_ADD 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x494 *)
Lemma RF_adler32_z_x494 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x494)%Z)) : word) = Some 16189235. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x494 : is_ecall 16189235 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x494 : decode_any 16189235 = Some (Op ALU_ADD 14 14 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x498 *)
Lemma RF_adler32_z_x498 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x498)%Z)) : word) = Some 14091955. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x498 : is_ecall 14091955 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x498 : decode_any 14091955 = Some (Op ALU_ADD 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x49c *)
Lemma RF_adler32_z_x49c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x49c)%Z)) : word) = Some 4261811427. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x49c : is_ecall 4261811427 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x49c : decode_any 4261811427 = Some (Branch BC_NE 12 0 8168, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4a0 *)
Lemma RF_adler32_z_x4a0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4a0)%Z)) : word) = Some 4294923543. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4a0 : is_ecall 4294923543 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4a0 : decode_any 4294923543 = Some (Auipc 10 1048565, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4a4 *)
Lemma RF_adler32_z_x4a4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4a4)%Z)) : word) = Some 1350907139. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4a4 : is_ecall 1350907139 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4a4 : decode_any 1350907139 = Some (Load SZ8 true 10 10 1288, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4a8 *)
Lemma RF_adler32_z_x4a8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4a8)%Z)) : word) = Some 44512691. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4a8 : is_ecall 44512691 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4a8 : decode_any 44512691 = Some (Mul M_MULHU 11 14 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4ac *)
Lemma RF_adler32_z_x4ac : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4ac)%Z)) : word) = Some 44479795. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4ac : is_ecall 44479795 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4ac : decode_any 44479795 = Some (Mul M_MULHU 10 13 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4b0 *)
Lemma RF_adler32_z_x4b0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4b0)%Z)) : word) = Some 1085736499. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4b0 : is_ecall 1085736499 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4b0 : decode_any 1085736499 = Some (Op ALU_SUB 12 14 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4b4 *)
Lemma RF_adler32_z_x4b4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4b4)%Z)) : word) = Some 1463827. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4b4 : is_ecall 1463827 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4b4 : decode_any 1463827 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4b8 *)
Lemma RF_adler32_z_x4b8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4b8)%Z)) : word) = Some 11929011. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4b8 : is_ecall 11929011 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4b8 : decode_any 11929011 = Some (Op ALU_ADD 11 12 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4bc *)
Lemma RF_adler32_z_x4bc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4bc)%Z)) : word) = Some 1084655155. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4bc : is_ecall 1084655155 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4bc : decode_any 1084655155 = Some (Op ALU_SUB 12 13 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4c0 *)
Lemma RF_adler32_z_x4c0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4c0)%Z)) : word) = Some 1463827. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4c0 : is_ecall 1463827 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4c0 : decode_any 1463827 = Some (ShiftImm ALU_SRL 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4c4 *)
Lemma RF_adler32_z_x4c4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4c4)%Z)) : word) = Some 10880307. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4c4 : is_ecall 10880307 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4c4 : decode_any 10880307 = Some (Op ALU_ADD 10 12 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4c8 *)
Lemma RF_adler32_z_x4c8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4c8)%Z)) : word) = Some 67127. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4c8 : is_ecall 67127 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4c8 : decode_any 67127 = Some (Lui 12 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4cc *)
Lemma RF_adler32_z_x4cc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4cc)%Z)) : word) = Some 4279633435. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4cc : is_ecall 4279633435 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4cc : decode_any 4279633435 = Some (OpImm32 12 12 4081, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4d0 *)
Lemma RF_adler32_z_x4d0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4d0)%Z)) : word) = Some 16110995. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4d0 : is_ecall 16110995 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4d0 : decode_any 16110995 = Some (ShiftImm ALU_SRL 11 11 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4d4 *)
Lemma RF_adler32_z_x4d4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4d4)%Z)) : word) = Some 16078099. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4d4 : is_ecall 16078099 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4d4 : decode_any 16078099 = Some (ShiftImm ALU_SRL 10 10 15, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4d8 *)
Lemma RF_adler32_z_x4d8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4d8)%Z)) : word) = Some 46499251. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4d8 : is_ecall 46499251 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4d8 : decode_any 46499251 = Some (Mul M_MUL 11 11 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4dc *)
Lemma RF_adler32_z_x4dc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4dc)%Z)) : word) = Some 46466355. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4dc : is_ecall 46466355 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4dc : decode_any 46466355 = Some (Mul M_MUL 10 10 12, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4e0 *)
Lemma RF_adler32_z_x4e0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4e0)%Z)) : word) = Some 1085736755. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4e0 : is_ecall 1085736755 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4e0 : decode_any 1085736755 = Some (Op ALU_SUB 14 14 11, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4e4 *)
Lemma RF_adler32_z_x4e4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4e4)%Z)) : word) = Some 1084655283. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4e4 : is_ecall 1084655283 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4e4 : decode_any 1084655283 = Some (Op ALU_SUB 13 13 10, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4e8 *)
Lemma RF_adler32_z_x4e8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4e8)%Z)) : word) = Some 17208595. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4e8 : is_ecall 17208595 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4e8 : decode_any 17208595 = Some (ShiftImm ALU_SLL 10 13 16, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4ec *)
Lemma RF_adler32_z_x4ec : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4ec)%Z)) : word) = Some 15033651. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4ec : is_ecall 15033651 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4ec : decode_any 15033651 = Some (Op ALU_OR 10 10 14, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4f0 *)
Lemma RF_adler32_z_x4f0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4f0)%Z)) : word) = Some 125907075. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4f0 : is_ecall 125907075 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4f0 : decode_any 125907075 = Some (Load SZ8 true 1 2 120, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4f4 *)
Lemma RF_adler32_z_x4f4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4f4)%Z)) : word) = Some 117519363. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4f4 : is_ecall 117519363 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4f4 : decode_any 117519363 = Some (Load SZ8 true 8 2 112, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4f8 *)
Lemma RF_adler32_z_x4f8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4f8)%Z)) : word) = Some 109130883. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4f8 : is_ecall 109130883 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4f8 : decode_any 109130883 = Some (Load SZ8 true 9 2 104, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x4fc *)
Lemma RF_adler32_z_x4fc : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x4fc)%Z)) : word) = Some 100743427. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x4fc : is_ecall 100743427 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x4fc : decode_any 100743427 = Some (Load SZ8 true 18 2 96, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x500 *)
Lemma RF_adler32_z_x500 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x500)%Z)) : word) = Some 92354947. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x500 : is_ecall 92354947 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x500 : decode_any 92354947 = Some (Load SZ8 true 19 2 88, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x504 *)
Lemma RF_adler32_z_x504 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x504)%Z)) : word) = Some 83966467. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x504 : is_ecall 83966467 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x504 : decode_any 83966467 = Some (Load SZ8 true 20 2 80, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x508 *)
Lemma RF_adler32_z_x508 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x508)%Z)) : word) = Some 75577987. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x508 : is_ecall 75577987 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x508 : decode_any 75577987 = Some (Load SZ8 true 21 2 72, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x50c *)
Lemma RF_adler32_z_x50c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x50c)%Z)) : word) = Some 67189507. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x50c : is_ecall 67189507 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x50c : decode_any 67189507 = Some (Load SZ8 true 22 2 64, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x510 *)
Lemma RF_adler32_z_x510 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x510)%Z)) : word) = Some 58801027. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x510 : is_ecall 58801027 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x510 : decode_any 58801027 = Some (Load SZ8 true 23 2 56, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x514 *)
Lemma RF_adler32_z_x514 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x514)%Z)) : word) = Some 50412547. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x514 : is_ecall 50412547 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x514 : decode_any 50412547 = Some (Load SZ8 true 24 2 48, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x518 *)
Lemma RF_adler32_z_x518 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x518)%Z)) : word) = Some 42024067. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x518 : is_ecall 42024067 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x518 : decode_any 42024067 = Some (Load SZ8 true 25 2 40, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x51c *)
Lemma RF_adler32_z_x51c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x51c)%Z)) : word) = Some 33635587. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x51c : is_ecall 33635587 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x51c : decode_any 33635587 = Some (Load SZ8 true 26 2 32, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x520 *)
Lemma RF_adler32_z_x520 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x520)%Z)) : word) = Some 25247107. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x520 : is_ecall 25247107 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x520 : decode_any 25247107 = Some (Load SZ8 true 27 2 24, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x524 *)
Lemma RF_adler32_z_x524 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x524)%Z)) : word) = Some 134283539. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x524 : is_ecall 134283539 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x524 : decode_any 134283539 = Some (OpImm ALU_ADD 2 2 128, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x528 *)
Lemma RF_adler32_z_x528 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x528)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x528 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x528 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* adler32_z+0x52c *)
Lemma RF_adler32_z_x52c : fetch_word R_segs ((symaddr ((SymR2U.s_adler32_z + 0x52c)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_adler32_z_x52c : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_z_x52c : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* adler32+0x0 *)
Lemma RF_adler32_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32 + 0x0)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_adler32_x0 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_x0 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* adler32+0x4 *)
Lemma RF_adler32_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32 + 0x4)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_adler32_x4 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_x4 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* adler32+0x8 *)
Lemma RF_adler32_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_adler32 + 0x8)%Z)) : word) = Some 2896162927. Proof. vm_refl. Qed.
Lemma RE_adler32_x8 : is_ecall 2896162927 = false. Proof. reflexivity. Qed.
Lemma RD_adler32_x8 : decode_any 2896162927 = Some (Jal 0 2095816, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x0 *)
Lemma RF_inflateReset2_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x0)%Z)) : word) = Some 4244701459. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x0 : is_ecall 4244701459 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x0 : decode_any 4244701459 = Some (OpImm ALU_ADD 2 2 4048, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x4 *)
Lemma RF_inflateReset2_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x4)%Z)) : word) = Some 34681891. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x4 : is_ecall 34681891 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x4 : decode_any 34681891 = Some (Store SZ8 2 1 40, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x8 *)
Lemma RF_inflateReset2_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x8)%Z)) : word) = Some 42020899. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x8 : is_ecall 42020899 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x8 : decode_any 42020899 = Some (Store SZ8 2 8 32, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xc *)
Lemma RF_inflateReset2_xc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xc)%Z)) : word) = Some 9518115. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xc : is_ecall 9518115 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xc : decode_any 9518115 = Some (Store SZ8 2 9 24, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x10 *)
Lemma RF_inflateReset2_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x10)%Z)) : word) = Some 18954275. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x10 : is_ecall 18954275 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x10 : decode_any 18954275 = Some (Store SZ8 2 18 16, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x14 *)
Lemma RF_inflateReset2_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x14)%Z)) : word) = Some 20001827. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x14 : is_ecall 20001827 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x14 : decode_any 20001827 = Some (Store SZ8 2 19 8, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x18 *)
Lemma RF_inflateReset2_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x18)%Z)) : word) = Some 235209827. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x18 : is_ecall 235209827 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x18 : decode_any 235209827 = Some (Branch BC_EQ 10 0 232, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x1c *)
Lemma RF_inflateReset2_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x1c)%Z)) : word) = Some 7697939. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x1c : is_ecall 7697939 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x1c : decode_any 7697939 = Some (OpImm ALU_AND 12 10 7, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x20 *)
Lemma RF_inflateReset2_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x20)%Z)) : word) = Some 268832867. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x20 : is_ecall 268832867 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x20 : decode_any 268832867 = Some (Branch BC_NE 12 0 256, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x24 *)
Lemma RF_inflateReset2_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x24)%Z)) : word) = Some 67450371. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x24 : is_ecall 67450371 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x24 : decode_any 67450371 = Some (Load SZ8 true 12 10 64, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x28 *)
Lemma RF_inflateReset2_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x28)%Z)) : word) = Some 201722979. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x28 : is_ecall 201722979 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x28 : decode_any 201722979 = Some (Branch BC_EQ 12 0 216, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x2c *)
Lemma RF_inflateReset2_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x2c)%Z)) : word) = Some 75839235. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x2c : is_ecall 75839235 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x2c : decode_any 75839235 = Some (Load SZ8 true 14 10 72, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x30 *)
Lemma RF_inflateReset2_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x30)%Z)) : word) = Some 201787491. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x30 : is_ecall 201787491 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x30 : decode_any 201787491 = Some (Branch BC_EQ 14 0 208, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x34 *)
Lemma RF_inflateReset2_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x34)%Z)) : word) = Some 59061251. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x34 : is_ecall 59061251 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x34 : decode_any 59061251 = Some (Load SZ8 true 8 10 56, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x38 *)
Lemma RF_inflateReset2_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x38)%Z)) : word) = Some 201589859. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x38 : is_ecall 201589859 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x38 : decode_any 201589859 = Some (Branch BC_EQ 8 0 200, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x3c *)
Lemma RF_inflateReset2_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x3c)%Z)) : word) = Some 7632403. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x3c : is_ecall 7632403 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x3c : decode_any 7632403 = Some (OpImm ALU_AND 12 8 7, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x40 *)
Lemma RF_inflateReset2_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x40)%Z)) : word) = Some 235278435. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x40 : is_ecall 235278435 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x40 : decode_any 235278435 = Some (Branch BC_NE 12 0 224, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x44 *)
Lemma RF_inflateReset2_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x44)%Z)) : word) = Some 275971. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x44 : is_ecall 275971 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x44 : decode_any 275971 = Some (Load SZ8 true 12 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x48 *)
Lemma RF_inflateReset2_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x48)%Z)) : word) = Some 178658403. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x48 : is_ecall 178658403 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x48 : decode_any 178658403 = Some (Branch BC_NE 12 10 184, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x4c *)
Lemma RF_inflateReset2_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x4c)%Z)) : word) = Some 8660483. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x4c : is_ecall 8660483 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x4c : decode_any 8660483 = Some (Load SZ4 true 12 8 8, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x50 *)
Lemma RF_inflateReset2_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x50)%Z)) : word) = Some 4294952631. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x50 : is_ecall 4294952631 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x50 : decode_any 4294952631 = Some (Lui 13 1048572, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x54 *)
Lemma RF_inflateReset2_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x54)%Z)) : word) = Some 214337171. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x54 : is_ecall 214337171 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x54 : decode_any 214337171 = Some (OpImm ALU_ADD 13 13 204, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x58 *)
Lemma RF_inflateReset2_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x58)%Z)) : word) = Some 14026299. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x58 : is_ecall 14026299 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x58 : decode_any 14026299 = Some (Op32 ALU_ADD 12 12 13, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x5c *)
Lemma RF_inflateReset2_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x5c)%Z)) : word) = Some 32507539. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x5c : is_ecall 32507539 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x5c : decode_any 32507539 = Some (OpImm ALU_ADD 13 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x60 *)
Lemma RF_inflateReset2_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x60)%Z)) : word) = Some 180805731. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x60 : is_ecall 180805731 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x60 : decode_any 180805731 = Some (Branch BC_LTU 13 12 160, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x64 *)
Lemma RF_inflateReset2_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x64)%Z)) : word) = Some 380515. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x64 : is_ecall 380515 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x64 : decode_any 380515 = Some (Branch BC_LT 11 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x68 *)
Lemma RF_inflateReset2_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x68)%Z)) : word) = Some 50333203. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x68 : is_ecall 50333203 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x68 : decode_any 50333203 = Some (OpImm ALU_ADD 12 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x6c *)
Lemma RF_inflateReset2_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x6c)%Z)) : word) = Some 4576411. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x6c : is_ecall 4576411 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x6c : decode_any 4576411 = Some (ShiftImm32 ALU_SRL 9 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x70 *)
Lemma RF_inflateReset2_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x70)%Z)) : word) = Some 12973155. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x70 : is_ecall 12973155 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x70 : decode_any 12973155 = Some (Branch BC_GEU 11 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x74 *)
Lemma RF_inflateReset2_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x74)%Z)) : word) = Some 16119187. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x74 : is_ecall 16119187 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x74 : decode_any 16119187 = Some (OpImm ALU_AND 11 11 15, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x78 *)
Lemma RF_inflateReset2_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x78)%Z)) : word) = Some 5538963. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x78 : is_ecall 5538963 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x78 : decode_any 5538963 = Some (OpImm ALU_ADD 9 9 5, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x7c *)
Lemma RF_inflateReset2_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x7c)%Z)) : word) = Some 20971631. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x7c : is_ecall 20971631 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x7c : decode_any 20971631 = Some (Jal 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x80 *)
Lemma RF_inflateReset2_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x80)%Z)) : word) = Some 4279240211. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x80 : is_ecall 4279240211 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x80 : decode_any 4279240211 = Some (OpImm ALU_ADD 12 0 4081, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x84 *)
Lemma RF_inflateReset2_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x84)%Z)) : word) = Some 113634915. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x84 : is_ecall 113634915 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x84 : decode_any 113634915 = Some (Branch BC_LTU 11 12 124, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x88 *)
Lemma RF_inflateReset2_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x88)%Z)) : word) = Some 1171. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x88 : is_ecall 1171 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x88 : decode_any 1171 = Some (OpImm ALU_ADD 9 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x8c *)
Lemma RF_inflateReset2_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x8c)%Z)) : word) = Some 1085277627. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x8c : is_ecall 1085277627 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x8c : decode_any 1085277627 = Some (Op32 ALU_SUB 11 0 11, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x90 *)
Lemma RF_inflateReset2_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x90)%Z)) : word) = Some 4286940691. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x90 : is_ecall 4286940691 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x90 : decode_any 4286940691 = Some (OpImm ALU_ADD 12 11 4088, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x94 *)
Lemma RF_inflateReset2_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x94)%Z)) : word) = Some 8390291. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x94 : is_ecall 8390291 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x94 : decode_any 8390291 = Some (OpImm ALU_ADD 13 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x98 *)
Lemma RF_inflateReset2_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x98)%Z)) : word) = Some 114717283. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x98 : is_ecall 114717283 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x98 : decode_any 114717283 = Some (Branch BC_GEU 12 13 100, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x9c *)
Lemma RF_inflateReset2_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x9c)%Z)) : word) = Some 92550659. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x9c : is_ecall 92550659 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x9c : decode_any 92550659 = Some (Load SZ8 true 12 8 88, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xa0 *)
Lemma RF_inflateReset2_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xa0)%Z)) : word) = Some 33949795. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xa0 : is_ecall 33949795 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xa0 : decode_any 33949795 = Some (Branch BC_EQ 12 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xa4 *)
Lemma RF_inflateReset2_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xa4)%Z)) : word) = Some 71575171. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xa4 : is_ecall 71575171 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xa4 : decode_any 71575171 = Some (Load SZ4 true 13 8 68, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xa8 *)
Lemma RF_inflateReset2_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xa8)%Z)) : word) = Some 45515875. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xa8 : is_ecall 45515875 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xa8 : decode_any 45515875 = Some (Branch BC_EQ 13 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xac *)
Lemma RF_inflateReset2_xac : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xac)%Z)) : word) = Some 84227715. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xac : is_ecall 84227715 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xac : decode_any 84227715 = Some (Load SZ8 true 13 10 80, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xb0 *)
Lemma RF_inflateReset2_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xb0)%Z)) : word) = Some 330003. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xb0 : is_ecall 330003 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xb0 : decode_any 330003 = Some (OpImm ALU_ADD 18 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xb4 *)
Lemma RF_inflateReset2_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xb4)%Z)) : word) = Some 427283. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xb4 : is_ecall 427283 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xb4 : decode_any 427283 = Some (OpImm ALU_ADD 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xb8 *)
Lemma RF_inflateReset2_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xb8)%Z)) : word) = Some 362899. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xb8 : is_ecall 362899 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xb8 : decode_any 362899 = Some (OpImm ALU_ADD 19 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xbc *)
Lemma RF_inflateReset2_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xbc)%Z)) : word) = Some 394643. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xbc : is_ecall 394643 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xbc : decode_any 394643 = Some (OpImm ALU_ADD 11 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xc0 *)
Lemma RF_inflateReset2_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xc0)%Z)) : word) = Some 458983. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xc0 : is_ecall 458983 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xc0 : decode_any 458983 = Some (Jalr 1 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xc4 *)
Lemma RF_inflateReset2_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xc4)%Z)) : word) = Some 624019. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xc4 : is_ecall 624019 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xc4 : decode_any 624019 = Some (OpImm ALU_ADD 11 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xc8 *)
Lemma RF_inflateReset2_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xc8)%Z)) : word) = Some 591123. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xc8 : is_ecall 591123 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xc8 : decode_any 591123 = Some (OpImm ALU_ADD 10 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xcc *)
Lemma RF_inflateReset2_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xcc)%Z)) : word) = Some 67386403. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xcc : is_ecall 67386403 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xcc : decode_any 67386403 = Some (Store SZ8 8 0 88, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xd0 *)
Lemma RF_inflateReset2_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xd0)%Z)) : word) = Some 9709603. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xd0 : is_ecall 9709603 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xd0 : decode_any 9709603 = Some (Store SZ4 8 9 16, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xd4 *)
Lemma RF_inflateReset2_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xd4)%Z)) : word) = Some 9710115. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xd4 : is_ecall 9710115 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xd4 : decode_any 9710115 = Some (Store SZ4 8 9 20, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xd8 *)
Lemma RF_inflateReset2_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xd8)%Z)) : word) = Some 78913571. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xd8 : is_ecall 78913571 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xd8 : decode_any 78913571 = Some (Store SZ4 8 11 64, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xdc *)
Lemma RF_inflateReset2_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xdc)%Z)) : word) = Some 78914083. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xdc : is_ecall 78914083 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xdc : decode_any 78914083 = Some (Store SZ4 8 11 68, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xe0 *)
Lemma RF_inflateReset2_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xe0)%Z)) : word) = Some 42020995. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xe0 : is_ecall 42020995 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xe0 : decode_any 42020995 = Some (Load SZ8 true 1 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xe4 *)
Lemma RF_inflateReset2_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xe4)%Z)) : word) = Some 33633283. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xe4 : is_ecall 33633283 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xe4 : decode_any 33633283 = Some (Load SZ8 true 8 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xe8 *)
Lemma RF_inflateReset2_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xe8)%Z)) : word) = Some 25244803. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xe8 : is_ecall 25244803 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xe8 : decode_any 25244803 = Some (Load SZ8 true 9 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xec *)
Lemma RF_inflateReset2_xec : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xec)%Z)) : word) = Some 16857347. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xec : is_ecall 16857347 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xec : decode_any 16857347 = Some (Load SZ8 true 18 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xf0 *)
Lemma RF_inflateReset2_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xf0)%Z)) : word) = Some 8468867. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xf0 : is_ecall 8468867 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xf0 : decode_any 8468867 = Some (Load SZ8 true 19 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xf4 *)
Lemma RF_inflateReset2_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xf4)%Z)) : word) = Some 50397459. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xf4 : is_ecall 50397459 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xf4 : decode_any 50397459 = Some (OpImm ALU_ADD 2 2 48, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xf8 *)
Lemma RF_inflateReset2_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xf8)%Z)) : word) = Some 3625971823. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xf8 : is_ecall 3625971823 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xf8 : decode_any 3625971823 = Some (Jal 0 2096512, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0xfc *)
Lemma RF_inflateReset2_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0xfc)%Z)) : word) = Some 4194664675. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_xfc : is_ecall 4194664675 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_xfc : decode_any 4194664675 = Some (Branch BC_EQ 11 0 8096, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x100 *)
Lemma RF_inflateReset2_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x100)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x100 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x100 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x104 *)
Lemma RF_inflateReset2_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x104)%Z)) : word) = Some 42020995. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x104 : is_ecall 42020995 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x104 : decode_any 42020995 = Some (Load SZ8 true 1 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x108 *)
Lemma RF_inflateReset2_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x108)%Z)) : word) = Some 33633283. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x108 : is_ecall 33633283 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x108 : decode_any 33633283 = Some (Load SZ8 true 8 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x10c *)
Lemma RF_inflateReset2_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x10c)%Z)) : word) = Some 25244803. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x10c : is_ecall 25244803 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x10c : decode_any 25244803 = Some (Load SZ8 true 9 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x110 *)
Lemma RF_inflateReset2_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x110)%Z)) : word) = Some 16857347. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x110 : is_ecall 16857347 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x110 : decode_any 16857347 = Some (Load SZ8 true 18 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x114 *)
Lemma RF_inflateReset2_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x114)%Z)) : word) = Some 8468867. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x114 : is_ecall 8468867 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x114 : decode_any 8468867 = Some (Load SZ8 true 19 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x118 *)
Lemma RF_inflateReset2_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x118)%Z)) : word) = Some 50397459. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x118 : is_ecall 50397459 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x118 : decode_any 50397459 = Some (OpImm ALU_ADD 2 2 48, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x11c *)
Lemma RF_inflateReset2_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x11c)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x11c : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x11c : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflateReset2+0x120 *)
Lemma RF_inflateReset2_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateReset2 + 0x120)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_inflateReset2_x120 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_inflateReset2_x120 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x0 *)
Lemma RF_inflateInit__x0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x0)%Z)) : word) = Some 4261478675. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x0 : is_ecall 4261478675 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x0 : decode_any 4261478675 = Some (OpImm ALU_ADD 2 2 4064, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x4 *)
Lemma RF_inflateInit__x4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x4)%Z)) : word) = Some 1129507. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x4 : is_ecall 1129507 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x4 : decode_any 1129507 = Some (Store SZ8 2 1 24, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x8 *)
Lemma RF_inflateInit__x8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x8)%Z)) : word) = Some 8468515. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x8 : is_ecall 8468515 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x8 : decode_any 8468515 = Some (Store SZ8 2 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xc *)
Lemma RF_inflateInit__xc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xc)%Z)) : word) = Some 9516067. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xc : is_ecall 9516067 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xc : decode_any 9516067 = Some (Store SZ8 2 9 8, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x10 *)
Lemma RF_inflateInit__x10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x10)%Z)) : word) = Some 18952227. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x10 : is_ecall 18952227 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x10 : decode_any 18952227 = Some (Store SZ8 2 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x14 *)
Lemma RF_inflateInit__x14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x14)%Z)) : word) = Some 4288677523. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x14 : is_ecall 4288677523 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x14 : decode_any 4288677523 = Some (OpImm ALU_ADD 13 0 4090, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x18 *)
Lemma RF_inflateInit__x18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x18)%Z)) : word) = Some 302351971. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x18 : is_ecall 302351971 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x18 : decode_any 302351971 = Some (Branch BC_EQ 11 0 300, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x1c *)
Lemma RF_inflateInit__x1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x1c)%Z)) : word) = Some 117442323. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x1c : is_ecall 117442323 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x1c : decode_any 117442323 = Some (OpImm ALU_ADD 14 0 112, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x20 *)
Lemma RF_inflateInit__x20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x20)%Z)) : word) = Some 317067875. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x20 : is_ecall 317067875 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x20 : decode_any 317067875 = Some (Branch BC_NE 12 14 292, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x24 *)
Lemma RF_inflateInit__x24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x24)%Z)) : word) = Some 378243. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x24 : is_ecall 378243 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x24 : decode_any 378243 = Some (Load SZ1 false 11 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x28 *)
Lemma RF_inflateInit__x28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x28)%Z)) : word) = Some 51381779. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x28 : is_ecall 51381779 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x28 : decode_any 51381779 = Some (OpImm ALU_ADD 12 0 49, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x2c *)
Lemma RF_inflateInit__x2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x2c)%Z)) : word) = Some 281386083. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x2c : is_ecall 281386083 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x2c : decode_any 281386083 = Some (Branch BC_NE 11 12 280, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x30 *)
Lemma RF_inflateInit__x30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x30)%Z)) : word) = Some 168102499. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x30 : is_ecall 168102499 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x30 : decode_any 168102499 = Some (Branch BC_EQ 10 0 180, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x34 *)
Lemma RF_inflateInit__x34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x34)%Z)) : word) = Some 7697811. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x34 : is_ecall 7697811 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x34 : decode_any 7697811 = Some (OpImm ALU_AND 11 10 7, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x38 *)
Lemma RF_inflateInit__x38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x38)%Z)) : word) = Some 302355555. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x38 : is_ecall 302355555 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x38 : decode_any 302355555 = Some (Branch BC_NE 11 0 296, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x3c *)
Lemma RF_inflateInit__x3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x3c)%Z)) : word) = Some 67450499. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x3c : is_ecall 67450499 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x3c : decode_any 67450499 = Some (Load SZ8 true 13 10 64, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x40 *)
Lemma RF_inflateInit__x40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x40)%Z)) : word) = Some 33896483. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x40 : is_ecall 33896483 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x40 : decode_any 33896483 = Some (Store SZ8 10 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x44 *)
Lemma RF_inflateInit__x44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x44)%Z)) : word) = Some 168199267. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x44 : is_ecall 168199267 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x44 : decode_any 168199267 = Some (Branch BC_EQ 13 0 168, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x48 *)
Lemma RF_inflateInit__x48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x48)%Z)) : word) = Some 75838851. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x48 : is_ecall 75838851 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x48 : decode_any 75838851 = Some (Load SZ8 true 11 10 72, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x4c *)
Lemma RF_inflateInit__x4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x4c)%Z)) : word) = Some 168135779. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x4c : is_ecall 168135779 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x4c : decode_any 168135779 = Some (Branch BC_EQ 11 0 184, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x50 *)
Lemma RF_inflateInit__x50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x50)%Z)) : word) = Some 330003. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x50 : is_ecall 330003 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x50 : decode_any 330003 = Some (OpImm ALU_ADD 18 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x54 *)
Lemma RF_inflateInit__x54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x54)%Z)) : word) = Some 84227331. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x54 : is_ecall 84227331 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x54 : decode_any 84227331 = Some (Load SZ8 true 10 10 80, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x58 *)
Lemma RF_inflateInit__x58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x58)%Z)) : word) = Some 9655. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x58 : is_ecall 9655 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x58 : decode_any 9655 = Some (Lui 11 2, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x5c *)
Lemma RF_inflateInit__x5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x5c)%Z)) : word) = Some 3229975707. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x5c : is_ecall 3229975707 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x5c : decode_any 3229975707 = Some (OpImm32 9 11 3080, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x60 *)
Lemma RF_inflateInit__x60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x60)%Z)) : word) = Some 1050003. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x60 : is_ecall 1050003 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x60 : decode_any 1050003 = Some (OpImm ALU_ADD 11 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x64 *)
Lemma RF_inflateInit__x64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x64)%Z)) : word) = Some 296467. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x64 : is_ecall 296467 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x64 : decode_any 296467 = Some (OpImm ALU_ADD 12 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x68 *)
Lemma RF_inflateInit__x68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x68)%Z)) : word) = Some 426215. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x68 : is_ecall 426215 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x68 : decode_any 426215 = Some (Jalr 1 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x6c *)
Lemma RF_inflateInit__x6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x6c)%Z)) : word) = Some 168100963. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x6c : is_ecall 168100963 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x6c : decode_any 168100963 = Some (Branch BC_EQ 10 0 168, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x70 *)
Lemma RF_inflateInit__x70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x70)%Z)) : word) = Some 328723. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x70 : is_ecall 328723 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x70 : decode_any 328723 = Some (OpImm ALU_ADD 8 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x74 *)
Lemma RF_inflateInit__x74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x74)%Z)) : word) = Some 1427. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x74 : is_ecall 1427 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x74 : decode_any 1427 = Some (OpImm ALU_ADD 11 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x78 *)
Lemma RF_inflateInit__x78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x78)%Z)) : word) = Some 296467. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x78 : is_ecall 296467 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x78 : decode_any 296467 = Some (OpImm ALU_ADD 12 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x7c *)
Lemma RF_inflateInit__x7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x7c)%Z)) : word) = Some 1175519471. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x7c : is_ecall 1175519471 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x7c : decode_any 1175519471 = Some (Jal 1 68704, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x80 *)
Lemma RF_inflateInit__x80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x80)%Z)) : word) = Some 7632147. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x80 : is_ecall 7632147 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x80 : decode_any 7632147 = Some (OpImm ALU_AND 10 8 7, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x84 *)
Lemma RF_inflateInit__x84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x84)%Z)) : word) = Some 42548259. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x84 : is_ecall 42548259 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x84 : decode_any 42548259 = Some (Store SZ8 18 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x88 *)
Lemma RF_inflateInit__x88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x88)%Z)) : word) = Some 201661539. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x88 : is_ecall 201661539 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x88 : decode_any 201661539 = Some (Branch BC_NE 10 0 216, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x8c *)
Lemma RF_inflateInit__x8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x8c)%Z)) : word) = Some 591251. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x8c : is_ecall 591251 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x8c : decode_any 591251 = Some (OpImm ALU_ADD 11 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x90 *)
Lemma RF_inflateInit__x90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x90)%Z)) : word) = Some 67712259. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x90 : is_ecall 67712259 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x90 : decode_any 67712259 = Some (Load SZ8 true 10 18 64, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x94 *)
Lemma RF_inflateInit__x94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x94)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x94 : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x94 : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x98 *)
Lemma RF_inflateInit__x98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x98)%Z)) : word) = Some 4081452563. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x98 : is_ecall 4081452563 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x98 : decode_any 4081452563 = Some (OpImm ALU_ADD 12 12 3892, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x9c *)
Lemma RF_inflateInit__x9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x9c)%Z)) : word) = Some 19148835. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x9c : is_ecall 19148835 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x9c : decode_any 19148835 = Some (Store SZ8 8 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xa0 *)
Lemma RF_inflateInit__xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xa0)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xa0 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xa0 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xa4 *)
Lemma RF_inflateInit__xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xa4)%Z)) : word) = Some 100994147. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xa4 : is_ecall 100994147 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xa4 : decode_any 100994147 = Some (Branch BC_EQ 10 0 120, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xa8 *)
Lemma RF_inflateInit__xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xa8)%Z)) : word) = Some 5244179. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xa8 : is_ecall 5244179 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xa8 : decode_any 5244179 = Some (OpImm ALU_ADD 10 0 5, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xac *)
Lemma RF_inflateInit__xac : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xac)%Z)) : word) = Some 15730195. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xac : is_ecall 15730195 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xac : decode_any 15730195 = Some (OpImm ALU_ADD 12 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xb0 *)
Lemma RF_inflateInit__xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xb0)%Z)) : word) = Some 33887507. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xb0 : is_ecall 33887507 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xb0 : decode_any 33887507 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xb4 *)
Lemma RF_inflateInit__xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xb4)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xb4 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xb4 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xb8 *)
Lemma RF_inflateInit__xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xb8)%Z)) : word) = Some 5571859. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xb8 : is_ecall 5571859 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xb8 : decode_any 5571859 = Some (OpImm ALU_ADD 10 10 5, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xbc *)
Lemma RF_inflateInit__xbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xbc)%Z)) : word) = Some 16123411. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xbc : is_ecall 16123411 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xbc : decode_any 16123411 = Some (OpImm ALU_ADD 12 12 15, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xc0 *)
Lemma RF_inflateInit__xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xc0)%Z)) : word) = Some 10762275. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xc0 : is_ecall 10762275 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xc0 : decode_any 10762275 = Some (Store SZ8 8 10 16, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xc4 *)
Lemma RF_inflateInit__xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xc4)%Z)) : word) = Some 79966243. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xc4 : is_ecall 79966243 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xc4 : decode_any 79966243 = Some (Store SZ8 8 12 64, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xc8 *)
Lemma RF_inflateInit__xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xc8)%Z)) : word) = Some 361747. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xc8 : is_ecall 361747 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xc8 : decode_any 361747 = Some (OpImm ALU_ADD 10 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xcc *)
Lemma RF_inflateInit__xcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xcc)%Z)) : word) = Some 3042963695. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xcc : is_ecall 3042963695 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xcc : decode_any 3042963695 = Some (Jal 1 2095956, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xd0 *)
Lemma RF_inflateInit__xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xd0)%Z)) : word) = Some 100993123. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xd0 : is_ecall 100993123 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xd0 : decode_any 100993123 = Some (Branch BC_EQ 10 0 112, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xd4 *)
Lemma RF_inflateInit__xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xd4)%Z)) : word) = Some 328851. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xd4 : is_ecall 328851 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xd4 : decode_any 328851 = Some (OpImm ALU_ADD 9 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xd8 *)
Lemma RF_inflateInit__xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xd8)%Z)) : word) = Some 591251. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xd8 : is_ecall 591251 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xd8 : decode_any 591251 = Some (OpImm ALU_ADD 11 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xdc *)
Lemma RF_inflateInit__xdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xdc)%Z)) : word) = Some 76101123. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xdc : is_ecall 76101123 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xdc : decode_any 76101123 = Some (Load SZ8 true 12 18 72, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xe0 *)
Lemma RF_inflateInit__xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xe0)%Z)) : word) = Some 71303279. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xe0 : is_ecall 71303279 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xe0 : decode_any 71303279 = Some (Jal 0 68, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xe4 *)
Lemma RF_inflateInit__xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xe4)%Z)) : word) = Some 4292871827. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xe4 : is_ecall 4292871827 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xe4 : decode_any 4292871827 = Some (OpImm ALU_ADD 13 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xe8 *)
Lemma RF_inflateInit__xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xe8)%Z)) : word) = Some 96469103. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xe8 : is_ecall 96469103 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xe8 : decode_any 96469103 = Some (Jal 0 92, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xec *)
Lemma RF_inflateInit__xec : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xec)%Z)) : word) = Some 38295. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xec : is_ecall 38295 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xec : decode_any 38295 = Some (Auipc 11 9, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xf0 *)
Lemma RF_inflateInit__xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xf0)%Z)) : word) = Some 528844435. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xf0 : is_ecall 528844435 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xf0 : decode_any 528844435 = Some (OpImm ALU_ADD 13 11 504, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xf4 *)
Lemma RF_inflateInit__xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xf4)%Z)) : word) = Some 81080355. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xf4 : is_ecall 81080355 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xf4 : decode_any 81080355 = Some (Store SZ8 10 13 64, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xf8 *)
Lemma RF_inflateInit__xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xf8)%Z)) : word) = Some 67450915. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xf8 : is_ecall 67450915 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xf8 : decode_any 67450915 = Some (Store SZ8 10 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0xfc *)
Lemma RF_inflateInit__xfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0xfc)%Z)) : word) = Some 75838851. Proof. vm_refl. Qed.
Lemma RE_inflateInit__xfc : is_ecall 75838851 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__xfc : decode_any 75838851 = Some (Load SZ8 true 11 10 72, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x100 *)
Lemma RF_inflateInit__x100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x100)%Z)) : word) = Some 4094007523. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x100 : is_ecall 4094007523 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x100 : decode_any 4094007523 = Some (Branch BC_NE 11 0 8016, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x104 *)
Lemma RF_inflateInit__x104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x104)%Z)) : word) = Some 38295. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x104 : is_ecall 38295 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x104 : decode_any 38295 = Some (Auipc 11 9, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x108 *)
Lemma RF_inflateInit__x108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x108)%Z)) : word) = Some 520455571. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x108 : is_ecall 520455571 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x108 : decode_any 520455571 = Some (OpImm ALU_ADD 11 11 496, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x10c *)
Lemma RF_inflateInit__x10c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x10c)%Z)) : word) = Some 78984227. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x10c : is_ecall 78984227 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x10c : decode_any 78984227 = Some (Store SZ8 10 11 72, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x110 *)
Lemma RF_inflateInit__x110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x110)%Z)) : word) = Some 4095733871. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x110 : is_ecall 4095733871 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x110 : decode_any 4095733871 = Some (Jal 0 2096960, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x114 *)
Lemma RF_inflateInit__x114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x114)%Z)) : word) = Some 4290774675. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x114 : is_ecall 4290774675 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x114 : decode_any 4290774675 = Some (OpImm ALU_ADD 13 0 4092, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x118 *)
Lemma RF_inflateInit__x118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x118)%Z)) : word) = Some 46137455. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x118 : is_ecall 46137455 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x118 : decode_any 46137455 = Some (Jal 0 44, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x11c *)
Lemma RF_inflateInit__x11c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x11c)%Z)) : word) = Some 75871747. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x11c : is_ecall 75871747 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x11c : decode_any 75871747 = Some (Load SZ8 true 12 11 72, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x120 *)
Lemma RF_inflateInit__x120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x120)%Z)) : word) = Some 4292871315. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x120 : is_ecall 4292871315 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x120 : decode_any 4292871315 = Some (OpImm ALU_ADD 9 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x124 *)
Lemma RF_inflateInit__x124 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x124)%Z)) : word) = Some 84260099. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x124 : is_ecall 84260099 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x124 : decode_any 84260099 = Some (Load SZ8 true 10 11 80, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x128 *)
Lemma RF_inflateInit__x128 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x128)%Z)) : word) = Some 362771. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x128 : is_ecall 362771 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x128 : decode_any 362771 = Some (OpImm ALU_ADD 18 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x12c *)
Lemma RF_inflateInit__x12c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x12c)%Z)) : word) = Some 263571. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x12c : is_ecall 263571 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x12c : decode_any 263571 = Some (OpImm ALU_ADD 11 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x130 *)
Lemma RF_inflateInit__x130 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x130)%Z)) : word) = Some 393447. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x130 : is_ecall 393447 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x130 : decode_any 393447 = Some (Jalr 1 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x134 *)
Lemma RF_inflateInit__x134 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x134)%Z)) : word) = Some 34159651. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x134 : is_ecall 34159651 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x134 : decode_any 34159651 = Some (Store SZ8 18 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x138 *)
Lemma RF_inflateInit__x138 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x138)%Z)) : word) = Some 296595. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x138 : is_ecall 296595 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x138 : decode_any 296595 = Some (OpImm ALU_ADD 13 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x13c *)
Lemma RF_inflateInit__x13c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x13c)%Z)) : word) = Some 8388719. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x13c : is_ecall 8388719 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x13c : decode_any 8388719 = Some (Jal 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x140 *)
Lemma RF_inflateInit__x140 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x140)%Z)) : word) = Some 1683. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x140 : is_ecall 1683 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x140 : decode_any 1683 = Some (OpImm ALU_ADD 13 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x144 *)
Lemma RF_inflateInit__x144 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x144)%Z)) : word) = Some 427283. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x144 : is_ecall 427283 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x144 : decode_any 427283 = Some (OpImm ALU_ADD 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x148 *)
Lemma RF_inflateInit__x148 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x148)%Z)) : word) = Some 25243779. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x148 : is_ecall 25243779 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x148 : decode_any 25243779 = Some (Load SZ8 true 1 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x14c *)
Lemma RF_inflateInit__x14c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x14c)%Z)) : word) = Some 16856067. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x14c : is_ecall 16856067 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x14c : decode_any 16856067 = Some (Load SZ8 true 8 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x150 *)
Lemma RF_inflateInit__x150 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x150)%Z)) : word) = Some 8467587. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x150 : is_ecall 8467587 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x150 : decode_any 8467587 = Some (Load SZ8 true 9 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x154 *)
Lemma RF_inflateInit__x154 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x154)%Z)) : word) = Some 80131. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x154 : is_ecall 80131 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x154 : decode_any 80131 = Some (Load SZ8 true 18 2 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x158 *)
Lemma RF_inflateInit__x158 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x158)%Z)) : word) = Some 33620243. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x158 : is_ecall 33620243 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x158 : decode_any 33620243 = Some (OpImm ALU_ADD 2 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x15c *)
Lemma RF_inflateInit__x15c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x15c)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x15c : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x15c : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflateInit_+0x160 *)
Lemma RF_inflateInit__x160 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateInit_ + 0x160)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_inflateInit__x160 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_inflateInit__x160 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x0 *)
Lemma RF_inflate_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x0)%Z)) : word) = Some 4026597651. Proof. vm_refl. Qed.
Lemma RE_inflate_x0 : is_ecall 4026597651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x0 : decode_any 4026597651 = Some (OpImm ALU_ADD 2 2 3840, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4 *)
Lemma RF_inflate_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4)%Z)) : word) = Some 236010531. Proof. vm_refl. Qed.
Lemma RE_inflate_x4 : is_ecall 236010531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4 : decode_any 236010531 = Some (Store SZ8 2 1 248, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8 *)
Lemma RF_inflate_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8)%Z)) : word) = Some 243349539. Proof. vm_refl. Qed.
Lemma RE_inflate_x8 : is_ecall 243349539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8 : decode_any 243349539 = Some (Store SZ8 2 8 240, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc *)
Lemma RF_inflate_xc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc)%Z)) : word) = Some 244397091. Proof. vm_refl. Qed.
Lemma RE_inflate_xc : is_ecall 244397091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc : decode_any 244397091 = Some (Store SZ8 2 9 232, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10 *)
Lemma RF_inflate_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10)%Z)) : word) = Some 253833251. Proof. vm_refl. Qed.
Lemma RE_inflate_x10 : is_ecall 253833251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10 : decode_any 253833251 = Some (Store SZ8 2 18 224, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14 *)
Lemma RF_inflate_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14)%Z)) : word) = Some 221330467. Proof. vm_refl. Qed.
Lemma RE_inflate_x14 : is_ecall 221330467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14 : decode_any 221330467 = Some (Store SZ8 2 19 216, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18 *)
Lemma RF_inflate_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18)%Z)) : word) = Some 222378019. Proof. vm_refl. Qed.
Lemma RE_inflate_x18 : is_ecall 222378019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18 : decode_any 222378019 = Some (Store SZ8 2 20 208, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c *)
Lemma RF_inflate_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c)%Z)) : word) = Some 223425571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c : is_ecall 223425571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c : decode_any 223425571 = Some (Store SZ8 2 21 200, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20 *)
Lemma RF_inflate_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20)%Z)) : word) = Some 224473123. Proof. vm_refl. Qed.
Lemma RE_inflate_x20 : is_ecall 224473123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20 : decode_any 224473123 = Some (Store SZ8 2 22 192, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24 *)
Lemma RF_inflate_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24)%Z)) : word) = Some 191970339. Proof. vm_refl. Qed.
Lemma RE_inflate_x24 : is_ecall 191970339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24 : decode_any 191970339 = Some (Store SZ8 2 23 184, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x28 *)
Lemma RF_inflate_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x28)%Z)) : word) = Some 193017891. Proof. vm_refl. Qed.
Lemma RE_inflate_x28 : is_ecall 193017891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x28 : decode_any 193017891 = Some (Store SZ8 2 24 176, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2c *)
Lemma RF_inflate_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2c)%Z)) : word) = Some 194065443. Proof. vm_refl. Qed.
Lemma RE_inflate_x2c : is_ecall 194065443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2c : decode_any 194065443 = Some (Store SZ8 2 25 168, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x30 *)
Lemma RF_inflate_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x30)%Z)) : word) = Some 195112995. Proof. vm_refl. Qed.
Lemma RE_inflate_x30 : is_ecall 195112995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x30 : decode_any 195112995 = Some (Store SZ8 2 26 160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x34 *)
Lemma RF_inflate_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x34)%Z)) : word) = Some 162610211. Proof. vm_refl. Qed.
Lemma RE_inflate_x34 : is_ecall 162610211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x34 : decode_any 162610211 = Some (Store SZ8 2 27 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x38 *)
Lemma RF_inflate_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x38)%Z)) : word) = Some 329363. Proof. vm_refl. Qed.
Lemma RE_inflate_x38 : is_ecall 329363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x38 : decode_any 329363 = Some (OpImm ALU_ADD 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3c *)
Lemma RF_inflate_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3c)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x3c : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3c : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x40 *)
Lemma RF_inflate_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x40)%Z)) : word) = Some 431203. Proof. vm_refl. Qed.
Lemma RE_inflate_x40 : is_ecall 431203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x40 : decode_any 431203 = Some (Branch BC_NE 13 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x44 *)
Lemma RF_inflate_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x44)%Z)) : word) = Some 2038440047. Proof. vm_refl. Qed.
Lemma RE_inflate_x44 : is_ecall 2038440047 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x44 : decode_any 2038440047 = Some (Jal 0 10136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x48 *)
Lemma RF_inflate_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x48)%Z)) : word) = Some 7796243. Proof. vm_refl. Qed.
Lemma RE_inflate_x48 : is_ecall 7796243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x48 : decode_any 7796243 = Some (OpImm ALU_AND 12 13 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4c *)
Lemma RF_inflate_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4c)%Z)) : word) = Some 394339. Proof. vm_refl. Qed.
Lemma RE_inflate_x4c : is_ecall 394339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4c : decode_any 394339 = Some (Branch BC_EQ 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x50 *)
Lemma RF_inflate_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x50)%Z)) : word) = Some 2130714735. Proof. vm_refl. Qed.
Lemma RE_inflate_x50 : is_ecall 2130714735 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x50 : decode_any 2130714735 = Some (Jal 0 10224, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x54 *)
Lemma RF_inflate_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x54)%Z)) : word) = Some 67548675. Proof. vm_refl. Qed.
Lemma RE_inflate_x54 : is_ecall 67548675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x54 : decode_any 67548675 = Some (Load SZ8 true 12 13 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x58 *)
Lemma RF_inflate_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x58)%Z)) : word) = Some 398435. Proof. vm_refl. Qed.
Lemma RE_inflate_x58 : is_ecall 398435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x58 : decode_any 398435 = Some (Branch BC_NE 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5c *)
Lemma RF_inflate_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5c)%Z)) : word) = Some 2013274223. Proof. vm_refl. Qed.
Lemma RE_inflate_x5c : is_ecall 2013274223 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5c : decode_any 2013274223 = Some (Jal 0 10112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x60 *)
Lemma RF_inflate_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x60)%Z)) : word) = Some 75937283. Proof. vm_refl. Qed.
Lemma RE_inflate_x60 : is_ecall 75937283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x60 : decode_any 75937283 = Some (Load SZ8 true 12 13 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x64 *)
Lemma RF_inflate_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x64)%Z)) : word) = Some 398435. Proof. vm_refl. Qed.
Lemma RE_inflate_x64 : is_ecall 398435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x64 : decode_any 398435 = Some (Branch BC_NE 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x68 *)
Lemma RF_inflate_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x68)%Z)) : word) = Some 2000691311. Proof. vm_refl. Qed.
Lemma RE_inflate_x68 : is_ecall 2000691311 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x68 : decode_any 2000691311 = Some (Jal 0 10100, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6c *)
Lemma RF_inflate_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6c)%Z)) : word) = Some 59159555. Proof. vm_refl. Qed.
Lemma RE_inflate_x6c : is_ecall 59159555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6c : decode_any 59159555 = Some (Load SZ8 true 8 13 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x70 *)
Lemma RF_inflate_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x70)%Z)) : word) = Some 267363. Proof. vm_refl. Qed.
Lemma RE_inflate_x70 : is_ecall 267363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x70 : decode_any 267363 = Some (Branch BC_NE 8 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x74 *)
Lemma RF_inflate_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x74)%Z)) : word) = Some 1988108399. Proof. vm_refl. Qed.
Lemma RE_inflate_x74 : is_ecall 1988108399 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x74 : decode_any 1988108399 = Some (Jal 0 10088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x78 *)
Lemma RF_inflate_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x78)%Z)) : word) = Some 7632403. Proof. vm_refl. Qed.
Lemma RE_inflate_x78 : is_ecall 7632403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x78 : decode_any 7632403 = Some (OpImm ALU_AND 12 8 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7c *)
Lemma RF_inflate_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7c)%Z)) : word) = Some 394339. Proof. vm_refl. Qed.
Lemma RE_inflate_x7c : is_ecall 394339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7c : decode_any 394339 = Some (Branch BC_EQ 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x80 *)
Lemma RF_inflate_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x80)%Z)) : word) = Some 2080383087. Proof. vm_refl. Qed.
Lemma RE_inflate_x80 : is_ecall 2080383087 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x80 : decode_any 2080383087 = Some (Jal 0 10176, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x84 *)
Lemma RF_inflate_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x84)%Z)) : word) = Some 275971. Proof. vm_refl. Qed.
Lemma RE_inflate_x84 : is_ecall 275971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x84 : decode_any 275971 = Some (Load SZ8 true 12 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x88 *)
Lemma RF_inflate_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x88)%Z)) : word) = Some 14025827. Proof. vm_refl. Qed.
Lemma RE_inflate_x88 : is_ecall 14025827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x88 : decode_any 14025827 = Some (Branch BC_EQ 12 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8c *)
Lemma RF_inflate_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8c)%Z)) : word) = Some 1962942575. Proof. vm_refl. Qed.
Lemma RE_inflate_x8c : is_ecall 1962942575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8c : decode_any 1962942575 = Some (Jal 0 10064, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x90 *)
Lemma RF_inflate_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x90)%Z)) : word) = Some 8660483. Proof. vm_refl. Qed.
Lemma RE_inflate_x90 : is_ecall 8660483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x90 : decode_any 8660483 = Some (Load SZ4 true 12 8 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x94 *)
Lemma RF_inflate_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x94)%Z)) : word) = Some 4294952759. Proof. vm_refl. Qed.
Lemma RE_inflate_x94 : is_ecall 4294952759 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x94 : decode_any 4294952759 = Some (Lui 14 1048572, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x98 *)
Lemma RF_inflate_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x98)%Z)) : word) = Some 214370067. Proof. vm_refl. Qed.
Lemma RE_inflate_x98 : is_ecall 214370067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x98 : decode_any 214370067 = Some (OpImm ALU_ADD 14 14 204, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9c *)
Lemma RF_inflate_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9c)%Z)) : word) = Some 15075131. Proof. vm_refl. Qed.
Lemma RE_inflate_x9c : is_ecall 15075131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9c : decode_any 15075131 = Some (Op32 ALU_ADD 14 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa0 *)
Lemma RF_inflate_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa0)%Z)) : word) = Some 33556371. Proof. vm_refl. Qed.
Lemma RE_inflate_xa0 : is_ecall 33556371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa0 : decode_any 33556371 = Some (OpImm ALU_ADD 15 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa4 *)
Lemma RF_inflate_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa4)%Z)) : word) = Some 16213091. Proof. vm_refl. Qed.
Lemma RE_inflate_xa4 : is_ecall 16213091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa4 : decode_any 16213091 = Some (Branch BC_LTU 14 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa8 *)
Lemma RF_inflate_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa8)%Z)) : word) = Some 1933582447. Proof. vm_refl. Qed.
Lemma RE_inflate_xa8 : is_ecall 1933582447 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa8 : decode_any 1933582447 = Some (Jal 0 10036, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xac *)
Lemma RF_inflate_xac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xac)%Z)) : word) = Some 25605251. Proof. vm_refl. Qed.
Lemma RE_inflate_xac : is_ecall 25605251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xac : decode_any 25605251 = Some (Load SZ8 true 9 13 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb0 *)
Lemma RF_inflate_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb0)%Z)) : word) = Some 300131. Proof. vm_refl. Qed.
Lemma RE_inflate_xb0 : is_ecall 300131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb0 : decode_any 300131 = Some (Branch BC_NE 9 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb4 *)
Lemma RF_inflate_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb4)%Z)) : word) = Some 1920999535. Proof. vm_refl. Qed.
Lemma RE_inflate_xb4 : is_ecall 1920999535 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb4 : decode_any 1920999535 = Some (Jal 0 10024, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb8 *)
Lemma RF_inflate_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb8)%Z)) : word) = Some 441603. Proof. vm_refl. Qed.
Lemma RE_inflate_xb8 : is_ecall 441603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb8 : decode_any 441603 = Some (Load SZ8 true 26 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbc *)
Lemma RF_inflate_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbc)%Z)) : word) = Some 857187. Proof. vm_refl. Qed.
Lemma RE_inflate_xbc : is_ecall 857187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbc : decode_any 857187 = Some (Branch BC_NE 26 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc0 *)
Lemma RF_inflate_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc0)%Z)) : word) = Some 855646319. Proof. vm_refl. Qed.
Lemma RE_inflate_xc0 : is_ecall 855646319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc0 : decode_any 855646319 = Some (Jal 0 9008, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc4 *)
Lemma RF_inflate_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc4)%Z)) : word) = Some 10039. Proof. vm_refl. Qed.
Lemma RE_inflate_xc4 : is_ecall 10039 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc4 : decode_any 10039 = Some (Lui 14 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc8 *)
Lemma RF_inflate_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc8)%Z)) : word) = Some 18359. Proof. vm_refl. Qed.
Lemma RE_inflate_xc8 : is_ecall 18359 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc8 : decode_any 18359 = Some (Lui 15 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcc *)
Lemma RF_inflate_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcc)%Z)) : word) = Some 3213297435. Proof. vm_refl. Qed.
Lemma RE_inflate_xcc : is_ecall 3213297435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcc : decode_any 3213297435 = Some (OpImm32 14 14 3064, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd0 *)
Lemma RF_inflate_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd0)%Z)) : word) = Some 4093085723. Proof. vm_refl. Qed.
Lemma RE_inflate_xd0 : is_ecall 4093085723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd0 : decode_any 4093085723 = Some (OpImm32 16 15 3903, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd4 *)
Lemma RF_inflate_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd4)%Z)) : word) = Some 4111958163. Proof. vm_refl. Qed.
Lemma RE_inflate_xd4 : is_ecall 4111958163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd4 : decode_any 4111958163 = Some (OpImm ALU_ADD 1 15 3921, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd8 *)
Lemma RF_inflate_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd8)%Z)) : word) = Some 17176163. Proof. vm_refl. Qed.
Lemma RE_inflate_xd8 : is_ecall 17176163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd8 : decode_any 17176163 = Some (Branch BC_NE 12 16 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdc *)
Lemma RF_inflate_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdc)%Z)) : word) = Some 4277175827. Proof. vm_refl. Qed.
Lemma RE_inflate_xdc : is_ecall 4277175827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdc : decode_any 4277175827 = Some (OpImm ALU_ADD 12 1 4079, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe0 *)
Lemma RF_inflate_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe0)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_xe0 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe0 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe4 *)
Lemma RF_inflate_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe4)%Z)) : word) = Some 67186723. Proof. vm_refl. Qed.
Lemma RE_inflate_xe4 : is_ecall 67186723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe4 : decode_any 67186723 = Some (Store SZ8 2 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe8 *)
Lemma RF_inflate_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe8)%Z)) : word) = Some 14944051. Proof. vm_refl. Qed.
Lemma RE_inflate_xe8 : is_ecall 14944051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe8 : decode_any 14944051 = Some (Op ALU_ADD 14 8 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xec *)
Lemma RF_inflate_xec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xec)%Z)) : word) = Some 48315427. Proof. vm_refl. Qed.
Lemma RE_inflate_xec : is_ecall 48315427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xec : decode_any 48315427 = Some (Store SZ8 2 14 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf0 *)
Lemma RF_inflate_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf0)%Z)) : word) = Some 8825731. Proof. vm_refl. Qed.
Lemma RE_inflate_xf0 : is_ecall 8825731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf0 : decode_any 8825731 = Some (Load SZ4 true 23 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf4 *)
Lemma RF_inflate_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf4)%Z)) : word) = Some 33990403. Proof. vm_refl. Qed.
Lemma RE_inflate_xf4 : is_ecall 33990403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf4 : decode_any 33990403 = Some (Load SZ4 true 14 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf8 *)
Lemma RF_inflate_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf8)%Z)) : word) = Some 100940931. Proof. vm_refl. Qed.
Lemma RE_inflate_xf8 : is_ecall 100940931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf8 : decode_any 100940931 = Some (Load SZ8 true 25 8 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfc *)
Lemma RF_inflate_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfc)%Z)) : word) = Some 109324675. Proof. vm_refl. Qed.
Lemma RE_inflate_xfc : is_ecall 109324675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfc : decode_any 109324675 = Some (Load SZ4 true 19 8 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x100 *)
Lemma RF_inflate_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x100)%Z)) : word) = Some 176424851. Proof. vm_refl. Qed.
Lemma RE_inflate_x100 : is_ecall 176424851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x100 : decode_any 176424851 = Some (OpImm ALU_ADD 15 8 168, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x104 *)
Lemma RF_inflate_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x104)%Z)) : word) = Some 1451492883. Proof. vm_refl. Qed.
Lemma RE_inflate_x104 : is_ecall 1451492883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x104 : decode_any 1451492883 = Some (OpImm ALU_ADD 12 8 1384, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x108 *)
Lemma RF_inflate_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x108)%Z)) : word) = Some 12663843. Proof. vm_refl. Qed.
Lemma RE_inflate_x108 : is_ecall 12663843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x108 : decode_any 12663843 = Some (Store SZ8 2 12 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10c *)
Lemma RF_inflate_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10c)%Z)) : word) = Some 168035859. Proof. vm_refl. Qed.
Lemma RE_inflate_x10c : is_ecall 168035859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10c : decode_any 168035859 = Some (OpImm ALU_ADD 12 8 160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x110 *)
Lemma RF_inflate_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x110)%Z)) : word) = Some 46216227. Proof. vm_refl. Qed.
Lemma RE_inflate_x110 : is_ecall 46216227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x110 : decode_any 46216227 = Some (Store SZ8 2 12 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x114 *)
Lemma RF_inflate_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x114)%Z)) : word) = Some 142870035. Proof. vm_refl. Qed.
Lemma RE_inflate_x114 : is_ecall 142870035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x114 : decode_any 142870035 = Some (OpImm ALU_ADD 12 8 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x118 *)
Lemma RF_inflate_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x118)%Z)) : word) = Some 12662819. Proof. vm_refl. Qed.
Lemma RE_inflate_x118 : is_ecall 12662819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x118 : decode_any 12662819 = Some (Store SZ8 2 12 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11c *)
Lemma RF_inflate_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11c)%Z)) : word) = Some 847513107. Proof. vm_refl. Qed.
Lemma RE_inflate_x11c : is_ecall 847513107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11c : decode_any 847513107 = Some (OpImm ALU_ADD 12 8 808, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x120 *)
Lemma RF_inflate_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x120)%Z)) : word) = Some 46215203. Proof. vm_refl. Qed.
Lemma RE_inflate_x120 : is_ecall 46215203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x120 : decode_any 46215203 = Some (Store SZ8 2 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x124 *)
Lemma RF_inflate_x124 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x124)%Z)) : word) = Some 147064339. Proof. vm_refl. Qed.
Lemma RE_inflate_x124 : is_ecall 147064339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x124 : decode_any 147064339 = Some (OpImm ALU_ADD 12 8 140, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x128 *)
Lemma RF_inflate_x128 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x128)%Z)) : word) = Some 12661795. Proof. vm_refl. Qed.
Lemma RE_inflate_x128 : is_ecall 12661795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x128 : decode_any 12661795 = Some (Store SZ8 2 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12c *)
Lemma RF_inflate_x12c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12c)%Z)) : word) = Some 4290086427. Proof. vm_refl. Qed.
Lemma RE_inflate_x12c : is_ecall 4290086427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12c : decode_any 4290086427 = Some (OpImm32 12 11 4091, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x130 *)
Lemma RF_inflate_x130 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x130)%Z)) : word) = Some 46217251. Proof. vm_refl. Qed.
Lemma RE_inflate_x130 : is_ecall 46217251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x130 : decode_any 46217251 = Some (Store SZ8 2 12 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x134 *)
Lemma RF_inflate_x134 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x134)%Z)) : word) = Some 4294952503. Proof. vm_refl. Qed.
Lemma RE_inflate_x134 : is_ecall 4294952503 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x134 : decode_any 4294952503 = Some (Lui 12 1048572, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x138 *)
Lemma RF_inflate_x138 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x138)%Z)) : word) = Some 150024227. Proof. vm_refl. Qed.
Lemma RE_inflate_x138 : is_ecall 150024227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x138 : decode_any 150024227 = Some (Store SZ8 2 15 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13c *)
Lemma RF_inflate_x13c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13c)%Z)) : word) = Some 4294428563. Proof. vm_refl. Qed.
Lemma RE_inflate_x13c : is_ecall 4294428563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13c : decode_any 4294428563 = Some (OpImm ALU_XOR 15 15 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x140 *)
Lemma RF_inflate_x140 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x140)%Z)) : word) = Some 116472867. Proof. vm_refl. Qed.
Lemma RE_inflate_x140 : is_ecall 116472867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x140 : decode_any 116472867 = Some (Store SZ8 2 15 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x144 *)
Lemma RF_inflate_x144 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x144)%Z)) : word) = Some 214304283. Proof. vm_refl. Qed.
Lemma RE_inflate_x144 : is_ecall 214304283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x144 : decode_any 214304283 = Some (OpImm32 12 12 204, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x148 *)
Lemma RF_inflate_x148 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x148)%Z)) : word) = Some 113325091. Proof. vm_refl. Qed.
Lemma RE_inflate_x148 : is_ecall 113325091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x148 : decode_any 113325091 = Some (Store SZ8 2 12 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14c *)
Lemma RF_inflate_x14c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14c)%Z)) : word) = Some 4294903319. Proof. vm_refl. Qed.
Lemma RE_inflate_x14c : is_ecall 4294903319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14c : decode_any 4294903319 = Some (Auipc 12 1048560, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x150 *)
Lemma RF_inflate_x150 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x150)%Z)) : word) = Some 3871737363. Proof. vm_refl. Qed.
Lemma RE_inflate_x150 : is_ecall 3871737363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x150 : decode_any 3871737363 = Some (OpImm ALU_ADD 12 12 3692, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x154 *)
Lemma RF_inflate_x154 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x154)%Z)) : word) = Some 113324067. Proof. vm_refl. Qed.
Lemma RE_inflate_x154 : is_ecall 113324067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x154 : decode_any 113324067 = Some (Store SZ8 2 12 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x158 *)
Lemma RF_inflate_x158 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x158)%Z)) : word) = Some 91304995. Proof. vm_refl. Qed.
Lemma RE_inflate_x158 : is_ecall 91304995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x158 : decode_any 91304995 = Some (Store SZ8 2 23 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15c *)
Lemma RF_inflate_x15c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15c)%Z)) : word) = Some 115423267. Proof. vm_refl. Qed.
Lemma RE_inflate_x15c : is_ecall 115423267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15c : decode_any 115423267 = Some (Store SZ8 2 14 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x160 *)
Lemma RF_inflate_x160 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x160)%Z)) : word) = Some 81869859. Proof. vm_refl. Qed.
Lemma RE_inflate_x160 : is_ecall 81869859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x160 : decode_any 81869859 = Some (Store SZ8 2 14 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x164 *)
Lemma RF_inflate_x164 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x164)%Z)) : word) = Some 428307. Proof. vm_refl. Qed.
Lemma RE_inflate_x164 : is_ecall 428307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x164 : decode_any 428307 = Some (OpImm ALU_ADD 18 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x168 *)
Lemma RF_inflate_x168 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x168)%Z)) : word) = Some 145830947. Proof. vm_refl. Qed.
Lemma RE_inflate_x168 : is_ecall 145830947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x168 : decode_any 145830947 = Some (Store SZ8 2 11 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16c *)
Lemma RF_inflate_x16c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16c)%Z)) : word) = Some 68237347. Proof. vm_refl. Qed.
Lemma RE_inflate_x16c : is_ecall 68237347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16c : decode_any 68237347 = Some (Store SZ8 2 1 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x170 *)
Lemma RF_inflate_x170 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x170)%Z)) : word) = Some 8660483. Proof. vm_refl. Qed.
Lemma RE_inflate_x170 : is_ecall 8660483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x170 : decode_any 8660483 = Some (Load SZ4 true 12 8 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x174 *)
Lemma RF_inflate_x174 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x174)%Z)) : word) = Some 109131523. Proof. vm_refl. Qed.
Lemma RE_inflate_x174 : is_ecall 109131523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x174 : decode_any 109131523 = Some (Load SZ8 true 14 2 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x178 *)
Lemma RF_inflate_x178 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x178)%Z)) : word) = Some 15074867. Proof. vm_refl. Qed.
Lemma RE_inflate_x178 : is_ecall 15074867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x178 : decode_any 15074867 = Some (Op ALU_ADD 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17c *)
Lemma RF_inflate_x17c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17c)%Z)) : word) = Some 31459091. Proof. vm_refl. Qed.
Lemma RE_inflate_x17c : is_ecall 31459091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17c : decode_any 31459091 = Some (OpImm ALU_ADD 14 0 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x180 *)
Lemma RF_inflate_x180 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x180)%Z)) : word) = Some 13071459. Proof. vm_refl. Qed.
Lemma RE_inflate_x180 : is_ecall 13071459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x180 : decode_any 13071459 = Some (Branch BC_GEU 14 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x184 *)
Lemma RF_inflate_x184 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x184)%Z)) : word) = Some 1702895727. Proof. vm_refl. Qed.
Lemma RE_inflate_x184 : is_ecall 1702895727 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x184 : decode_any 1702895727 = Some (Jal 0 9816, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x188 *)
Lemma RF_inflate_x188 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x188)%Z)) : word) = Some 2496019. Proof. vm_refl. Qed.
Lemma RE_inflate_x188 : is_ecall 2496019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x188 : decode_any 2496019 = Some (ShiftImm ALU_SLL 12 12 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18c *)
Lemma RF_inflate_x18c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18c)%Z)) : word) = Some 100742915. Proof. vm_refl. Qed.
Lemma RE_inflate_x18c : is_ecall 100742915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18c : decode_any 100742915 = Some (Load SZ8 true 14 2 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x190 *)
Lemma RF_inflate_x190 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x190)%Z)) : word) = Some 15074867. Proof. vm_refl. Qed.
Lemma RE_inflate_x190 : is_ecall 15074867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x190 : decode_any 15074867 = Some (Op ALU_ADD 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x194 *)
Lemma RF_inflate_x194 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x194)%Z)) : word) = Some 402947. Proof. vm_refl. Qed.
Lemma RE_inflate_x194 : is_ecall 402947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x194 : decode_any 402947 = Some (Load SZ4 true 12 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x198 *)
Lemma RF_inflate_x198 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x198)%Z)) : word) = Some 15074867. Proof. vm_refl. Qed.
Lemma RE_inflate_x198 : is_ecall 15074867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x198 : decode_any 15074867 = Some (Op ALU_ADD 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19c *)
Lemma RF_inflate_x19c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19c)%Z)) : word) = Some 4291825043. Proof. vm_refl. Qed.
Lemma RE_inflate_x19c : is_ecall 4291825043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19c : decode_any 4291825043 = Some (OpImm ALU_ADD 27 0 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a0 *)
Lemma RF_inflate_x1a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a0)%Z)) : word) = Some 393319. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a0 : is_ecall 393319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a0 : decode_any 393319 = Some (Jalr 0 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a4 *)
Lemma RF_inflate_x1a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a4)%Z)) : word) = Some 17049347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a4 : is_ecall 17049347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a4 : decode_any 17049347 = Some (Load SZ4 true 14 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a8 *)
Lemma RF_inflate_x1a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a8)%Z)) : word) = Some 1141312227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a8 : is_ecall 1141312227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a8 : decode_any 1141312227 = Some (Branch BC_EQ 14 0 3156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ac *)
Lemma RF_inflate_x1ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ac)%Z)) : word) = Some 15730067. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ac : is_ecall 15730067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ac : decode_any 15730067 = Some (OpImm ALU_ADD 11 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b0 *)
Lemma RF_inflate_x1b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b0)%Z)) : word) = Some 1429596387. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b0 : is_ecall 1429596387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b0 : decode_any 1429596387 = Some (Branch BC_LTU 11 19 3408, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b4 *)
Lemma RF_inflate_x1b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b4)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b4 : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b4 : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b8 *)
Lemma RF_inflate_x1b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b8)%Z)) : word) = Some 624147. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b8 : is_ecall 624147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b8 : decode_any 624147 = Some (OpImm ALU_ADD 12 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bc *)
Lemma RF_inflate_x1bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bc)%Z)) : word) = Some 624531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bc : is_ecall 624531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bc : decode_any 624531 = Some (OpImm ALU_ADD 15 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c0 *)
Lemma RF_inflate_x1c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c0)%Z)) : word) = Some 757139. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c0 : is_ecall 757139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c0 : decode_any 757139 = Some (OpImm ALU_ADD 27 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c4 *)
Lemma RF_inflate_x1c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c4)%Z)) : word) = Some 854035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c4 : is_ecall 854035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c4 : decode_any 854035 = Some (OpImm ALU_ADD 16 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c8 *)
Lemma RF_inflate_x1c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c8)%Z)) : word) = Some 889955. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c8 : is_ecall 889955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c8 : decode_any 889955 = Some (Branch BC_NE 27 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cc *)
Lemma RF_inflate_x1cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cc)%Z)) : word) = Some 587210863. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cc : is_ecall 587210863 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cc : decode_any 587210863 = Some (Jal 0 8752, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d0 *)
Lemma RF_inflate_x1d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d0)%Z)) : word) = Some 493203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d0 : is_ecall 493203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d0 : decode_any 493203 = Some (OpImm ALU_ADD 13 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d4 *)
Lemma RF_inflate_x1d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d4)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d4 : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d4 : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d8 *)
Lemma RF_inflate_x1d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d8)%Z)) : word) = Some 2099091. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d8 : is_ecall 2099091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d8 : decode_any 2099091 = Some (OpImm ALU_ADD 15 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dc *)
Lemma RF_inflate_x1dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dc)%Z)) : word) = Some 16118883. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dc : is_ecall 16118883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dc : decode_any 16118883 = Some (Branch BC_GEU 11 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e0 *)
Lemma RF_inflate_x1e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e0)%Z)) : word) = Some 1711284335. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e0 : is_ecall 1711284335 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e0 : decode_any 1711284335 = Some (Jal 0 9824, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e4 *)
Lemma RF_inflate_x1e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e4)%Z)) : word) = Some 1575443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e4 : is_ecall 1575443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e4 : decode_any 1575443 = Some (OpImm ALU_ADD 20 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e8 *)
Lemma RF_inflate_x1e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e8)%Z)) : word) = Some 542723. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e8 : is_ecall 542723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e8 : decode_any 542723 = Some (Load SZ1 false 16 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ec *)
Lemma RF_inflate_x1ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ec)%Z)) : word) = Some 4294806939. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ec : is_ecall 4294806939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ec : decode_any 4294806939 = Some (OpImm32 27 27 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f0 *)
Lemma RF_inflate_x1f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f0)%Z)) : word) = Some 8816531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f0 : is_ecall 8816531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f0 : decode_any 8816531 = Some (OpImm ALU_ADD 15 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f4 *)
Lemma RF_inflate_x1f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f4)%Z)) : word) = Some 8390803. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f4 : is_ecall 8390803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f4 : decode_any 8390803 = Some (OpImm ALU_ADD 17 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f8 *)
Lemma RF_inflate_x1f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f8)%Z)) : word) = Some 14161971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f8 : is_ecall 14161971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f8 : decode_any 14161971 = Some (Op ALU_SLL 16 16 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fc *)
Lemma RF_inflate_x1fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fc)%Z)) : word) = Some 26741939. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fc : is_ecall 26741939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fc : decode_any 26741939 = Some (Op ALU_ADD 25 16 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x200 *)
Lemma RF_inflate_x200 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x200)%Z)) : word) = Some 8783387. Proof. vm_refl. Qed.
Lemma RE_inflate_x200 : is_ecall 8783387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x200 : decode_any 8783387 = Some (OpImm32 12 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x204 *)
Lemma RF_inflate_x204 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x204)%Z)) : word) = Some 657427. Proof. vm_refl. Qed.
Lemma RE_inflate_x204 : is_ecall 657427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x204 : decode_any 657427 = Some (OpImm ALU_ADD 16 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x208 *)
Lemma RF_inflate_x208 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x208)%Z)) : word) = Some 4246135011. Proof. vm_refl. Qed.
Lemma RE_inflate_x208 : is_ecall 4246135011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x208 : decode_any 4246135011 = Some (Branch BC_LTU 13 17 8128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20c *)
Lemma RF_inflate_x20c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20c)%Z)) : word) = Some 1343225967. Proof. vm_refl. Qed.
Lemma RE_inflate_x20c : is_ecall 1343225967 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20c : decode_any 1343225967 = Some (Jal 0 3328, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x210 *)
Lemma RF_inflate_x210 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x210)%Z)) : word) = Some 117519747. Proof. vm_refl. Qed.
Lemma RE_inflate_x210 : is_ecall 117519747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x210 : decode_any 117519747 = Some (Load SZ8 true 11 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x214 *)
Lemma RF_inflate_x214 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x214)%Z)) : word) = Some 365667. Proof. vm_refl. Qed.
Lemma RE_inflate_x214 : is_ecall 365667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x214 : decode_any 365667 = Some (Branch BC_NE 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x218 *)
Lemma RF_inflate_x218 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x218)%Z)) : word) = Some 1023418479. Proof. vm_refl. Qed.
Lemma RE_inflate_x218 : is_ecall 1023418479 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x218 : decode_any 1023418479 = Some (Jal 0 9168, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21c *)
Lemma RF_inflate_x21c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21c)%Z)) : word) = Some 1344915. Proof. vm_refl. Qed.
Lemma RE_inflate_x21c : is_ecall 1344915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21c : decode_any 1344915 = Some (OpImm ALU_ADD 11 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x220 *)
Lemma RF_inflate_x220 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x220)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x220 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x220 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x224 *)
Lemma RF_inflate_x224 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x224)%Z)) : word) = Some 12973155. Proof. vm_refl. Qed.
Lemma RE_inflate_x224 : is_ecall 12973155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x224 : decode_any 12973155 = Some (Branch BC_GEU 11 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x228 *)
Lemma RF_inflate_x228 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x228)%Z)) : word) = Some 1635786863. Proof. vm_refl. Qed.
Lemma RE_inflate_x228 : is_ecall 1635786863 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x228 : decode_any 1635786863 = Some (Jal 0 9752, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22c *)
Lemma RF_inflate_x22c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22c)%Z)) : word) = Some 113526275. Proof. vm_refl. Qed.
Lemma RE_inflate_x22c : is_ecall 113526275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22c : decode_any 113526275 = Some (Load SZ1 false 12 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x230 *)
Lemma RF_inflate_x230 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x230)%Z)) : word) = Some 117520003. Proof. vm_refl. Qed.
Lemma RE_inflate_x230 : is_ecall 117520003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x230 : decode_any 117520003 = Some (Load SZ8 true 13 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x234 *)
Lemma RF_inflate_x234 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x234)%Z)) : word) = Some 4294346395. Proof. vm_refl. Qed.
Lemma RE_inflate_x234 : is_ecall 4294346395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x234 : decode_any 4294346395 = Some (OpImm32 13 13 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x238 *)
Lemma RF_inflate_x238 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x238)%Z)) : word) = Some 114374691. Proof. vm_refl. Qed.
Lemma RE_inflate_x238 : is_ecall 114374691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x238 : decode_any 114374691 = Some (Store SZ8 2 13 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23c *)
Lemma RF_inflate_x23c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23c)%Z)) : word) = Some 12877859. Proof. vm_refl. Qed.
Lemma RE_inflate_x23c : is_ecall 12877859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23c : decode_any 12877859 = Some (Store SZ1 9 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x240 *)
Lemma RF_inflate_x240 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x240)%Z)) : word) = Some 4285564435. Proof. vm_refl. Qed.
Lemma RE_inflate_x240 : is_ecall 4285564435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x240 : decode_any 4285564435 = Some (OpImm ALU_ADD 12 1 4087, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x244 *)
Lemma RF_inflate_x244 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x244)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x244 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x244 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x248 *)
Lemma RF_inflate_x248 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x248)%Z)) : word) = Some 361619. Proof. vm_refl. Qed.
Lemma RE_inflate_x248 : is_ecall 361619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x248 : decode_any 361619 = Some (OpImm ALU_ADD 9 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24c *)
Lemma RF_inflate_x24c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24c)%Z)) : word) = Some 1413480559. Proof. vm_refl. Qed.
Lemma RE_inflate_x24c : is_ecall 1413480559 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24c : decode_any 1413480559 = Some (Jal 0 1348, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x250 *)
Lemma RF_inflate_x250 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x250)%Z)) : word) = Some 121906563. Proof. vm_refl. Qed.
Lemma RE_inflate_x250 : is_ecall 121906563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x250 : decode_any 121906563 = Some (Load SZ4 true 11 8 116, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x254 *)
Lemma RF_inflate_x254 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x254)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x254 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x254 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x258 *)
Lemma RF_inflate_x258 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x258)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x258 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x258 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25c *)
Lemma RF_inflate_x25c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25c)%Z)) : word) = Some 365667. Proof. vm_refl. Qed.
Lemma RE_inflate_x25c : is_ecall 365667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25c : decode_any 365667 = Some (Branch BC_NE 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x260 *)
Lemma RF_inflate_x260 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x260)%Z)) : word) = Some 957354095. Proof. vm_refl. Qed.
Lemma RE_inflate_x260 : is_ecall 957354095 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x260 : decode_any 957354095 = Some (Jal 0 7056, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x264 *)
Lemma RF_inflate_x264 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x264)%Z)) : word) = Some 1153037539. Proof. vm_refl. Qed.
Lemma RE_inflate_x264 : is_ecall 1153037539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x264 : decode_any 1153037539 = Some (Branch BC_GEU 19 11 3144, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x268 *)
Lemma RF_inflate_x268 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x268)%Z)) : word) = Some 34183059. Proof. vm_refl. Qed.
Lemma RE_inflate_x268 : is_ecall 34183059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x268 : decode_any 34183059 = Some (ShiftImm ALU_SLL 15 19 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26c *)
Lemma RF_inflate_x26c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26c)%Z)) : word) = Some 33920659. Proof. vm_refl. Qed.
Lemma RE_inflate_x26c : is_ecall 33920659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26c : decode_any 33920659 = Some (ShiftImm ALU_SLL 13 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x270 *)
Lemma RF_inflate_x270 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x270)%Z)) : word) = Some 34068371. Proof. vm_refl. Qed.
Lemma RE_inflate_x270 : is_ecall 34068371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x270 : decode_any 34068371 = Some (ShiftImm ALU_SRL 15 15 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x274 *)
Lemma RF_inflate_x274 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x274)%Z)) : word) = Some 34002963. Proof. vm_refl. Qed.
Lemma RE_inflate_x274 : is_ecall 34002963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x274 : decode_any 34002963 = Some (ShiftImm ALU_SRL 16 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x278 *)
Lemma RF_inflate_x278 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x278)%Z)) : word) = Some 460947. Proof. vm_refl. Qed.
Lemma RE_inflate_x278 : is_ecall 460947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x278 : decode_any 460947 = Some (OpImm ALU_ADD 17 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27c *)
Lemma RF_inflate_x27c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27c)%Z)) : word) = Some 624275. Proof. vm_refl. Qed.
Lemma RE_inflate_x27c : is_ecall 624275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27c : decode_any 624275 = Some (OpImm ALU_ADD 13 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x280 *)
Lemma RF_inflate_x280 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x280)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x280 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x280 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x284 *)
Lemma RF_inflate_x284 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x284)%Z)) : word) = Some 459411. Proof. vm_refl. Qed.
Lemma RE_inflate_x284 : is_ecall 459411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x284 : decode_any 459411 = Some (OpImm ALU_ADD 5 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x288 *)
Lemma RF_inflate_x288 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x288)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_x288 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x288 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x28c *)
Lemma RF_inflate_x28c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x28c)%Z)) : word) = Some 671096943. Proof. vm_refl. Qed.
Lemma RE_inflate_x28c : is_ecall 671096943 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x28c : decode_any 671096943 = Some (Jal 0 8832, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x290 *)
Lemma RF_inflate_x290 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x290)%Z)) : word) = Some 1607827. Proof. vm_refl. Qed.
Lemma RE_inflate_x290 : is_ecall 1607827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x290 : decode_any 1607827 = Some (OpImm ALU_ADD 17 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x294 *)
Lemma RF_inflate_x294 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x294)%Z)) : word) = Some 2097939. Proof. vm_refl. Qed.
Lemma RE_inflate_x294 : is_ecall 2097939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x294 : decode_any 2097939 = Some (OpImm ALU_ADD 6 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x298 *)
Lemma RF_inflate_x298 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x298)%Z)) : word) = Some 6878307. Proof. vm_refl. Qed.
Lemma RE_inflate_x298 : is_ecall 6878307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x298 : decode_any 6878307 = Some (Branch BC_GEU 17 6 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x29c *)
Lemma RF_inflate_x29c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x29c)%Z)) : word) = Some 1514152047. Proof. vm_refl. Qed.
Lemma RE_inflate_x29c : is_ecall 1514152047 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x29c : decode_any 1514152047 = Some (Jal 0 9636, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2a0 *)
Lemma RF_inflate_x2a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2a0)%Z)) : word) = Some 66061075. Proof. vm_refl. Qed.
Lemma RE_inflate_x2a0 : is_ecall 66061075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2a0 : decode_any 66061075 = Some (OpImm ALU_ADD 6 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2a4 *)
Lemma RF_inflate_x2a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2a4)%Z)) : word) = Some 15955043. Proof. vm_refl. Qed.
Lemma RE_inflate_x2a4 : is_ecall 15955043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2a4 : decode_any 15955043 = Some (Branch BC_GEU 6 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2a8 *)
Lemma RF_inflate_x2a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2a8)%Z)) : word) = Some 1501569135. Proof. vm_refl. Qed.
Lemma RE_inflate_x2a8 : is_ecall 1501569135 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2a8 : decode_any 1501569135 = Some (Jal 0 9624, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2ac *)
Lemma RF_inflate_x2ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2ac)%Z)) : word) = Some 180995. Proof. vm_refl. Qed.
Lemma RE_inflate_x2ac : is_ecall 180995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2ac : decode_any 180995 = Some (Load SZ1 false 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2b0 *)
Lemma RF_inflate_x2b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2b0)%Z)) : word) = Some 1215763. Proof. vm_refl. Qed.
Lemma RE_inflate_x2b0 : is_ecall 1215763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2b0 : decode_any 1215763 = Some (OpImm ALU_ADD 26 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2b4 *)
Lemma RF_inflate_x2b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2b4)%Z)) : word) = Some 8816275. Proof. vm_refl. Qed.
Lemma RE_inflate_x2b4 : is_ecall 8816275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2b4 : decode_any 8816275 = Some (OpImm ALU_ADD 13 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2b8 *)
Lemma RF_inflate_x2b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2b8)%Z)) : word) = Some 15930035. Proof. vm_refl. Qed.
Lemma RE_inflate_x2b8 : is_ecall 15930035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2b8 : decode_any 15930035 = Some (Op ALU_SLL 5 6 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2bc *)
Lemma RF_inflate_x2bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2bc)%Z)) : word) = Some 8882067. Proof. vm_refl. Qed.
Lemma RE_inflate_x2bc : is_ecall 8882067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2bc : decode_any 8882067 = Some (OpImm ALU_ADD 15 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2c0 *)
Lemma RF_inflate_x2c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2c0)%Z)) : word) = Some 26381491. Proof. vm_refl. Qed.
Lemma RE_inflate_x2c0 : is_ecall 26381491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2c0 : decode_any 26381491 = Some (Op ALU_ADD 25 5 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2c4 *)
Lemma RF_inflate_x2c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2c4)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_x2c4 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2c4 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2c8 *)
Lemma RF_inflate_x2c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2c8)%Z)) : word) = Some 852627. Proof. vm_refl. Qed.
Lemma RE_inflate_x2c8 : is_ecall 852627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2c8 : decode_any 852627 = Some (OpImm ALU_ADD 5 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2cc *)
Lemma RF_inflate_x2cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2cc)%Z)) : word) = Some 4211601123. Proof. vm_refl. Qed.
Lemma RE_inflate_x2cc : is_ecall 4211601123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2cc : decode_any 4211601123 = Some (Branch BC_LTU 15 16 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2d0 *)
Lemma RF_inflate_x2d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2d0)%Z)) : word) = Some 1049624687. Proof. vm_refl. Qed.
Lemma RE_inflate_x2d0 : is_ecall 1049624687 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2d0 : decode_any 1049624687 = Some (Jal 0 3048, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2d4 *)
Lemma RF_inflate_x2d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2d4)%Z)) : word) = Some 163850371. Proof. vm_refl. Qed.
Lemma RE_inflate_x2d4 : is_ecall 163850371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2d4 : decode_any 163850371 = Some (Load SZ4 true 17 8 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2d8 *)
Lemma RF_inflate_x2d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2d8)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x2d8 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2d8 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2dc *)
Lemma RF_inflate_x2dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2dc)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x2dc : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2dc : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2e0 *)
Lemma RF_inflate_x2e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2e0)%Z)) : word) = Some 1447034991. Proof. vm_refl. Qed.
Lemma RE_inflate_x2e0 : is_ecall 1447034991 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2e0 : decode_any 1447034991 = Some (Jal 0 1380, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2e4 *)
Lemma RF_inflate_x2e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2e4)%Z)) : word) = Some 121906947. Proof. vm_refl. Qed.
Lemma RE_inflate_x2e4 : is_ecall 121906947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2e4 : decode_any 121906947 = Some (Load SZ4 true 14 8 116, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2e8 *)
Lemma RF_inflate_x2e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2e8)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x2e8 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2e8 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2ec *)
Lemma RF_inflate_x2ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2ec)%Z)) : word) = Some 1481642095. Proof. vm_refl. Qed.
Lemma RE_inflate_x2ec : is_ecall 1481642095 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2ec : decode_any 1481642095 = Some (Jal 0 7556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2f0 *)
Lemma RF_inflate_x2f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2f0)%Z)) : word) = Some 32507155. Proof. vm_refl. Qed.
Lemma RE_inflate_x2f0 : is_ecall 32507155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2f0 : decode_any 32507155 = Some (OpImm ALU_ADD 10 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2f4 *)
Lemma RF_inflate_x2f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2f4)%Z)) : word) = Some 624257123. Proof. vm_refl. Qed.
Lemma RE_inflate_x2f4 : is_ecall 624257123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2f4 : decode_any 624257123 = Some (Branch BC_LTU 10 19 592, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2f8 *)
Lemma RF_inflate_x2f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2f8)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x2f8 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2f8 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2fc *)
Lemma RF_inflate_x2fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2fc)%Z)) : word) = Some 624787. Proof. vm_refl. Qed.
Lemma RE_inflate_x2fc : is_ecall 624787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2fc : decode_any 624787 = Some (OpImm ALU_ADD 17 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x300 *)
Lemma RF_inflate_x300 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x300)%Z)) : word) = Some 754963. Proof. vm_refl. Qed.
Lemma RE_inflate_x300 : is_ecall 754963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x300 : decode_any 754963 = Some (OpImm ALU_ADD 10 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x304 *)
Lemma RF_inflate_x304 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x304)%Z)) : word) = Some 854035. Proof. vm_refl. Qed.
Lemma RE_inflate_x304 : is_ecall 854035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x304 : decode_any 854035 = Some (OpImm ALU_ADD 16 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x308 *)
Lemma RF_inflate_x308 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x308)%Z)) : word) = Some 332899. Proof. vm_refl. Qed.
Lemma RE_inflate_x308 : is_ecall 332899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x308 : decode_any 332899 = Some (Branch BC_NE 10 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x30c *)
Lemma RF_inflate_x30c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x30c)%Z)) : word) = Some 427827311. Proof. vm_refl. Qed.
Lemma RE_inflate_x30c : is_ecall 427827311 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x30c : decode_any 427827311 = Some (Jal 0 8600, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x310 *)
Lemma RF_inflate_x310 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x310)%Z)) : word) = Some 1509139. Proof. vm_refl. Qed.
Lemma RE_inflate_x310 : is_ecall 1509139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x310 : decode_any 1509139 = Some (OpImm ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x314 *)
Lemma RF_inflate_x314 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x314)%Z)) : word) = Some 2098579. Proof. vm_refl. Qed.
Lemma RE_inflate_x314 : is_ecall 2098579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x314 : decode_any 2098579 = Some (OpImm ALU_ADD 11 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x318 *)
Lemma RF_inflate_x318 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x318)%Z)) : word) = Some 12022883. Proof. vm_refl. Qed.
Lemma RE_inflate_x318 : is_ecall 12022883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x318 : decode_any 12022883 = Some (Branch BC_GEU 14 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x31c *)
Lemma RF_inflate_x31c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x31c)%Z)) : word) = Some 1379934319. Proof. vm_refl. Qed.
Lemma RE_inflate_x31c : is_ecall 1379934319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x31c : decode_any 1379934319 = Some (Jal 0 9508, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x320 *)
Lemma RF_inflate_x320 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x320)%Z)) : word) = Some 558995. Proof. vm_refl. Qed.
Lemma RE_inflate_x320 : is_ecall 558995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x320 : decode_any 558995 = Some (OpImm ALU_ADD 15 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x324 *)
Lemma RF_inflate_x324 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x324)%Z)) : word) = Some 542083. Proof. vm_refl. Qed.
Lemma RE_inflate_x324 : is_ecall 542083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x324 : decode_any 542083 = Some (Load SZ1 false 11 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x328 *)
Lemma RF_inflate_x328 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x328)%Z)) : word) = Some 1574419. Proof. vm_refl. Qed.
Lemma RE_inflate_x328 : is_ecall 1574419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x328 : decode_any 1574419 = Some (OpImm ALU_ADD 12 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x32c *)
Lemma RF_inflate_x32c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x32c)%Z)) : word) = Some 4294247707. Proof. vm_refl. Qed.
Lemma RE_inflate_x32c : is_ecall 4294247707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x32c : decode_any 4294247707 = Some (OpImm32 10 10 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x330 *)
Lemma RF_inflate_x330 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x330)%Z)) : word) = Some 25166483. Proof. vm_refl. Qed.
Lemma RE_inflate_x330 : is_ecall 25166483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x330 : decode_any 25166483 = Some (OpImm ALU_ADD 5 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x334 *)
Lemma RF_inflate_x334 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x334)%Z)) : word) = Some 18191795. Proof. vm_refl. Qed.
Lemma RE_inflate_x334 : is_ecall 18191795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x334 : decode_any 18191795 = Some (Op ALU_SLL 11 11 17, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x338 *)
Lemma RF_inflate_x338 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x338)%Z)) : word) = Some 26578099. Proof. vm_refl. Qed.
Lemma RE_inflate_x338 : is_ecall 26578099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x338 : decode_any 26578099 = Some (Op ALU_ADD 25 11 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x33c *)
Lemma RF_inflate_x33c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x33c)%Z)) : word) = Some 8947859. Proof. vm_refl. Qed.
Lemma RE_inflate_x33c : is_ecall 8947859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x33c : decode_any 8947859 = Some (OpImm ALU_ADD 17 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x340 *)
Lemma RF_inflate_x340 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x340)%Z)) : word) = Some 395283. Proof. vm_refl. Qed.
Lemma RE_inflate_x340 : is_ecall 395283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x340 : decode_any 395283 = Some (OpImm ALU_ADD 16 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x344 *)
Lemma RF_inflate_x344 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x344)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x344 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x344 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x348 *)
Lemma RF_inflate_x348 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x348)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x348 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x348 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x34c *)
Lemma RF_inflate_x34c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x34c)%Z)) : word) = Some 4200066787. Proof. vm_refl. Qed.
Lemma RE_inflate_x34c : is_ecall 4200066787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x34c : decode_any 4200066787 = Some (Branch BC_LTU 15 5 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x350 *)
Lemma RF_inflate_x350 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x350)%Z)) : word) = Some 532676719. Proof. vm_refl. Qed.
Lemma RE_inflate_x350 : is_ecall 532676719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x350 : decode_any 532676719 = Some (Jal 0 508, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x354 *)
Lemma RF_inflate_x354 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x354)%Z)) : word) = Some 32507411. Proof. vm_refl. Qed.
Lemma RE_inflate_x354 : is_ecall 32507411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x354 : decode_any 32507411 = Some (OpImm ALU_ADD 12 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x358 *)
Lemma RF_inflate_x358 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x358)%Z)) : word) = Some 756243. Proof. vm_refl. Qed.
Lemma RE_inflate_x358 : is_ecall 756243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x358 : decode_any 756243 = Some (OpImm ALU_ADD 20 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x35c *)
Lemma RF_inflate_x35c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x35c)%Z)) : word) = Some 855443. Proof. vm_refl. Qed.
Lemma RE_inflate_x35c : is_ecall 855443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x35c : decode_any 855443 = Some (OpImm ALU_ADD 27 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x360 *)
Lemma RF_inflate_x360 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x360)%Z)) : word) = Some 1731623651. Proof. vm_refl. Qed.
Lemma RE_inflate_x360 : is_ecall 1731623651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x360 : decode_any 1731623651 = Some (Branch BC_GEU 12 19 3700, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x364 *)
Lemma RF_inflate_x364 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x364)%Z)) : word) = Some 1817182319. Proof. vm_refl. Qed.
Lemma RE_inflate_x364 : is_ecall 1817182319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x364 : decode_any 1817182319 = Some (Jal 0 3780, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x368 *)
Lemma RF_inflate_x368 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x368)%Z)) : word) = Some 7992851. Proof. vm_refl. Qed.
Lemma RE_inflate_x368 : is_ecall 7992851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x368 : decode_any 7992851 = Some (OpImm ALU_AND 12 19 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x36c *)
Lemma RF_inflate_x36c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x36c)%Z)) : word) = Some 32507667. Proof. vm_refl. Qed.
Lemma RE_inflate_x36c : is_ecall 32507667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x36c : decode_any 32507667 = Some (OpImm ALU_ADD 14 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x370 *)
Lemma RF_inflate_x370 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x370)%Z)) : word) = Some 13425843. Proof. vm_refl. Qed.
Lemma RE_inflate_x370 : is_ecall 13425843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x370 : decode_any 13425843 = Some (Op ALU_SRL 25 25 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x374 *)
Lemma RF_inflate_x374 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x374)%Z)) : word) = Some 825715299. Proof. vm_refl. Qed.
Lemma RE_inflate_x374 : is_ecall 825715299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x374 : decode_any 825715299 = Some (Branch BC_LTU 14 19 788, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x378 *)
Lemma RF_inflate_x378 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x378)%Z)) : word) = Some 25819027. Proof. vm_refl. Qed.
Lemma RE_inflate_x378 : is_ecall 25819027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x378 : decode_any 25819027 = Some (OpImm ALU_AND 15 19 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x37c *)
Lemma RF_inflate_x37c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x37c)%Z)) : word) = Some 854035. Proof. vm_refl. Qed.
Lemma RE_inflate_x37c : is_ecall 854035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x37c : decode_any 854035 = Some (OpImm ALU_ADD 16 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x380 *)
Lemma RF_inflate_x380 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x380)%Z)) : word) = Some 493971. Proof. vm_refl. Qed.
Lemma RE_inflate_x380 : is_ecall 493971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x380 : decode_any 493971 = Some (OpImm ALU_ADD 19 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x384 *)
Lemma RF_inflate_x384 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x384)%Z)) : word) = Some 492179. Proof. vm_refl. Qed.
Lemma RE_inflate_x384 : is_ecall 492179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x384 : decode_any 492179 = Some (OpImm ALU_ADD 5 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x388 *)
Lemma RF_inflate_x388 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x388)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x388 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x388 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x38c *)
Lemma RF_inflate_x38c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x38c)%Z)) : word) = Some 852755. Proof. vm_refl. Qed.
Lemma RE_inflate_x38c : is_ecall 852755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x38c : decode_any 852755 = Some (OpImm ALU_ADD 6 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x390 *)
Lemma RF_inflate_x390 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x390)%Z)) : word) = Some 398435. Proof. vm_refl. Qed.
Lemma RE_inflate_x390 : is_ecall 398435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x390 : decode_any 398435 = Some (Branch BC_NE 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x394 *)
Lemma RF_inflate_x394 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x394)%Z)) : word) = Some 306192495. Proof. vm_refl. Qed.
Lemma RE_inflate_x394 : is_ecall 306192495 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x394 : decode_any 306192495 = Some (Jal 0 8484, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x398 *)
Lemma RF_inflate_x398 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x398)%Z)) : word) = Some 1574931. Proof. vm_refl. Qed.
Lemma RE_inflate_x398 : is_ecall 1574931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x398 : decode_any 1574931 = Some (OpImm ALU_ADD 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x39c *)
Lemma RF_inflate_x39c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x39c)%Z)) : word) = Some 2098579. Proof. vm_refl. Qed.
Lemma RE_inflate_x39c : is_ecall 2098579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x39c : decode_any 2098579 = Some (OpImm ALU_ADD 11 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3a0 *)
Lemma RF_inflate_x3a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3a0)%Z)) : word) = Some 12088419. Proof. vm_refl. Qed.
Lemma RE_inflate_x3a0 : is_ecall 12088419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3a0 : decode_any 12088419 = Some (Branch BC_GEU 16 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3a4 *)
Lemma RF_inflate_x3a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3a4)%Z)) : word) = Some 1237327983. Proof. vm_refl. Qed.
Lemma RE_inflate_x3a4 : is_ecall 1237327983 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3a4 : decode_any 1237327983 = Some (Jal 0 9372, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3a8 *)
Lemma RF_inflate_x3a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3a8)%Z)) : word) = Some 166035. Proof. vm_refl. Qed.
Lemma RE_inflate_x3a8 : is_ecall 166035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3a8 : decode_any 166035 = Some (OpImm ALU_ADD 17 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3ac *)
Lemma RF_inflate_x3ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3ac)%Z)) : word) = Some 1246995. Proof. vm_refl. Qed.
Lemma RE_inflate_x3ac : is_ecall 1246995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3ac : decode_any 1246995 = Some (OpImm ALU_ADD 14 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3b0 *)
Lemma RF_inflate_x3b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3b0)%Z)) : word) = Some 214403. Proof. vm_refl. Qed.
Lemma RE_inflate_x3b0 : is_ecall 214403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3b0 : decode_any 214403 = Some (Load SZ1 false 11 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3b4 *)
Lemma RF_inflate_x3b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3b4)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x3b4 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3b4 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3b8 *)
Lemma RF_inflate_x3b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3b8)%Z)) : word) = Some 8553107. Proof. vm_refl. Qed.
Lemma RE_inflate_x3b8 : is_ecall 8553107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3b8 : decode_any 8553107 = Some (OpImm ALU_ADD 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3bc *)
Lemma RF_inflate_x3bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3bc)%Z)) : word) = Some 25166739. Proof. vm_refl. Qed.
Lemma RE_inflate_x3bc : is_ecall 25166739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3bc : decode_any 25166739 = Some (OpImm ALU_ADD 7 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3c0 *)
Lemma RF_inflate_x3c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3c0)%Z)) : word) = Some 18191795. Proof. vm_refl. Qed.
Lemma RE_inflate_x3c0 : is_ecall 18191795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3c0 : decode_any 18191795 = Some (Op ALU_SLL 11 11 17, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3c4 *)
Lemma RF_inflate_x3c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3c4)%Z)) : word) = Some 26578099. Proof. vm_refl. Qed.
Lemma RE_inflate_x3c4 : is_ecall 26578099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3c4 : decode_any 26578099 = Some (Op ALU_ADD 25 11 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3c8 *)
Lemma RF_inflate_x3c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3c8)%Z)) : word) = Some 9013659. Proof. vm_refl. Qed.
Lemma RE_inflate_x3c8 : is_ecall 9013659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3c8 : decode_any 9013659 = Some (OpImm32 19 19 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3cc *)
Lemma RF_inflate_x3cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3cc)%Z)) : word) = Some 459539. Proof. vm_refl. Qed.
Lemma RE_inflate_x3cc : is_ecall 459539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3cc : decode_any 459539 = Some (OpImm ALU_ADD 6 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3d0 *)
Lemma RF_inflate_x3d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3d0)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x3d0 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3d0 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3d4 *)
Lemma RF_inflate_x3d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3d4)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x3d4 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3d4 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3d8 *)
Lemma RF_inflate_x3d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3d8)%Z)) : word) = Some 4202228963. Proof. vm_refl. Qed.
Lemma RE_inflate_x3d8 : is_ecall 4202228963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3d8 : decode_any 4202228963 = Some (Branch BC_LTU 17 7 8120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3dc *)
Lemma RF_inflate_x3dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3dc)%Z)) : word) = Some 729809007. Proof. vm_refl. Qed.
Lemma RE_inflate_x3dc : is_ecall 729809007 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3dc : decode_any 729809007 = Some (Jal 0 696, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3e0 *)
Lemma RF_inflate_x3e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3e0)%Z)) : word) = Some 15730067. Proof. vm_refl. Qed.
Lemma RE_inflate_x3e0 : is_ecall 15730067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3e0 : decode_any 15730067 = Some (OpImm ALU_ADD 11 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3e4 *)
Lemma RF_inflate_x3e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3e4)%Z)) : word) = Some 1026941539. Proof. vm_refl. Qed.
Lemma RE_inflate_x3e4 : is_ecall 1026941539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3e4 : decode_any 1026941539 = Some (Branch BC_LTU 11 19 964, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3e8 *)
Lemma RF_inflate_x3e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3e8)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x3e8 : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3e8 : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3ec *)
Lemma RF_inflate_x3ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3ec)%Z)) : word) = Some 624147. Proof. vm_refl. Qed.
Lemma RE_inflate_x3ec : is_ecall 624147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3ec : decode_any 624147 = Some (OpImm ALU_ADD 12 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3f0 *)
Lemma RF_inflate_x3f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3f0)%Z)) : word) = Some 624531. Proof. vm_refl. Qed.
Lemma RE_inflate_x3f0 : is_ecall 624531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3f0 : decode_any 624531 = Some (OpImm ALU_ADD 15 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3f4 *)
Lemma RF_inflate_x3f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3f4)%Z)) : word) = Some 756243. Proof. vm_refl. Qed.
Lemma RE_inflate_x3f4 : is_ecall 756243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3f4 : decode_any 756243 = Some (OpImm ALU_ADD 20 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3f8 *)
Lemma RF_inflate_x3f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3f8)%Z)) : word) = Some 854035. Proof. vm_refl. Qed.
Lemma RE_inflate_x3f8 : is_ecall 854035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3f8 : decode_any 854035 = Some (OpImm ALU_ADD 16 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x3fc *)
Lemma RF_inflate_x3fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x3fc)%Z)) : word) = Some 660579. Proof. vm_refl. Qed.
Lemma RE_inflate_x3fc : is_ecall 660579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x3fc : decode_any 660579 = Some (Branch BC_NE 20 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x400 *)
Lemma RF_inflate_x400 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x400)%Z)) : word) = Some 58728559. Proof. vm_refl. Qed.
Lemma RE_inflate_x400 : is_ecall 58728559 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x400 : decode_any 58728559 = Some (Jal 0 8248, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x404 *)
Lemma RF_inflate_x404 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x404)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_inflate_x404 : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x404 : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x408 *)
Lemma RF_inflate_x408 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x408)%Z)) : word) = Some 2098835. Proof. vm_refl. Qed.
Lemma RE_inflate_x408 : is_ecall 2098835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x408 : decode_any 2098835 = Some (OpImm ALU_ADD 13 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x40c *)
Lemma RF_inflate_x40c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x40c)%Z)) : word) = Some 14021731. Proof. vm_refl. Qed.
Lemma RE_inflate_x40c : is_ecall 14021731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x40c : decode_any 14021731 = Some (Branch BC_GEU 11 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x410 *)
Lemma RF_inflate_x410 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x410)%Z)) : word) = Some 1124081775. Proof. vm_refl. Qed.
Lemma RE_inflate_x410 : is_ecall 1124081775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x410 : decode_any 1124081775 = Some (Jal 0 9264, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x414 *)
Lemma RF_inflate_x414 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x414)%Z)) : word) = Some 493331. Proof. vm_refl. Qed.
Lemma RE_inflate_x414 : is_ecall 493331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x414 : decode_any 493331 = Some (OpImm ALU_ADD 14 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x418 *)
Lemma RF_inflate_x418 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x418)%Z)) : word) = Some 1576339. Proof. vm_refl. Qed.
Lemma RE_inflate_x418 : is_ecall 1576339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x418 : decode_any 1576339 = Some (OpImm ALU_ADD 27 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x41c *)
Lemma RF_inflate_x41c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x41c)%Z)) : word) = Some 542339. Proof. vm_refl. Qed.
Lemma RE_inflate_x41c : is_ecall 542339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x41c : decode_any 542339 = Some (Load SZ1 false 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x420 *)
Lemma RF_inflate_x420 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x420)%Z)) : word) = Some 4294576667. Proof. vm_refl. Qed.
Lemma RE_inflate_x420 : is_ecall 4294576667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x420 : decode_any 4294576667 = Some (OpImm32 20 20 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x424 *)
Lemma RF_inflate_x424 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x424)%Z)) : word) = Some 8882067. Proof. vm_refl. Qed.
Lemma RE_inflate_x424 : is_ecall 8882067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x424 : decode_any 8882067 = Some (OpImm ALU_ADD 15 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x428 *)
Lemma RF_inflate_x428 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x428)%Z)) : word) = Some 8390803. Proof. vm_refl. Qed.
Lemma RE_inflate_x428 : is_ecall 8390803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x428 : decode_any 8390803 = Some (OpImm ALU_ADD 17 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x42c *)
Lemma RF_inflate_x42c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x42c)%Z)) : word) = Some 15111859. Proof. vm_refl. Qed.
Lemma RE_inflate_x42c : is_ecall 15111859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x42c : decode_any 15111859 = Some (Op ALU_SLL 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x430 *)
Lemma RF_inflate_x430 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x430)%Z)) : word) = Some 26643635. Proof. vm_refl. Qed.
Lemma RE_inflate_x430 : is_ecall 26643635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x430 : decode_any 26643635 = Some (Op ALU_ADD 25 13 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x434 *)
Lemma RF_inflate_x434 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x434)%Z)) : word) = Some 8783387. Proof. vm_refl. Qed.
Lemma RE_inflate_x434 : is_ecall 8783387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x434 : decode_any 8783387 = Some (OpImm32 12 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x438 *)
Lemma RF_inflate_x438 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x438)%Z)) : word) = Some 886803. Proof. vm_refl. Qed.
Lemma RE_inflate_x438 : is_ecall 886803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x438 : decode_any 886803 = Some (OpImm ALU_ADD 16 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x43c *)
Lemma RF_inflate_x43c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x43c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x43c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x43c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x440 *)
Lemma RF_inflate_x440 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x440)%Z)) : word) = Some 4212616931. Proof. vm_refl. Qed.
Lemma RE_inflate_x440 : is_ecall 4212616931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x440 : decode_any 4212616931 = Some (Branch BC_LTU 14 17 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x444 *)
Lemma RF_inflate_x444 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x444)%Z)) : word) = Some 922746991. Proof. vm_refl. Qed.
Lemma RE_inflate_x444 : is_ecall 922746991 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x444 : decode_any 922746991 = Some (Jal 0 880, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x448 *)
Lemma RF_inflate_x448 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x448)%Z)) : word) = Some 15730195. Proof. vm_refl. Qed.
Lemma RE_inflate_x448 : is_ecall 15730195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x448 : decode_any 15730195 = Some (OpImm ALU_ADD 12 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x44c *)
Lemma RF_inflate_x44c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x44c)%Z)) : word) = Some 1765178083. Proof. vm_refl. Qed.
Lemma RE_inflate_x44c : is_ecall 1765178083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x44c : decode_any 1765178083 = Some (Branch BC_GEU 12 19 3732, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x450 *)
Lemma RF_inflate_x450 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x450)%Z)) : word) = Some 1859125359. Proof. vm_refl. Qed.
Lemma RE_inflate_x450 : is_ecall 1859125359 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x450 : decode_any 1859125359 = Some (Jal 0 3820, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x454 *)
Lemma RF_inflate_x454 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x454)%Z)) : word) = Some 29648387. Proof. vm_refl. Qed.
Lemma RE_inflate_x454 : is_ecall 29648387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x454 : decode_any 29648387 = Some (Load SZ4 false 12 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x458 *)
Lemma RF_inflate_x458 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x458)%Z)) : word) = Some 1074165523. Proof. vm_refl. Qed.
Lemma RE_inflate_x458 : is_ecall 1074165523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x458 : decode_any 1074165523 = Some (OpImm ALU_AND 14 12 1024, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x45c *)
Lemma RF_inflate_x45c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x45c)%Z)) : word) = Some 2013725411. Proof. vm_refl. Qed.
Lemma RE_inflate_x45c : is_ecall 2013725411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x45c : decode_any 2013725411 = Some (Branch BC_EQ 14 0 3972, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x460 *)
Lemma RF_inflate_x460 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x460)%Z)) : word) = Some 15730451. Proof. vm_refl. Qed.
Lemma RE_inflate_x460 : is_ecall 15730451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x460 : decode_any 15730451 = Some (OpImm ALU_ADD 14 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x464 *)
Lemma RF_inflate_x464 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x464)%Z)) : word) = Some 2067230947. Proof. vm_refl. Qed.
Lemma RE_inflate_x464 : is_ecall 2067230947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x464 : decode_any 2067230947 = Some (Branch BC_GEU 14 19 4000, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x468 *)
Lemma RF_inflate_x468 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x468)%Z)) : word) = Some 2144338031. Proof. vm_refl. Qed.
Lemma RE_inflate_x468 : is_ecall 2144338031 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x468 : decode_any 2144338031 = Some (Jal 0 4092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x46c *)
Lemma RF_inflate_x46c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x46c)%Z)) : word) = Some 13632915. Proof. vm_refl. Qed.
Lemma RE_inflate_x46c : is_ecall 13632915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x46c : decode_any 13632915 = Some (OpImm ALU_ADD 11 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x470 *)
Lemma RF_inflate_x470 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x470)%Z)) : word) = Some 926279779. Proof. vm_refl. Qed.
Lemma RE_inflate_x470 : is_ecall 926279779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x470 : decode_any 926279779 = Some (Branch BC_LTU 11 19 880, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x474 *)
Lemma RF_inflate_x474 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x474)%Z)) : word) = Some 853907. Proof. vm_refl. Qed.
Lemma RE_inflate_x474 : is_ecall 853907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x474 : decode_any 853907 = Some (OpImm ALU_ADD 15 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x478 *)
Lemma RF_inflate_x478 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x478)%Z)) : word) = Some 624019. Proof. vm_refl. Qed.
Lemma RE_inflate_x478 : is_ecall 624019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x478 : decode_any 624019 = Some (OpImm ALU_ADD 11 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x47c *)
Lemma RF_inflate_x47c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x47c)%Z)) : word) = Some 624787. Proof. vm_refl. Qed.
Lemma RE_inflate_x47c : is_ecall 624787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x47c : decode_any 624787 = Some (OpImm ALU_ADD 17 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x480 *)
Lemma RF_inflate_x480 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x480)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x480 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x480 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x484 *)
Lemma RF_inflate_x484 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x484)%Z)) : word) = Some 852627. Proof. vm_refl. Qed.
Lemma RE_inflate_x484 : is_ecall 852627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x484 : decode_any 852627 = Some (OpImm ALU_ADD 5 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x488 *)
Lemma RF_inflate_x488 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x488)%Z)) : word) = Some 398435. Proof. vm_refl. Qed.
Lemma RE_inflate_x488 : is_ecall 398435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x488 : decode_any 398435 = Some (Branch BC_NE 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x48c *)
Lemma RF_inflate_x48c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x48c)%Z)) : word) = Some 2060456047. Proof. vm_refl. Qed.
Lemma RE_inflate_x48c : is_ecall 2060456047 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x48c : decode_any 2060456047 = Some (Jal 0 8108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x490 *)
Lemma RF_inflate_x490 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x490)%Z)) : word) = Some 1542035. Proof. vm_refl. Qed.
Lemma RE_inflate_x490 : is_ecall 1542035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x490 : decode_any 1542035 = Some (OpImm ALU_ADD 15 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x494 *)
Lemma RF_inflate_x494 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x494)%Z)) : word) = Some 2098835. Proof. vm_refl. Qed.
Lemma RE_inflate_x494 : is_ecall 2098835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x494 : decode_any 2098835 = Some (OpImm ALU_ADD 13 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x498 *)
Lemma RF_inflate_x498 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x498)%Z)) : word) = Some 14152803. Proof. vm_refl. Qed.
Lemma RE_inflate_x498 : is_ecall 14152803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x498 : decode_any 14152803 = Some (Branch BC_GEU 15 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x49c *)
Lemma RF_inflate_x49c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x49c)%Z)) : word) = Some 977281135. Proof. vm_refl. Qed.
Lemma RE_inflate_x49c : is_ecall 977281135 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x49c : decode_any 977281135 = Some (Jal 0 9124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4a0 *)
Lemma RF_inflate_x4a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4a0)%Z)) : word) = Some 559123. Proof. vm_refl. Qed.
Lemma RE_inflate_x4a0 : is_ecall 559123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4a0 : decode_any 559123 = Some (OpImm ALU_ADD 16 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4a4 *)
Lemma RF_inflate_x4a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4a4)%Z)) : word) = Some 1214227. Proof. vm_refl. Qed.
Lemma RE_inflate_x4a4 : is_ecall 1214227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4a4 : decode_any 1214227 = Some (OpImm ALU_ADD 14 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4a8 *)
Lemma RF_inflate_x4a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4a8)%Z)) : word) = Some 181891. Proof. vm_refl. Qed.
Lemma RE_inflate_x4a8 : is_ecall 181891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4a8 : decode_any 181891 = Some (Load SZ1 false 13 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4ac *)
Lemma RF_inflate_x4ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4ac)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x4ac : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4ac : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4b0 *)
Lemma RF_inflate_x4b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4b0)%Z)) : word) = Some 8947859. Proof. vm_refl. Qed.
Lemma RE_inflate_x4b0 : is_ecall 8947859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4b0 : decode_any 8947859 = Some (OpImm ALU_ADD 17 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4b4 *)
Lemma RF_inflate_x4b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4b4)%Z)) : word) = Some 6292243. Proof. vm_refl. Qed.
Lemma RE_inflate_x4b4 : is_ecall 6292243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4b4 : decode_any 6292243 = Some (OpImm ALU_ADD 6 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4b8 *)
Lemma RF_inflate_x4b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4b8)%Z)) : word) = Some 17209011. Proof. vm_refl. Qed.
Lemma RE_inflate_x4b8 : is_ecall 17209011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4b8 : decode_any 17209011 = Some (Op ALU_SLL 13 13 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4bc *)
Lemma RF_inflate_x4bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4bc)%Z)) : word) = Some 26643635. Proof. vm_refl. Qed.
Lemma RE_inflate_x4bc : is_ecall 26643635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4bc : decode_any 26643635 = Some (Op ALU_ADD 25 13 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4c0 *)
Lemma RF_inflate_x4c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4c0)%Z)) : word) = Some 8750483. Proof. vm_refl. Qed.
Lemma RE_inflate_x4c0 : is_ecall 8750483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4c0 : decode_any 8750483 = Some (OpImm ALU_ADD 11 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4c4 *)
Lemma RF_inflate_x4c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4c4)%Z)) : word) = Some 459411. Proof. vm_refl. Qed.
Lemma RE_inflate_x4c4 : is_ecall 459411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4c4 : decode_any 459411 = Some (OpImm ALU_ADD 5 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4c8 *)
Lemma RF_inflate_x4c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4c8)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x4c8 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4c8 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4cc *)
Lemma RF_inflate_x4cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4cc)%Z)) : word) = Some 4201148131. Proof. vm_refl. Qed.
Lemma RE_inflate_x4cc : is_ecall 4201148131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4cc : decode_any 4201148131 = Some (Branch BC_LTU 16 6 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4d0 *)
Lemma RF_inflate_x4d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4d0)%Z)) : word) = Some 834666607. Proof. vm_refl. Qed.
Lemma RE_inflate_x4d0 : is_ecall 834666607 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4d0 : decode_any 834666607 = Some (Jal 0 796, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4d4 *)
Lemma RF_inflate_x4d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4d4)%Z)) : word) = Some 17049347. Proof. vm_refl. Qed.
Lemma RE_inflate_x4d4 : is_ecall 17049347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4d4 : decode_any 17049347 = Some (Load SZ4 true 14 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4d8 *)
Lemma RF_inflate_x4d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4d8)%Z)) : word) = Some 302450915. Proof. vm_refl. Qed.
Lemma RE_inflate_x4d8 : is_ecall 302450915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4d8 : decode_any 302450915 = Some (Branch BC_EQ 14 0 2352, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4dc *)
Lemma RF_inflate_x4dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4dc)%Z)) : word) = Some 32507283. Proof. vm_refl. Qed.
Lemma RE_inflate_x4dc : is_ecall 32507283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4dc : decode_any 32507283 = Some (OpImm ALU_ADD 11 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4e0 *)
Lemma RF_inflate_x4e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4e0)%Z)) : word) = Some 724954851. Proof. vm_refl. Qed.
Lemma RE_inflate_x4e0 : is_ecall 724954851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4e0 : decode_any 724954851 = Some (Branch BC_LTU 11 19 2748, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4e4 *)
Lemma RF_inflate_x4e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4e4)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x4e4 : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4e4 : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4e8 *)
Lemma RF_inflate_x4e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4e8)%Z)) : word) = Some 625299. Proof. vm_refl. Qed.
Lemma RE_inflate_x4e8 : is_ecall 625299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4e8 : decode_any 625299 = Some (OpImm ALU_ADD 21 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4ec *)
Lemma RF_inflate_x4ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4ec)%Z)) : word) = Some 624531. Proof. vm_refl. Qed.
Lemma RE_inflate_x4ec : is_ecall 624531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4ec : decode_any 624531 = Some (OpImm ALU_ADD 15 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4f0 *)
Lemma RF_inflate_x4f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4f0)%Z)) : word) = Some 757139. Proof. vm_refl. Qed.
Lemma RE_inflate_x4f0 : is_ecall 757139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4f0 : decode_any 757139 = Some (OpImm ALU_ADD 27 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4f4 *)
Lemma RF_inflate_x4f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4f4)%Z)) : word) = Some 854035. Proof. vm_refl. Qed.
Lemma RE_inflate_x4f4 : is_ecall 854035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4f4 : decode_any 854035 = Some (OpImm ALU_ADD 16 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4f8 *)
Lemma RF_inflate_x4f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4f8)%Z)) : word) = Some 889955. Proof. vm_refl. Qed.
Lemma RE_inflate_x4f8 : is_ecall 889955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4f8 : decode_any 889955 = Some (Branch BC_NE 27 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x4fc *)
Lemma RF_inflate_x4fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x4fc)%Z)) : word) = Some 1943015535. Proof. vm_refl. Qed.
Lemma RE_inflate_x4fc : is_ecall 1943015535 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x4fc : decode_any 1943015535 = Some (Jal 0 7996, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x500 *)
Lemma RF_inflate_x500 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x500)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_inflate_x500 : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x500 : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x504 *)
Lemma RF_inflate_x504 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x504)%Z)) : word) = Some 2098835. Proof. vm_refl. Qed.
Lemma RE_inflate_x504 : is_ecall 2098835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x504 : decode_any 2098835 = Some (OpImm ALU_ADD 13 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x508 *)
Lemma RF_inflate_x508 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x508)%Z)) : word) = Some 14021731. Proof. vm_refl. Qed.
Lemma RE_inflate_x508 : is_ecall 14021731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x508 : decode_any 14021731 = Some (Branch BC_GEU 11 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x50c *)
Lemma RF_inflate_x50c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x50c)%Z)) : word) = Some 859840623. Proof. vm_refl. Qed.
Lemma RE_inflate_x50c : is_ecall 859840623 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x50c : decode_any 859840623 = Some (Jal 0 9012, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x510 *)
Lemma RF_inflate_x510 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x510)%Z)) : word) = Some 493075. Proof. vm_refl. Qed.
Lemma RE_inflate_x510 : is_ecall 493075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x510 : decode_any 493075 = Some (OpImm ALU_ADD 12 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x514 *)
Lemma RF_inflate_x514 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x514)%Z)) : word) = Some 1575443. Proof. vm_refl. Qed.
Lemma RE_inflate_x514 : is_ecall 1575443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x514 : decode_any 1575443 = Some (OpImm ALU_ADD 20 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x518 *)
Lemma RF_inflate_x518 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x518)%Z)) : word) = Some 542339. Proof. vm_refl. Qed.
Lemma RE_inflate_x518 : is_ecall 542339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x518 : decode_any 542339 = Some (Load SZ1 false 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x51c *)
Lemma RF_inflate_x51c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x51c)%Z)) : word) = Some 4294806939. Proof. vm_refl. Qed.
Lemma RE_inflate_x51c : is_ecall 4294806939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x51c : decode_any 4294806939 = Some (OpImm32 27 27 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x520 *)
Lemma RF_inflate_x520 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x520)%Z)) : word) = Some 8882067. Proof. vm_refl. Qed.
Lemma RE_inflate_x520 : is_ecall 8882067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x520 : decode_any 8882067 = Some (OpImm ALU_ADD 15 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x524 *)
Lemma RF_inflate_x524 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x524)%Z)) : word) = Some 25168019. Proof. vm_refl. Qed.
Lemma RE_inflate_x524 : is_ecall 25168019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x524 : decode_any 25168019 = Some (OpImm ALU_ADD 17 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x528 *)
Lemma RF_inflate_x528 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x528)%Z)) : word) = Some 13014707. Proof. vm_refl. Qed.
Lemma RE_inflate_x528 : is_ecall 13014707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x528 : decode_any 13014707 = Some (Op ALU_SLL 13 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x52c *)
Lemma RF_inflate_x52c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x52c)%Z)) : word) = Some 26643635. Proof. vm_refl. Qed.
Lemma RE_inflate_x52c : is_ecall 26643635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x52c : decode_any 26643635 = Some (Op ALU_ADD 25 13 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x530 *)
Lemma RF_inflate_x530 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x530)%Z)) : word) = Some 9079451. Proof. vm_refl. Qed.
Lemma RE_inflate_x530 : is_ecall 9079451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x530 : decode_any 9079451 = Some (OpImm32 21 21 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x534 *)
Lemma RF_inflate_x534 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x534)%Z)) : word) = Some 657427. Proof. vm_refl. Qed.
Lemma RE_inflate_x534 : is_ecall 657427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x534 : decode_any 657427 = Some (OpImm ALU_ADD 16 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x538 *)
Lemma RF_inflate_x538 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x538)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x538 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x538 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x53c *)
Lemma RF_inflate_x53c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x53c)%Z)) : word) = Some 4212551395. Proof. vm_refl. Qed.
Lemma RE_inflate_x53c : is_ecall 4212551395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x53c : decode_any 4212551395 = Some (Branch BC_LTU 12 17 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x540 *)
Lemma RF_inflate_x540 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x540)%Z)) : word) = Some 646971503. Proof. vm_refl. Qed.
Lemma RE_inflate_x540 : is_ecall 646971503 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x540 : decode_any 646971503 = Some (Jal 0 2664, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x544 *)
Lemma RF_inflate_x544 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x544)%Z)) : word) = Some 853523. Proof. vm_refl. Qed.
Lemma RE_inflate_x544 : is_ecall 853523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x544 : decode_any 853523 = Some (OpImm ALU_ADD 12 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x548 *)
Lemma RF_inflate_x548 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x548)%Z)) : word) = Some 754963. Proof. vm_refl. Qed.
Lemma RE_inflate_x548 : is_ecall 754963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x548 : decode_any 754963 = Some (OpImm ALU_ADD 10 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x54c *)
Lemma RF_inflate_x54c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x54c)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x54c : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x54c : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x550 *)
Lemma RF_inflate_x550 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x550)%Z)) : word) = Some 9229715. Proof. vm_refl. Qed.
Lemma RE_inflate_x550 : is_ecall 9229715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x550 : decode_any 9229715 = Some (ShiftImm ALU_SRL 11 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x554 *)
Lemma RF_inflate_x554 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x554)%Z)) : word) = Some 67383. Proof. vm_refl. Qed.
Lemma RE_inflate_x554 : is_ecall 67383 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x554 : decode_any 67383 = Some (Lui 14 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x558 *)
Lemma RF_inflate_x558 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x558)%Z)) : word) = Some 26007451. Proof. vm_refl. Qed.
Lemma RE_inflate_x558 : is_ecall 26007451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x558 : decode_any 26007451 = Some (ShiftImm32 ALU_SRL 15 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x55c *)
Lemma RF_inflate_x55c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x55c)%Z)) : word) = Some 4026992403. Proof. vm_refl. Qed.
Lemma RE_inflate_x55c : is_ecall 4026992403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x55c : decode_any 4026992403 = Some (OpImm ALU_ADD 14 14 3840, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x560 *)
Lemma RF_inflate_x560 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x560)%Z)) : word) = Some 15070643. Proof. vm_refl. Qed.
Lemma RE_inflate_x560 : is_ecall 15070643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x560 : decode_any 15070643 = Some (Op ALU_AND 11 11 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x564 *)
Lemma RF_inflate_x564 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x564)%Z)) : word) = Some 16115123. Proof. vm_refl. Qed.
Lemma RE_inflate_x564 : is_ecall 16115123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x564 : decode_any 16115123 = Some (Op ALU_OR 11 11 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x568 *)
Lemma RF_inflate_x568 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x568)%Z)) : word) = Some 15529779. Proof. vm_refl. Qed.
Lemma RE_inflate_x568 : is_ecall 15529779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x568 : decode_any 15529779 = Some (Op ALU_AND 14 25 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x56c *)
Lemma RF_inflate_x56c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x56c)%Z)) : word) = Some 25992339. Proof. vm_refl. Qed.
Lemma RE_inflate_x56c : is_ecall 25992339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x56c : decode_any 25992339 = Some (ShiftImm ALU_SLL 25 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x570 *)
Lemma RF_inflate_x570 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x570)%Z)) : word) = Some 8853267. Proof. vm_refl. Qed.
Lemma RE_inflate_x570 : is_ecall 8853267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x570 : decode_any 8853267 = Some (ShiftImm ALU_SLL 14 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x574 *)
Lemma RF_inflate_x574 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x574)%Z)) : word) = Some 15525683. Proof. vm_refl. Qed.
Lemma RE_inflate_x574 : is_ecall 15525683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x574 : decode_any 15525683 = Some (Op ALU_OR 14 25 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x578 *)
Lemma RF_inflate_x578 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x578)%Z)) : word) = Some 4275079059. Proof. vm_refl. Qed.
Lemma RE_inflate_x578 : is_ecall 4275079059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x578 : decode_any 4275079059 = Some (OpImm ALU_ADD 15 1 4077, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x57c *)
Lemma RF_inflate_x57c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x57c)%Z)) : word) = Some 12019123. Proof. vm_refl. Qed.
Lemma RE_inflate_x57c : is_ecall 12019123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x57c : decode_any 12019123 = Some (Op ALU_OR 11 14 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x580 *)
Lemma RF_inflate_x580 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x580)%Z)) : word) = Some 33920403. Proof. vm_refl. Qed.
Lemma RE_inflate_x580 : is_ecall 33920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x580 : decode_any 33920403 = Some (ShiftImm ALU_SLL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x584 *)
Lemma RF_inflate_x584 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x584)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_x584 : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x584 : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x588 *)
Lemma RF_inflate_x588 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x588)%Z)) : word) = Some 16000035. Proof. vm_refl. Qed.
Lemma RE_inflate_x588 : is_ecall 16000035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x588 : decode_any 16000035 = Some (Store SZ4 8 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x58c *)
Lemma RF_inflate_x58c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x58c)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x58c : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x58c : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x590 *)
Lemma RF_inflate_x590 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x590)%Z)) : word) = Some 112635939. Proof. vm_refl. Qed.
Lemma RE_inflate_x590 : is_ecall 112635939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x590 : decode_any 112635939 = Some (Store SZ8 13 11 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x594 *)
Lemma RF_inflate_x594 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x594)%Z)) : word) = Some 396563. Proof. vm_refl. Qed.
Lemma RE_inflate_x594 : is_ecall 396563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x594 : decode_any 396563 = Some (OpImm ALU_ADD 26 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x598 *)
Lemma RF_inflate_x598 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x598)%Z)) : word) = Some 330643. Proof. vm_refl. Qed.
Lemma RE_inflate_x598 : is_ecall 330643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x598 : decode_any 330643 = Some (OpImm ALU_ADD 23 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x59c *)
Lemma RF_inflate_x59c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x59c)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x59c : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x59c : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5a0 *)
Lemma RF_inflate_x5a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5a0)%Z)) : word) = Some 25437443. Proof. vm_refl. Qed.
Lemma RE_inflate_x5a0 : is_ecall 25437443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5a0 : decode_any 25437443 = Some (Load SZ4 true 10 8 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5a4 *)
Lemma RF_inflate_x5a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5a4)%Z)) : word) = Some 332899. Proof. vm_refl. Qed.
Lemma RE_inflate_x5a4 : is_ecall 332899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5a4 : decode_any 332899 = Some (Branch BC_NE 10 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5a8 *)
Lemma RF_inflate_x5a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5a8)%Z)) : word) = Some 2077233263. Proof. vm_refl. Qed.
Lemma RE_inflate_x5a8 : is_ecall 2077233263 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5a8 : decode_any 2077233263 = Some (Jal 0 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5ac *)
Lemma RF_inflate_x5ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5ac)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_x5ac : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5ac : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5b0 *)
Lemma RF_inflate_x5b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5b0)%Z)) : word) = Some 1427. Proof. vm_refl. Qed.
Lemma RE_inflate_x5b0 : is_ecall 1427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5b0 : decode_any 1427 = Some (OpImm ALU_ADD 11 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5b4 *)
Lemma RF_inflate_x5b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5b4)%Z)) : word) = Some 1555. Proof. vm_refl. Qed.
Lemma RE_inflate_x5b4 : is_ecall 1555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5b4 : decode_any 1555 = Some (OpImm ALU_ADD 12 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5b8 *)
Lemma RF_inflate_x5b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5b8)%Z)) : word) = Some 4234117359. Proof. vm_refl. Qed.
Lemma RE_inflate_x5b8 : is_ecall 4234117359 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5b8 : decode_any 4234117359 = Some (Jal 1 2068420, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5bc *)
Lemma RF_inflate_x5bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5bc)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x5bc : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5bc : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5c0 *)
Lemma RF_inflate_x5c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5c0)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x5c0 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5c0 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5c4 *)
Lemma RF_inflate_x5c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5c4)%Z)) : word) = Some 4276127123. Proof. vm_refl. Qed.
Lemma RE_inflate_x5c4 : is_ecall 4276127123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5c4 : decode_any 4276127123 = Some (OpImm ALU_ADD 11 1 4078, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5c8 *)
Lemma RF_inflate_x5c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5c8)%Z)) : word) = Some 11805731. Proof. vm_refl. Qed.
Lemma RE_inflate_x5c8 : is_ecall 11805731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5c8 : decode_any 11805731 = Some (Store SZ4 8 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5cc *)
Lemma RF_inflate_x5cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5cc)%Z)) : word) = Some 44315683. Proof. vm_refl. Qed.
Lemma RE_inflate_x5cc : is_ecall 44315683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5cc : decode_any 44315683 = Some (Store SZ8 8 10 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5d0 *)
Lemma RF_inflate_x5d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5d0)%Z)) : word) = Some 111751203. Proof. vm_refl. Qed.
Lemma RE_inflate_x5d0 : is_ecall 111751203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5d0 : decode_any 111751203 = Some (Store SZ8 18 10 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5d4 *)
Lemma RF_inflate_x5d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5d4)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x5d4 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5d4 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5d8 *)
Lemma RF_inflate_x5d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5d8)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x5d8 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5d8 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5dc *)
Lemma RF_inflate_x5dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5dc)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x5dc : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5dc : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5e0 *)
Lemma RF_inflate_x5e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5e0)%Z)) : word) = Some 50411267. Proof. vm_refl. Qed.
Lemma RE_inflate_x5e0 : is_ecall 50411267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5e0 : decode_any 50411267 = Some (Load SZ8 true 14 2 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5e4 *)
Lemma RF_inflate_x5e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5e4)%Z)) : word) = Some 13071459. Proof. vm_refl. Qed.
Lemma RE_inflate_x5e4 : is_ecall 13071459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5e4 : decode_any 13071459 = Some (Branch BC_GEU 14 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5e8 *)
Lemma RF_inflate_x5e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5e8)%Z)) : word) = Some 2001735791. Proof. vm_refl. Qed.
Lemma RE_inflate_x5e8 : is_ecall 2001735791 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5e8 : decode_any 2001735791 = Some (Jal 0 8052, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5ec *)
Lemma RF_inflate_x5ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5ec)%Z)) : word) = Some 12854787. Proof. vm_refl. Qed.
Lemma RE_inflate_x5ec : is_ecall 12854787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5ec : decode_any 12854787 = Some (Load SZ4 true 12 8 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5f0 *)
Lemma RF_inflate_x5f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5f0)%Z)) : word) = Some 396899. Proof. vm_refl. Qed.
Lemma RE_inflate_x5f0 : is_ecall 396899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5f0 : decode_any 396899 = Some (Branch BC_EQ 12 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5f4 *)
Lemma RF_inflate_x5f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5f4)%Z)) : word) = Some 7992851. Proof. vm_refl. Qed.
Lemma RE_inflate_x5f4 : is_ecall 7992851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5f4 : decode_any 7992851 = Some (OpImm ALU_AND 12 19 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5f8 *)
Lemma RF_inflate_x5f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5f8)%Z)) : word) = Some 4287232403. Proof. vm_refl. Qed.
Lemma RE_inflate_x5f8 : is_ecall 4287232403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5f8 : decode_any 4287232403 = Some (OpImm ALU_AND 19 19 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x5fc *)
Lemma RF_inflate_x5fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x5fc)%Z)) : word) = Some 13425843. Proof. vm_refl. Qed.
Lemma RE_inflate_x5fc : is_ecall 13425843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x5fc : decode_any 13425843 = Some (Op ALU_SRL 25 25 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x600 *)
Lemma RF_inflate_x600 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x600)%Z)) : word) = Some 4291855891. Proof. vm_refl. Qed.
Lemma RE_inflate_x600 : is_ecall 4291855891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x600 : decode_any 4291855891 = Some (OpImm ALU_ADD 12 1 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x604 *)
Lemma RF_inflate_x604 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x604)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x604 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x604 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x608 *)
Lemma RF_inflate_x608 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x608)%Z)) : word) = Some 3063935087. Proof. vm_refl. Qed.
Lemma RE_inflate_x608 : is_ecall 3063935087 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x608 : decode_any 3063935087 = Some (Jal 0 2095976, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x60c *)
Lemma RF_inflate_x60c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x60c)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x60c : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x60c : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x610 *)
Lemma RF_inflate_x610 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x610)%Z)) : word) = Some 53898851. Proof. vm_refl. Qed.
Lemma RE_inflate_x610 : is_ecall 53898851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x610 : decode_any 53898851 = Some (Branch BC_LTU 12 19 60, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x614 *)
Lemma RF_inflate_x614 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x614)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_x614 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x614 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x618 *)
Lemma RF_inflate_x618 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x618)%Z)) : word) = Some 2102399087. Proof. vm_refl. Qed.
Lemma RE_inflate_x618 : is_ecall 2102399087 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x618 : decode_any 2102399087 = Some (Jal 0 8148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x61c *)
Lemma RF_inflate_x61c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x61c)%Z)) : word) = Some 1901971. Proof. vm_refl. Qed.
Lemma RE_inflate_x61c : is_ecall 1901971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x61c : decode_any 1901971 = Some (OpImm ALU_ADD 11 26 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x620 *)
Lemma RF_inflate_x620 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x620)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x620 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x620 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x624 *)
Lemma RF_inflate_x624 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x624)%Z)) : word) = Some 12973155. Proof. vm_refl. Qed.
Lemma RE_inflate_x624 : is_ecall 12973155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x624 : decode_any 12973155 = Some (Branch BC_GEU 11 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x628 *)
Lemma RF_inflate_x628 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x628)%Z)) : word) = Some 562045039. Proof. vm_refl. Qed.
Lemma RE_inflate_x628 : is_ecall 562045039 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x628 : decode_any 562045039 = Some (Jal 0 8728, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x62c *)
Lemma RF_inflate_x62c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x62c)%Z)) : word) = Some 869891. Proof. vm_refl. Qed.
Lemma RE_inflate_x62c : is_ecall 869891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x62c : decode_any 869891 = Some (Load SZ1 false 12 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x630 *)
Lemma RF_inflate_x630 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x630)%Z)) : word) = Some 20321843. Proof. vm_refl. Qed.
Lemma RE_inflate_x630 : is_ecall 20321843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x630 : decode_any 20321843 = Some (Op ALU_SLL 12 12 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x634 *)
Lemma RF_inflate_x634 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x634)%Z)) : word) = Some 9038227. Proof. vm_refl. Qed.
Lemma RE_inflate_x634 : is_ecall 9038227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x634 : decode_any 9038227 = Some (OpImm ALU_OR 19 19 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x638 *)
Lemma RF_inflate_x638 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x638)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_x638 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x638 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x63c *)
Lemma RF_inflate_x63c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x63c)%Z)) : word) = Some 26610867. Proof. vm_refl. Qed.
Lemma RE_inflate_x63c : is_ecall 26610867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x63c : decode_any 26610867 = Some (Op ALU_ADD 25 12 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x640 *)
Lemma RF_inflate_x640 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x640)%Z)) : word) = Some 363795. Proof. vm_refl. Qed.
Lemma RE_inflate_x640 : is_ecall 363795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x640 : decode_any 363795 = Some (OpImm ALU_ADD 26 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x644 *)
Lemma RF_inflate_x644 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x644)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x644 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x644 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x648 *)
Lemma RF_inflate_x648 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x648)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x648 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x648 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x64c *)
Lemma RF_inflate_x64c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x64c)%Z)) : word) = Some 1898259. Proof. vm_refl. Qed.
Lemma RE_inflate_x64c : is_ecall 1898259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x64c : decode_any 1898259 = Some (OpImm ALU_AND 14 25 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x650 *)
Lemma RF_inflate_x650 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x650)%Z)) : word) = Some 64787987. Proof. vm_refl. Qed.
Lemma RE_inflate_x650 : is_ecall 64787987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x650 : decode_any 64787987 = Some (ShiftImm ALU_SLL 12 25 61, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x654 *)
Lemma RF_inflate_x654 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x654)%Z)) : word) = Some 65426963. Proof. vm_refl. Qed.
Lemma RE_inflate_x654 : is_ecall 65426963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x654 : decode_any 65426963 = Some (ShiftImm ALU_SRL 12 12 62, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x658 *)
Lemma RF_inflate_x658 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x658)%Z)) : word) = Some 1050515. Proof. vm_refl. Qed.
Lemma RE_inflate_x658 : is_ecall 1050515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x658 : decode_any 1050515 = Some (OpImm ALU_ADD 15 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x65c *)
Lemma RF_inflate_x65c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x65c)%Z)) : word) = Some 14951971. Proof. vm_refl. Qed.
Lemma RE_inflate_x65c : is_ecall 14951971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x65c : decode_any 14951971 = Some (Store SZ4 8 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x660 *)
Lemma RF_inflate_x660 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x660)%Z)) : word) = Some 13093475. Proof. vm_refl. Qed.
Lemma RE_inflate_x660 : is_ecall 13093475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x660 : decode_any 13093475 = Some (Branch BC_LT 15 12 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x664 *)
Lemma RF_inflate_x664 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x664)%Z)) : word) = Some 2114329699. Proof. vm_refl. Qed.
Lemma RE_inflate_x664 : is_ecall 2114329699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x664 : decode_any 2114329699 = Some (Branch BC_NE 12 0 2040, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x668 *)
Lemma RF_inflate_x668 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x668)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflate_x668 : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x668 : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x66c *)
Lemma RF_inflate_x66c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x66c)%Z)) : word) = Some 4095084051. Proof. vm_refl. Qed.
Lemma RE_inflate_x66c : is_ecall 4095084051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x66c : decode_any 4095084051 = Some (OpImm ALU_ADD 12 12 3905, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x670 *)
Lemma RF_inflate_x670 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x670)%Z)) : word) = Some 47186031. Proof. vm_refl. Qed.
Lemma RE_inflate_x670 : is_ecall 47186031 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x670 : decode_any 47186031 = Some (Jal 0 2092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x674 *)
Lemma RF_inflate_x674 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x674)%Z)) : word) = Some 2098963. Proof. vm_refl. Qed.
Lemma RE_inflate_x674 : is_ecall 2098963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x674 : decode_any 2098963 = Some (OpImm ALU_ADD 14 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x678 *)
Lemma RF_inflate_x678 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x678)%Z)) : word) = Some 15079651. Proof. vm_refl. Qed.
Lemma RE_inflate_x678 : is_ecall 15079651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x678 : decode_any 15079651 = Some (Branch BC_NE 12 14 2064, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x67c *)
Lemma RF_inflate_x67c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x67c)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflate_x67c : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x67c : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x680 *)
Lemma RF_inflate_x680 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x680)%Z)) : word) = Some 4098229779. Proof. vm_refl. Qed.
Lemma RE_inflate_x680 : is_ecall 4098229779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x680 : decode_any 4098229779 = Some (OpImm ALU_ADD 12 12 3908, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x684 *)
Lemma RF_inflate_x684 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x684)%Z)) : word) = Some 26214511. Proof. vm_refl. Qed.
Lemma RE_inflate_x684 : is_ecall 26214511 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x684 : decode_any 26214511 = Some (Jal 0 2072, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x688 *)
Lemma RF_inflate_x688 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x688)%Z)) : word) = Some 4287232403. Proof. vm_refl. Qed.
Lemma RE_inflate_x688 : is_ecall 4287232403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x688 : decode_any 4287232403 = Some (OpImm ALU_AND 19 19 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x68c *)
Lemma RF_inflate_x68c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x68c)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x68c : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x68c : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x690 *)
Lemma RF_inflate_x690 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x690)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x690 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x690 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x694 *)
Lemma RF_inflate_x694 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x694)%Z)) : word) = Some 51156883. Proof. vm_refl. Qed.
Lemma RE_inflate_x694 : is_ecall 51156883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x694 : decode_any 51156883 = Some (ShiftImm ALU_SLL 15 25 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x698 *)
Lemma RF_inflate_x698 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x698)%Z)) : word) = Some 17618963. Proof. vm_refl. Qed.
Lemma RE_inflate_x698 : is_ecall 17618963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x698 : decode_any 17618963 = Some (ShiftImm ALU_SRL 16 25 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x69c *)
Lemma RF_inflate_x69c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x69c)%Z)) : word) = Some 67767. Proof. vm_refl. Qed.
Lemma RE_inflate_x69c : is_ecall 67767 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x69c : decode_any 67767 = Some (Lui 17 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6a0 *)
Lemma RF_inflate_x6a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6a0)%Z)) : word) = Some 50845587. Proof. vm_refl. Qed.
Lemma RE_inflate_x6a0 : is_ecall 50845587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6a0 : decode_any 50845587 = Some (ShiftImm ALU_SRL 15 15 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6a4 *)
Lemma RF_inflate_x6a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6a4)%Z)) : word) = Some 16271411. Proof. vm_refl. Qed.
Lemma RE_inflate_x6a4 : is_ecall 16271411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6a4 : decode_any 16271411 = Some (Op ALU_XOR 16 16 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6a8 *)
Lemma RF_inflate_x6a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6a8)%Z)) : word) = Some 4294477979. Proof. vm_refl. Qed.
Lemma RE_inflate_x6a8 : is_ecall 4294477979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6a8 : decode_any 4294477979 = Some (OpImm32 17 17 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6ac *)
Lemma RF_inflate_x6ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6ac)%Z)) : word) = Some 1998066787. Proof. vm_refl. Qed.
Lemma RE_inflate_x6ac : is_ecall 1998066787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6ac : decode_any 1998066787 = Some (Branch BC_NE 16 17 1896, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6b0 *)
Lemma RF_inflate_x6b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6b0)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x6b0 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6b0 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6b4 *)
Lemma RF_inflate_x6b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6b4)%Z)) : word) = Some 116663843. Proof. vm_refl. Qed.
Lemma RE_inflate_x6b4 : is_ecall 116663843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6b4 : decode_any 116663843 = Some (Store SZ4 8 15 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6b8 *)
Lemma RF_inflate_x6b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6b8)%Z)) : word) = Some 4279273363. Proof. vm_refl. Qed.
Lemma RE_inflate_x6b8 : is_ecall 4279273363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6b8 : decode_any 4279273363 = Some (OpImm ALU_ADD 15 1 4081, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6bc *)
Lemma RF_inflate_x6bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6bc)%Z)) : word) = Some 6293523. Proof. vm_refl. Qed.
Lemma RE_inflate_x6bc : is_ecall 6293523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6bc : decode_any 6293523 = Some (OpImm ALU_ADD 16 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6c0 *)
Lemma RF_inflate_x6c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6c0)%Z)) : word) = Some 16000035. Proof. vm_refl. Qed.
Lemma RE_inflate_x6c0 : is_ecall 16000035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6c0 : decode_any 16000035 = Some (Store SZ4 8 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6c4 *)
Lemma RF_inflate_x6c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6c4)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x6c4 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6c4 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6c8 *)
Lemma RF_inflate_x6c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6c8)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x6c8 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6c8 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6cc *)
Lemma RF_inflate_x6cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6cc)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x6cc : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6cc : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6d0 *)
Lemma RF_inflate_x6d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6d0)%Z)) : word) = Some 17142883. Proof. vm_refl. Qed.
Lemma RE_inflate_x6d0 : is_ecall 17142883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6d0 : decode_any 17142883 = Some (Branch BC_NE 11 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6d4 *)
Lemma RF_inflate_x6d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6d4)%Z)) : word) = Some 339746927. Proof. vm_refl. Qed.
Lemma RE_inflate_x6d4 : is_ecall 339746927 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6d4 : decode_any 339746927 = Some (Jal 0 8516, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6d8 *)
Lemma RF_inflate_x6d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6d8)%Z)) : word) = Some 4280321555. Proof. vm_refl. Qed.
Lemma RE_inflate_x6d8 : is_ecall 4280321555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6d8 : decode_any 4280321555 = Some (OpImm ALU_ADD 12 1 4082, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6dc *)
Lemma RF_inflate_x6dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6dc)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x6dc : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6dc : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6e0 *)
Lemma RF_inflate_x6e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6e0)%Z)) : word) = Some 113519107. Proof. vm_refl. Qed.
Lemma RE_inflate_x6e0 : is_ecall 113519107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6e0 : decode_any 113519107 = Some (Load SZ4 true 20 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6e4 *)
Lemma RF_inflate_x6e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6e4)%Z)) : word) = Some 168430691. Proof. vm_refl. Qed.
Lemma RE_inflate_x6e4 : is_ecall 168430691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6e4 : decode_any 168430691 = Some (Branch BC_EQ 20 0 184, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6e8 *)
Lemma RF_inflate_x6e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6e8)%Z)) : word) = Some 24800355. Proof. vm_refl. Qed.
Lemma RE_inflate_x6e8 : is_ecall 24800355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6e8 : decode_any 24800355 = Some (Branch BC_LTU 20 23 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6ec *)
Lemma RF_inflate_x6ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6ec)%Z)) : word) = Some 756243. Proof. vm_refl. Qed.
Lemma RE_inflate_x6ec : is_ecall 756243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6ec : decode_any 756243 = Some (OpImm ALU_ADD 20 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6f0 *)
Lemma RF_inflate_x6f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6f0)%Z)) : word) = Some 117519619. Proof. vm_refl. Qed.
Lemma RE_inflate_x6f0 : is_ecall 117519619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6f0 : decode_any 117519619 = Some (Load SZ8 true 10 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6f4 *)
Lemma RF_inflate_x6f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6f4)%Z)) : word) = Some 11270755. Proof. vm_refl. Qed.
Lemma RE_inflate_x6f4 : is_ecall 11270755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6f4 : decode_any 11270755 = Some (Branch BC_GEU 23 10 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6f8 *)
Lemma RF_inflate_x6f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6f8)%Z)) : word) = Some 663139. Proof. vm_refl. Qed.
Lemma RE_inflate_x6f8 : is_ecall 663139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6f8 : decode_any 663139 = Some (Branch BC_NE 20 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x6fc *)
Lemma RF_inflate_x6fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x6fc)%Z)) : word) = Some 1712328815. Proof. vm_refl. Qed.
Lemma RE_inflate_x6fc : is_ecall 1712328815 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x6fc : decode_any 1712328815 = Some (Jal 0 7776, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x700 *)
Lemma RF_inflate_x700 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x700)%Z)) : word) = Some 117519619. Proof. vm_refl. Qed.
Lemma RE_inflate_x700 : is_ecall 117519619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x700 : decode_any 117519619 = Some (Load SZ8 true 10 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x704 *)
Lemma RF_inflate_x704 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x704)%Z)) : word) = Some 4272581347. Proof. vm_refl. Qed.
Lemma RE_inflate_x704 : is_ecall 4272581347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x704 : decode_any 4272581347 = Some (Branch BC_LTU 20 10 8180, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x708 *)
Lemma RF_inflate_x708 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x708)%Z)) : word) = Some 330259. Proof. vm_refl. Qed.
Lemma RE_inflate_x708 : is_ecall 330259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x708 : decode_any 330259 = Some (OpImm ALU_ADD 20 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x70c *)
Lemma RF_inflate_x70c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x70c)%Z)) : word) = Some 332899. Proof. vm_refl. Qed.
Lemma RE_inflate_x70c : is_ecall 332899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x70c : decode_any 332899 = Some (Branch BC_NE 10 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x710 *)
Lemma RF_inflate_x710 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x710)%Z)) : word) = Some 1691357295. Proof. vm_refl. Qed.
Lemma RE_inflate_x710 : is_ecall 1691357295 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x710 : decode_any 1691357295 = Some (Jal 0 7756, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x714 *)
Lemma RF_inflate_x714 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x714)%Z)) : word) = Some 34215187. Proof. vm_refl. Qed.
Lemma RE_inflate_x714 : is_ecall 34215187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x714 : decode_any 34215187 = Some (ShiftImm ALU_SLL 10 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x718 *)
Lemma RF_inflate_x718 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x718)%Z)) : word) = Some 33906067. Proof. vm_refl. Qed.
Lemma RE_inflate_x718 : is_ecall 33906067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x718 : decode_any 33906067 = Some (ShiftImm ALU_SRL 27 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x71c *)
Lemma RF_inflate_x71c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x71c)%Z)) : word) = Some 296211. Proof. vm_refl. Qed.
Lemma RE_inflate_x71c : is_ecall 296211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x71c : decode_any 296211 = Some (OpImm ALU_ADD 10 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x720 *)
Lemma RF_inflate_x720 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x720)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x720 : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x720 : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x724 *)
Lemma RF_inflate_x724 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x724)%Z)) : word) = Some 886291. Proof. vm_refl. Qed.
Lemma RE_inflate_x724 : is_ecall 886291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x724 : decode_any 886291 = Some (OpImm ALU_ADD 12 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x728 *)
Lemma RF_inflate_x728 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x728)%Z)) : word) = Some 2014376175. Proof. vm_refl. Qed.
Lemma RE_inflate_x728 : is_ecall 2014376175 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x728 : decode_any 2014376175 = Some (Jal 1 65408, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x72c *)
Lemma RF_inflate_x72c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x72c)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x72c : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x72c : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x730 *)
Lemma RF_inflate_x730 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x730)%Z)) : word) = Some 29164979. Proof. vm_refl. Qed.
Lemma RE_inflate_x730 : is_ecall 29164979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x730 : decode_any 29164979 = Some (Op ALU_ADD 11 26 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x734 *)
Lemma RF_inflate_x734 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x734)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x734 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x734 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x738 *)
Lemma RF_inflate_x738 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x738)%Z)) : word) = Some 27653219. Proof. vm_refl. Qed.
Lemma RE_inflate_x738 : is_ecall 27653219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x738 : decode_any 27653219 = Some (Branch BC_GEU 11 26 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x73c *)
Lemma RF_inflate_x73c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x73c)%Z)) : word) = Some 272638063. Proof. vm_refl. Qed.
Lemma RE_inflate_x73c : is_ecall 272638063 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x73c : decode_any 272638063 = Some (Jal 0 8452, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x740 *)
Lemma RF_inflate_x740 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x740)%Z)) : word) = Some 857187. Proof. vm_refl. Qed.
Lemma RE_inflate_x740 : is_ecall 857187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x740 : decode_any 857187 = Some (Branch BC_NE 26 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x744 *)
Lemma RF_inflate_x744 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x744)%Z)) : word) = Some 264249455. Proof. vm_refl. Qed.
Lemma RE_inflate_x744 : is_ecall 264249455 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x744 : decode_any 264249455 = Some (Jal 0 8444, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x748 *)
Lemma RF_inflate_x748 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x748)%Z)) : word) = Some 365667. Proof. vm_refl. Qed.
Lemma RE_inflate_x748 : is_ecall 365667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x748 : decode_any 365667 = Some (Branch BC_NE 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x74c *)
Lemma RF_inflate_x74c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x74c)%Z)) : word) = Some 255860847. Proof. vm_refl. Qed.
Lemma RE_inflate_x74c : is_ecall 255860847 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x74c : decode_any 255860847 = Some (Jal 0 8436, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x750 *)
Lemma RF_inflate_x750 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x750)%Z)) : word) = Some 10325427. Proof. vm_refl. Qed.
Lemma RE_inflate_x750 : is_ecall 10325427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x750 : decode_any 10325427 = Some (Op ALU_ADD 27 27 9, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x754 *)
Lemma RF_inflate_x754 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x754)%Z)) : word) = Some 10351715. Proof. vm_refl. Qed.
Lemma RE_inflate_x754 : is_ecall 10351715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x754 : decode_any 10351715 = Some (Branch BC_GEU 27 9 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x758 *)
Lemma RF_inflate_x758 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x758)%Z)) : word) = Some 243277935. Proof. vm_refl. Qed.
Lemma RE_inflate_x758 : is_ecall 243277935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x758 : decode_any 243277935 = Some (Jal 0 8424, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x75c *)
Lemma RF_inflate_x75c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x75c)%Z)) : word) = Some 300131. Proof. vm_refl. Qed.
Lemma RE_inflate_x75c : is_ecall 300131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x75c : decode_any 300131 = Some (Branch BC_NE 9 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x760 *)
Lemma RF_inflate_x760 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x760)%Z)) : word) = Some 234889327. Proof. vm_refl. Qed.
Lemma RE_inflate_x760 : is_ecall 234889327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x760 : decode_any 234889327 = Some (Jal 0 8416, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x764 *)
Lemma RF_inflate_x764 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x764)%Z)) : word) = Some 889955. Proof. vm_refl. Qed.
Lemma RE_inflate_x764 : is_ecall 889955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x764 : decode_any 889955 = Some (Branch BC_NE 27 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x768 *)
Lemma RF_inflate_x768 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x768)%Z)) : word) = Some 226500719. Proof. vm_refl. Qed.
Lemma RE_inflate_x768 : is_ecall 226500719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x768 : decode_any 226500719 = Some (Jal 0 8408, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x76c *)
Lemma RF_inflate_x76c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x76c)%Z)) : word) = Some 113518083. Proof. vm_refl. Qed.
Lemma RE_inflate_x76c : is_ecall 113518083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x76c : decode_any 113518083 = Some (Load SZ4 true 12 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x770 *)
Lemma RF_inflate_x770 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x770)%Z)) : word) = Some 1095470011. Proof. vm_refl. Qed.
Lemma RE_inflate_x770 : is_ecall 1095470011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x770 : decode_any 1095470011 = Some (Op32 ALU_SUB 23 23 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x774 *)
Lemma RF_inflate_x774 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x774)%Z)) : word) = Some 117520003. Proof. vm_refl. Qed.
Lemma RE_inflate_x774 : is_ecall 117520003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x774 : decode_any 117520003 = Some (Load SZ8 true 13 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x778 *)
Lemma RF_inflate_x778 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x778)%Z)) : word) = Some 1095141051. Proof. vm_refl. Qed.
Lemma RE_inflate_x778 : is_ecall 1095141051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x778 : decode_any 1095141051 = Some (Op32 ALU_SUB 13 13 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x77c *)
Lemma RF_inflate_x77c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x77c)%Z)) : word) = Some 114374691. Proof. vm_refl. Qed.
Lemma RE_inflate_x77c : is_ecall 114374691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x77c : decode_any 114374691 = Some (Store SZ8 2 13 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x780 *)
Lemma RF_inflate_x780 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x780)%Z)) : word) = Some 1095108155. Proof. vm_refl. Qed.
Lemma RE_inflate_x780 : is_ecall 1095108155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x780 : decode_any 1095108155 = Some (Op32 ALU_SUB 12 12 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x784 *)
Lemma RF_inflate_x784 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x784)%Z)) : word) = Some 113518115. Proof. vm_refl. Qed.
Lemma RE_inflate_x784 : is_ecall 113518115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x784 : decode_any 113518115 = Some (Store SZ4 8 12 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x788 *)
Lemma RF_inflate_x788 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x788)%Z)) : word) = Some 363795. Proof. vm_refl. Qed.
Lemma RE_inflate_x788 : is_ecall 363795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x788 : decode_any 363795 = Some (OpImm ALU_ADD 26 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x78c *)
Lemma RF_inflate_x78c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x78c)%Z)) : word) = Some 885907. Proof. vm_refl. Qed.
Lemma RE_inflate_x78c : is_ecall 885907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x78c : decode_any 885907 = Some (OpImm ALU_ADD 9 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x790 *)
Lemma RF_inflate_x790 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x790)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x790 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x790 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x794 *)
Lemma RF_inflate_x794 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x794)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x794 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x794 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x798 *)
Lemma RF_inflate_x798 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x798)%Z)) : word) = Some 2644504687. Proof. vm_refl. Qed.
Lemma RE_inflate_x798 : is_ecall 2644504687 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x798 : decode_any 2644504687 = Some (Jal 0 2095576, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x79c *)
Lemma RF_inflate_x79c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x79c)%Z)) : word) = Some 4276127251. Proof. vm_refl. Qed.
Lemma RE_inflate_x79c : is_ecall 4276127251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x79c : decode_any 4276127251 = Some (OpImm ALU_ADD 12 1 4078, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7a0 *)
Lemma RF_inflate_x7a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7a0)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x7a0 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7a0 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7a4 *)
Lemma RF_inflate_x7a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7a4)%Z)) : word) = Some 2631921775. Proof. vm_refl. Qed.
Lemma RE_inflate_x7a4 : is_ecall 2631921775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7a4 : decode_any 2631921775 = Some (Jal 0 2095564, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7a8 *)
Lemma RF_inflate_x7a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7a8)%Z)) : word) = Some 855443. Proof. vm_refl. Qed.
Lemma RE_inflate_x7a8 : is_ecall 855443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7a8 : decode_any 855443 = Some (OpImm ALU_ADD 27 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7ac *)
Lemma RF_inflate_x7ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7ac)%Z)) : word) = Some 756243. Proof. vm_refl. Qed.
Lemma RE_inflate_x7ac : is_ecall 756243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7ac : decode_any 756243 = Some (OpImm ALU_ADD 20 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7b0 *)
Lemma RF_inflate_x7b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7b0)%Z)) : word) = Some 624147. Proof. vm_refl. Qed.
Lemma RE_inflate_x7b0 : is_ecall 624147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7b0 : decode_any 624147 = Some (OpImm ALU_ADD 12 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7b4 *)
Lemma RF_inflate_x7b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7b4)%Z)) : word) = Some 268236563. Proof. vm_refl. Qed.
Lemma RE_inflate_x7b4 : is_ecall 268236563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7b4 : decode_any 268236563 = Some (OpImm ALU_AND 14 25 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7b8 *)
Lemma RF_inflate_x7b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7b8)%Z)) : word) = Some 8390547. Proof. vm_refl. Qed.
Lemma RE_inflate_x7b8 : is_ecall 8390547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7b8 : decode_any 8390547 = Some (OpImm ALU_ADD 15 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7bc *)
Lemma RF_inflate_x7bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7bc)%Z)) : word) = Some 26488355. Proof. vm_refl. Qed.
Lemma RE_inflate_x7bc : is_ecall 26488355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7bc : decode_any 26488355 = Some (Store SZ4 8 25 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7c0 *)
Lemma RF_inflate_x7c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7c0)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x7c0 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7c0 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7c4 *)
Lemma RF_inflate_x7c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7c4)%Z)) : word) = Some 1693916771. Proof. vm_refl. Qed.
Lemma RE_inflate_x7c4 : is_ecall 1693916771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7c4 : decode_any 1693916771 = Some (Branch BC_NE 14 15 1628, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7c8 *)
Lemma RF_inflate_x7c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7c8)%Z)) : word) = Some 59191. Proof. vm_refl. Qed.
Lemma RE_inflate_x7c8 : is_ecall 59191 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7c8 : decode_any 59191 = Some (Lui 14 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7cc *)
Lemma RF_inflate_x7cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7cc)%Z)) : word) = Some 15529779. Proof. vm_refl. Qed.
Lemma RE_inflate_x7cc : is_ecall 15529779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7cc : decode_any 15529779 = Some (Op ALU_AND 14 25 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7d0 *)
Lemma RF_inflate_x7d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7d0)%Z)) : word) = Some 369559779. Proof. vm_refl. Qed.
Lemma RE_inflate_x7d0 : is_ecall 369559779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7d0 : decode_any 369559779 = Some (Branch BC_EQ 14 0 2416, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7d4 *)
Lemma RF_inflate_x7d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7d4)%Z)) : word) = Some 4294895383. Proof. vm_refl. Qed.
Lemma RE_inflate_x7d4 : is_ecall 4294895383 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7d4 : decode_any 4294895383 = Some (Auipc 14 1048558, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7d8 *)
Lemma RF_inflate_x7d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7d8)%Z)) : word) = Some 2497120019. Proof. vm_refl. Qed.
Lemma RE_inflate_x7d8 : is_ecall 2497120019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7d8 : decode_any 2497120019 = Some (OpImm ALU_ADD 14 14 2381, 4%Z). Proof. vm_refl. Qed.
End FXG.
