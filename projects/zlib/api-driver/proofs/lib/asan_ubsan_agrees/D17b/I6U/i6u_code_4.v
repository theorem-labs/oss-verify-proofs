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
   Style i6u (chunk 4 of 5): RF_<n> : fetch_word R_segs (w64 PC) = Some WORD; RE_<n> : is_ecall WORD = ..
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

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.I6U Require Import i6u_code_0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Ltac vm_refl :=
  lazymatch goal with
  | |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true)
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* inflate_fast+0x30c *)
Lemma RF_inflate_fast_x30c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x30c)%Z)) : word) = Some 16970643. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x30c : is_ecall 16970643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x30c : decode_any 16970643 = Some (OpImm ALU_AND 7 5 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x310 *)
Lemma RF_inflate_fast_x310 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x310)%Z)) : word) = Some 1080526779. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x310 : is_ecall 1080526779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x310 : decode_any 1080526779 = Some (Op32 ALU_SUB 15 15 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x314 *)
Lemma RF_inflate_fast_x314 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x314)%Z)) : word) = Some 67343459. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x314 : is_ecall 67343459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x314 : decode_any 67343459 = Some (Branch BC_NE 7 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x318 *)
Lemma RF_inflate_fast_x318 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x318)%Z)) : word) = Some 67302163. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x318 : is_ecall 67302163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x318 : decode_any 67302163 = Some (OpImm ALU_AND 6 5 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x31c *)
Lemma RF_inflate_fast_x31c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x31c)%Z)) : word) = Some 1107498083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x31c : is_ecall 1107498083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x31c : decode_any 1107498083 = Some (Branch BC_NE 6 0 1064, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x320 *)
Lemma RF_inflate_fast_x320 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x320)%Z)) : word) = Some 2545283. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x320 : is_ecall 2545283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x320 : decode_any 2545283 = Some (Load SZ2 false 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x324 *)
Lemma RF_inflate_fast_x324 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x324)%Z)) : word) = Some 2528915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x324 : is_ecall 2528915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x324 : decode_any 2528915 = Some (ShiftImm ALU_SLL 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x328 *)
Lemma RF_inflate_fast_x328 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x328)%Z)) : word) = Some 1255990371. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x328 : is_ecall 1255990371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x328 : decode_any 1255990371 = Some (Branch BC_LTU 25 13 1192, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x32c *)
Lemma RF_inflate_fast_x32c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x32c)%Z)) : word) = Some 1247339107. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x32c : is_ecall 1247339107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x32c : decode_any 1247339107 = Some (Branch BC_LTU 17 5 1188, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x330 *)
Lemma RF_inflate_fast_x330 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x330)%Z)) : word) = Some 14649011. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x330 : is_ecall 14649011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x330 : decode_any 14649011 = Some (Op ALU_ADD 13 31 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x334 *)
Lemma RF_inflate_fast_x334 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x334)%Z)) : word) = Some 5509819. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x334 : is_ecall 5509819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x334 : decode_any 5509819 = Some (Op32 ALU_SLL 5 8 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x338 *)
Lemma RF_inflate_fast_x338 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x338)%Z)) : word) = Some 4294099603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x338 : is_ecall 4294099603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x338 : decode_any 4294099603 = Some (OpImm ALU_XOR 5 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x33c *)
Lemma RF_inflate_fast_x33c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x33c)%Z)) : word) = Some 5730995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x33c : is_ecall 5730995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x33c : decode_any 5730995 = Some (Op ALU_AND 5 14 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x340 *)
Lemma RF_inflate_fast_x340 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x340)%Z)) : word) = Some 2265747. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x340 : is_ecall 2265747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x340 : decode_any 2265747 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x344 *)
Lemma RF_inflate_fast_x344 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x344)%Z)) : word) = Some 4294361875. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x344 : is_ecall 4294361875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x344 : decode_any 4294361875 = Some (OpImm ALU_XOR 6 13 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x348 *)
Lemma RF_inflate_fast_x348 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x348)%Z)) : word) = Some 1213424739. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x348 : is_ecall 1213424739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x348 : decode_any 1213424739 = Some (Branch BC_LTU 6 5 1160, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x34c *)
Lemma RF_inflate_fast_x34c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x34c)%Z)) : word) = Some 5670579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x34c : is_ecall 5670579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x34c : decode_any 5670579 = Some (Op ALU_ADD 13 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x350 *)
Lemma RF_inflate_fast_x350 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x350)%Z)) : word) = Some 1503891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x350 : is_ecall 1503891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x350 : decode_any 1503891 = Some (OpImm ALU_AND 5 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x354 *)
Lemma RF_inflate_fast_x354 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x354)%Z)) : word) = Some 4194469091. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x354 : is_ecall 4194469091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x354 : decode_any 4194469091 = Some (Branch BC_EQ 5 0 8104, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x358 *)
Lemma RF_inflate_fast_x358 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x358)%Z)) : word) = Some 1199571055. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x358 : is_ecall 1199571055 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x358 : decode_any 1199571055 = Some (Jal 0 1144, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x35c *)
Lemma RF_inflate_fast_x35c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x35c)%Z)) : word) = Some 2546563. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x35c : is_ecall 2546563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x35c : decode_any 2546563 = Some (Load SZ2 false 23 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x360 *)
Lemma RF_inflate_fast_x360 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x360)%Z)) : word) = Some 15922835. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x360 : is_ecall 15922835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x360 : decode_any 15922835 = Some (OpImm ALU_AND 13 5 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x364 *)
Lemma RF_inflate_fast_x364 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x364)%Z)) : word) = Some 81261155. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x364 : is_ecall 81261155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x364 : decode_any 81261155 = Some (Branch BC_GEU 15 13 68, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x368 *)
Lemma RF_inflate_fast_x368 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x368)%Z)) : word) = Some 1573523. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x368 : is_ecall 1573523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x368 : decode_any 1573523 = Some (OpImm ALU_ADD 5 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x36c *)
Lemma RF_inflate_fast_x36c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x36c)%Z)) : word) = Some 1193468515. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x36c : is_ecall 1193468515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x36c : decode_any 1193468515 = Some (Branch BC_LTU 5 18 1124, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x370 *)
Lemma RF_inflate_fast_x370 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x370)%Z)) : word) = Some 541443. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x370 : is_ecall 541443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x370 : decode_any 541443 = Some (Load SZ1 false 6 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x374 *)
Lemma RF_inflate_fast_x374 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x374)%Z)) : word) = Some 15930291. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x374 : is_ecall 15930291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x374 : decode_any 15930291 = Some (Op ALU_SLL 7 6 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x378 *)
Lemma RF_inflate_fast_x378 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x378)%Z)) : word) = Some 8880923. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x378 : is_ecall 8880923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x378 : decode_any 8880923 = Some (OpImm32 6 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x37c *)
Lemma RF_inflate_fast_x37c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x37c)%Z)) : word) = Some 14911283. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x37c : is_ecall 14911283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x37c : decode_any 14911283 = Some (Op ALU_ADD 14 7 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x380 *)
Lemma RF_inflate_fast_x380 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x380)%Z)) : word) = Some 47411299. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x380 : is_ecall 47411299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x380 : decode_any 47411299 = Some (Branch BC_GEU 6 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x384 *)
Lemma RF_inflate_fast_x384 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x384)%Z)) : word) = Some 1149404771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x384 : is_ecall 1149404771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x384 : decode_any 1149404771 = Some (Branch BC_EQ 5 8 1100, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x388 *)
Lemma RF_inflate_fast_x388 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x388)%Z)) : word) = Some 1589891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x388 : is_ecall 1589891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x388 : decode_any 1589891 = Some (Load SZ1 false 5 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x38c *)
Lemma RF_inflate_fast_x38c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x38c)%Z)) : word) = Some 2623507. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x38c : is_ecall 2623507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x38c : decode_any 2623507 = Some (OpImm ALU_ADD 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x390 *)
Lemma RF_inflate_fast_x390 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x390)%Z)) : word) = Some 6460083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x390 : is_ecall 6460083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x390 : decode_any 6460083 = Some (Op ALU_SLL 5 5 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x394 *)
Lemma RF_inflate_fast_x394 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x394)%Z)) : word) = Some 14845747. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x394 : is_ecall 14845747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x394 : decode_any 14845747 = Some (Op ALU_ADD 14 5 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x398 *)
Lemma RF_inflate_fast_x398 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x398)%Z)) : word) = Some 17270675. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x398 : is_ecall 17270675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x398 : decode_any 17270675 = Some (OpImm ALU_ADD 15 15 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x39c *)
Lemma RF_inflate_fast_x39c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x39c)%Z)) : word) = Some 12583023. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x39c : is_ecall 12583023 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x39c : decode_any 12583023 = Some (Jal 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3a0 *)
Lemma RF_inflate_fast_x3a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3a0)%Z)) : word) = Some 198547. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3a0 : is_ecall 198547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3a0 : decode_any 198547 = Some (OpImm ALU_ADD 15 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3a4 *)
Lemma RF_inflate_fast_x3a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3a4)%Z)) : word) = Some 165907. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3a4 : is_ecall 165907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3a4 : decode_any 165907 = Some (OpImm ALU_ADD 16 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3a8 *)
Lemma RF_inflate_fast_x3a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3a8)%Z)) : word) = Some 33633027. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3a8 : is_ecall 33633027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3a8 : decode_any 33633027 = Some (Load SZ8 true 6 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3ac *)
Lemma RF_inflate_fast_x3ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3ac)%Z)) : word) = Some 13898427. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3ac : is_ecall 13898427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3ac : decode_any 13898427 = Some (Op32 ALU_SLL 5 8 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3b0 *)
Lemma RF_inflate_fast_x3b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3b0)%Z)) : word) = Some 4294099603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3b0 : is_ecall 4294099603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3b0 : decode_any 4294099603 = Some (OpImm ALU_XOR 5 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3b4 *)
Lemma RF_inflate_fast_x3b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3b4)%Z)) : word) = Some 5730995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3b4 : is_ecall 5730995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3b4 : decode_any 5730995 = Some (Op ALU_AND 5 14 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3b8 *)
Lemma RF_inflate_fast_x3b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3b8)%Z)) : word) = Some 14112563. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3b8 : is_ecall 14112563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3b8 : decode_any 14112563 = Some (Op ALU_SRL 14 14 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3bc *)
Lemma RF_inflate_fast_x3bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3bc)%Z)) : word) = Some 24284083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3bc : is_ecall 24284083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3bc : decode_any 24284083 = Some (Op ALU_ADD 23 5 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3c0 *)
Lemma RF_inflate_fast_x3c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3c0)%Z)) : word) = Some 1080754875. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3c0 : is_ecall 1080754875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3c0 : decode_any 1080754875 = Some (Op32 ALU_SUB 5 22 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3c4 *)
Lemma RF_inflate_fast_x3c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3c4)%Z)) : word) = Some 1087866811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3c4 : is_ecall 1087866811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3c4 : decode_any 1087866811 = Some (Op32 ALU_SUB 15 15 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3c8 *)
Lemma RF_inflate_fast_x3c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3c8)%Z)) : word) = Some 259192419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3c8 : is_ecall 259192419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3c8 : decode_any 259192419 = Some (Branch BC_GEU 5 23 236, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3cc *)
Lemma RF_inflate_fast_x3cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3cc)%Z)) : word) = Some 1080755891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3cc : is_ecall 1080755891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3cc : decode_any 1080755891 = Some (Op ALU_SUB 13 22 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3d0 *)
Lemma RF_inflate_fast_x3d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3d0)%Z)) : word) = Some 1088127675. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3d0 : is_ecall 1088127675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3d0 : decode_any 1088127675 = Some (Op32 ALU_SUB 5 23 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3d4 *)
Lemma RF_inflate_fast_x3d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3d4)%Z)) : word) = Some 25245315. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3d4 : is_ecall 25245315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3d4 : decode_any 25245315 = Some (Load SZ8 true 13 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3d8 *)
Lemma RF_inflate_fast_x3d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3d8)%Z)) : word) = Some 5699683. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3d8 : is_ecall 5699683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3d8 : decode_any 5699683 = Some (Branch BC_GEU 13 5 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3dc *)
Lemma RF_inflate_fast_x3dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3dc)%Z)) : word) = Some 16856707. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3dc : is_ecall 16856707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3dc : decode_any 16856707 = Some (Load SZ8 true 13 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3e0 *)
Lemma RF_inflate_fast_x3e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3e0)%Z)) : word) = Some 435843. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3e0 : is_ecall 435843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3e0 : decode_any 435843 = Some (Load SZ4 true 13 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3e4 *)
Lemma RF_inflate_fast_x3e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3e4)%Z)) : word) = Some 1174835811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3e4 : is_ecall 1174835811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3e4 : decode_any 1174835811 = Some (Branch BC_NE 13 0 1124, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3e8 *)
Lemma RF_inflate_fast_x3e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3e8)%Z)) : word) = Some 403571299. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3e8 : is_ecall 403571299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3e8 : decode_any 403571299 = Some (Branch BC_EQ 28 0 388, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3ec *)
Lemma RF_inflate_fast_x3ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3ec)%Z)) : word) = Some 509507683. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3ec : is_ecall 509507683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3ec : decode_any 509507683 = Some (Branch BC_GEU 28 5 496, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3f0 *)
Lemma RF_inflate_fast_x3f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3f0)%Z)) : word) = Some 79491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3f0 : is_ecall 79491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3f0 : decode_any 79491 = Some (Load SZ8 true 13 2 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3f4 *)
Lemma RF_inflate_fast_x3f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3f4)%Z)) : word) = Some 1079412411. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3f4 : is_ecall 1079412411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3f4 : decode_any 1079412411 = Some (Op32 ALU_SUB 13 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3f8 *)
Lemma RF_inflate_fast_x3f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3f8)%Z)) : word) = Some 33986195. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3f8 : is_ecall 33986195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3f8 : decode_any 33986195 = Some (ShiftImm ALU_SLL 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3fc *)
Lemma RF_inflate_fast_x3fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3fc)%Z)) : word) = Some 34002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3fc : is_ecall 34002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3fc : decode_any 34002579 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x400 *)
Lemma RF_inflate_fast_x400 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x400)%Z)) : word) = Some 42021635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x400 : is_ecall 42021635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x400 : decode_any 42021635 = Some (Load SZ8 true 6 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x404 *)
Lemma RF_inflate_fast_x404 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x404)%Z)) : word) = Some 13831859. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x404 : is_ecall 13831859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x404 : decode_any 13831859 = Some (Op ALU_ADD 29 6 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x408 *)
Lemma RF_inflate_fast_x408 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x408)%Z)) : word) = Some 1013900387. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x408 : is_ecall 1013900387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x408 : decode_any 1013900387 = Some (Branch BC_LTU 29 6 968, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x40c *)
Lemma RF_inflate_fast_x40c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x40c)%Z)) : word) = Some 42022531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x40c : is_ecall 42022531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x40c : decode_any 42022531 = Some (Load SZ8 true 13 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x410 *)
Lemma RF_inflate_fast_x410 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x410)%Z)) : word) = Some 13645491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x410 : is_ecall 13645491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x410 : decode_any 13645491 = Some (Op ALU_SLTU 13 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x414 *)
Lemma RF_inflate_fast_x414 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x414)%Z)) : word) = Some 2011923. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x414 : is_ecall 2011923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x414 : decode_any 2011923 = Some (OpImm ALU_SLTU 6 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x418 *)
Lemma RF_inflate_fast_x418 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x418)%Z)) : word) = Some 6735539. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x418 : is_ecall 6735539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x418 : decode_any 6735539 = Some (Op ALU_XOR 13 13 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x41c *)
Lemma RF_inflate_fast_x41c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x41c)%Z)) : word) = Some 973507171. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x41c : is_ecall 973507171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x41c : decode_any 973507171 = Some (Branch BC_EQ 13 0 948, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x420 *)
Lemma RF_inflate_fast_x420 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x420)%Z)) : word) = Some 1103265979. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x420 : is_ecall 1103265979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x420 : decode_any 1103265979 = Some (Op32 ALU_SUB 1 5 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x424 *)
Lemma RF_inflate_fast_x424 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x424)%Z)) : word) = Some 598800995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x424 : is_ecall 598800995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x424 : decode_any 598800995 = Some (Branch BC_GEU 1 27 564, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x428 *)
Lemma RF_inflate_fast_x428 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x428)%Z)) : word) = Some 1075678651. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x428 : is_ecall 1075678651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x428 : decode_any 1075678651 = Some (Op32 ALU_SUB 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x42c *)
Lemma RF_inflate_fast_x42c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x42c)%Z)) : word) = Some 1770131. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x42c : is_ecall 1770131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x42c : decode_any 1770131 = Some (OpImm ALU_ADD 5 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x430 *)
Lemma RF_inflate_fast_x430 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x430)%Z)) : word) = Some 721811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x430 : is_ecall 721811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x430 : decode_any 721811 = Some (OpImm ALU_ADD 7 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x434 *)
Lemma RF_inflate_fast_x434 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x434)%Z)) : word) = Some 951059. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x434 : is_ecall 951059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x434 : decode_any 951059 = Some (OpImm ALU_ADD 6 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x438 *)
Lemma RF_inflate_fast_x438 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x438)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x438 : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x438 : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x43c *)
Lemma RF_inflate_fast_x43c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x43c)%Z)) : word) = Some 959375971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x43c : is_ecall 959375971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x43c : decode_any 959375971 = Some (Branch BC_LTU 29 18 916, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x440 *)
Lemma RF_inflate_fast_x440 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x440)%Z)) : word) = Some 1278867. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x440 : is_ecall 1278867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x440 : decode_any 1278867 = Some (OpImm ALU_ADD 7 7 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x444 *)
Lemma RF_inflate_fast_x444 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x444)%Z)) : word) = Some 958654051. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x444 : is_ecall 958654051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x444 : decode_any 958654051 = Some (Branch BC_LTU 7 18 908, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x448 *)
Lemma RF_inflate_fast_x448 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x448)%Z)) : word) = Some 165011. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x448 : is_ecall 165011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x448 : decode_any 165011 = Some (OpImm ALU_ADD 9 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x44c *)
Lemma RF_inflate_fast_x44c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x44c)%Z)) : word) = Some 213635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x44c : is_ecall 213635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x44c : decode_any 213635 = Some (Load SZ1 false 5 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x450 *)
Lemma RF_inflate_fast_x450 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x450)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x450 : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x450 : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x454 *)
Lemma RF_inflate_fast_x454 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x454)%Z)) : word) = Some 1771155. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x454 : is_ecall 1771155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x454 : decode_any 1771155 = Some (OpImm ALU_ADD 13 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x458 *)
Lemma RF_inflate_fast_x458 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x458)%Z)) : word) = Some 4293951643. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x458 : is_ecall 4293951643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x458 : decode_any 4293951643 = Some (OpImm32 1 1 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x45c *)
Lemma RF_inflate_fast_x45c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x45c)%Z)) : word) = Some 5963811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x45c : is_ecall 5963811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x45c : decode_any 5963811 = Some (Store SZ1 22 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x460 *)
Lemma RF_inflate_fast_x460 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x460)%Z)) : word) = Some 1344147. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x460 : is_ecall 1344147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x460 : decode_any 1344147 = Some (OpImm ALU_ADD 5 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x464 *)
Lemma RF_inflate_fast_x464 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x464)%Z)) : word) = Some 428819. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x464 : is_ecall 428819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x464 : decode_any 428819 = Some (OpImm ALU_ADD 22 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x468 *)
Lemma RF_inflate_fast_x468 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x468)%Z)) : word) = Some 4227897571. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x468 : is_ecall 4227897571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x468 : decode_any 4227897571 = Some (Branch BC_NE 1 0 8144, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x46c *)
Lemma RF_inflate_fast_x46c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x46c)%Z)) : word) = Some 733902947. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x46c : is_ecall 733902947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x46c : decode_any 733902947 = Some (Branch BC_GEU 28 27 688, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x470 *)
Lemma RF_inflate_fast_x470 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x470)%Z)) : word) = Some 1103990203. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x470 : is_ecall 1103990203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x470 : decode_any 1103990203 = Some (Op32 ALU_SUB 27 27 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x474 *)
Lemma RF_inflate_fast_x474 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x474)%Z)) : word) = Some 42021507. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x474 : is_ecall 42021507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x474 : decode_any 42021507 = Some (Load SZ8 true 5 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x478 *)
Lemma RF_inflate_fast_x478 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x478)%Z)) : word) = Some 164755. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x478 : is_ecall 164755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x478 : decode_any 164755 = Some (OpImm ALU_ADD 7 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x47c *)
Lemma RF_inflate_fast_x47c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x47c)%Z)) : word) = Some 921235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x47c : is_ecall 921235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x47c : decode_any 921235 = Some (OpImm ALU_ADD 29 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x480 *)
Lemma RF_inflate_fast_x480 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x480)%Z)) : word) = Some 1278867. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x480 : is_ecall 1278867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x480 : decode_any 1278867 = Some (OpImm ALU_ADD 7 7 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x484 *)
Lemma RF_inflate_fast_x484 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x484)%Z)) : word) = Some 891545187. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x484 : is_ecall 891545187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x484 : decode_any 891545187 = Some (Branch BC_LTU 7 18 844, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x488 *)
Lemma RF_inflate_fast_x488 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x488)%Z)) : word) = Some 881230947. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x488 : is_ecall 881230947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x488 : decode_any 881230947 = Some (Branch BC_EQ 13 8 840, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x48c *)
Lemma RF_inflate_fast_x48c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x48c)%Z)) : word) = Some 180995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x48c : is_ecall 180995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x48c : decode_any 180995 = Some (Load SZ1 false 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x490 *)
Lemma RF_inflate_fast_x490 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x490)%Z)) : word) = Some 1213075. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x490 : is_ecall 1213075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x490 : decode_any 1213075 = Some (OpImm ALU_ADD 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x494 *)
Lemma RF_inflate_fast_x494 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x494)%Z)) : word) = Some 1474707. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x494 : is_ecall 1474707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x494 : decode_any 1474707 = Some (OpImm ALU_ADD 1 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x498 *)
Lemma RF_inflate_fast_x498 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x498)%Z)) : word) = Some 4294872731. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x498 : is_ecall 4294872731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x498 : decode_any 4294872731 = Some (OpImm32 29 29 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x49c *)
Lemma RF_inflate_fast_x49c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x49c)%Z)) : word) = Some 6717475. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x49c : is_ecall 6717475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x49c : decode_any 6717475 = Some (Store SZ1 13 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4a0 *)
Lemma RF_inflate_fast_x4a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4a0)%Z)) : word) = Some 1344659. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4a0 : is_ecall 1344659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4a0 : decode_any 1344659 = Some (OpImm ALU_ADD 9 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4a4 *)
Lemma RF_inflate_fast_x4a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4a4)%Z)) : word) = Some 34451. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4a4 : is_ecall 34451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4a4 : decode_any 34451 = Some (OpImm ALU_ADD 13 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4a8 *)
Lemma RF_inflate_fast_x4a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4a8)%Z)) : word) = Some 4228816099. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4a8 : is_ecall 4228816099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4a8 : decode_any 4228816099 = Some (Branch BC_NE 29 0 8152, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4ac *)
Lemma RF_inflate_fast_x4ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4ac)%Z)) : word) = Some 412872291. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4ac : is_ecall 412872291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4ac : decode_any 412872291 = Some (Branch BC_LTU 23 9 412, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4b0 *)
Lemma RF_inflate_fast_x4b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4b0)%Z)) : word) = Some 838860911. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4b0 : is_ecall 838860911 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4b0 : decode_any 838860911 = Some (Jal 0 800, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4b4 *)
Lemma RF_inflate_fast_x4b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4b4)%Z)) : word) = Some 830172771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4b4 : is_ecall 830172771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4b4 : decode_any 830172771 = Some (Branch BC_LTU 22 23 796, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4b8 *)
Lemma RF_inflate_fast_x4b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4b8)%Z)) : word) = Some 23082675. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4b8 : is_ecall 23082675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4b8 : decode_any 23082675 = Some (Op ALU_SLTU 13 0 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4bc *)
Lemma RF_inflate_fast_x4bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4bc)%Z)) : word) = Some 24855219. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4bc : is_ecall 24855219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4bc : decode_any 24855219 = Some (Op ALU_XOR 5 22 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4c0 *)
Lemma RF_inflate_fast_x4c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4c0)%Z)) : word) = Some 1225363. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4c0 : is_ecall 1225363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4c0 : decode_any 1225363 = Some (OpImm ALU_SLTU 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4c4 *)
Lemma RF_inflate_fast_x4c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4c4)%Z)) : word) = Some 5686963. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4c4 : is_ecall 5686963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4c4 : decode_any 5686963 = Some (Op ALU_XOR 13 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4c8 *)
Lemma RF_inflate_fast_x4c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4c8)%Z)) : word) = Some 805733475. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4c8 : is_ecall 805733475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4c8 : decode_any 805733475 = Some (Branch BC_EQ 13 0 776, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4cc *)
Lemma RF_inflate_fast_x4cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4cc)%Z)) : word) = Some 659. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4cc : is_ecall 659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4cc : decode_any 659 = Some (OpImm ALU_ADD 5 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4d0 *)
Lemma RF_inflate_fast_x4d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4d0)%Z)) : word) = Some 1098583731. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4d0 : is_ecall 1098583731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4d0 : decode_any 1098583731 = Some (Op ALU_SUB 29 22 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4d4 *)
Lemma RF_inflate_fast_x4d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4d4)%Z)) : word) = Some 6193971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4d4 : is_ecall 6193971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4d4 : decode_any 6193971 = Some (Op ALU_ADD 6 29 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4d8 *)
Lemma RF_inflate_fast_x4d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4d8)%Z)) : word) = Some 1246099. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4d8 : is_ecall 1246099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4d8 : decode_any 1246099 = Some (OpImm ALU_ADD 7 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4dc *)
Lemma RF_inflate_fast_x4dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4dc)%Z)) : word) = Some 790882915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4dc : is_ecall 790882915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4dc : decode_any 790882915 = Some (Branch BC_LTU 7 18 756, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4e0 *)
Lemma RF_inflate_fast_x4e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4e0)%Z)) : word) = Some 5965491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4e0 : is_ecall 5965491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4e0 : decode_any 5965491 = Some (Op ALU_ADD 13 22 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4e4 *)
Lemma RF_inflate_fast_x4e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4e4)%Z)) : word) = Some 1475731. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4e4 : is_ecall 1475731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4e4 : decode_any 1475731 = Some (OpImm ALU_ADD 9 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4e8 *)
Lemma RF_inflate_fast_x4e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4e8)%Z)) : word) = Some 790946915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4e8 : is_ecall 790946915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4e8 : decode_any 790946915 = Some (Branch BC_LTU 9 18 744, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4ec *)
Lemma RF_inflate_fast_x4ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4ec)%Z)) : word) = Some 215939. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4ec : is_ecall 215939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4ec : decode_any 215939 = Some (Load SZ1 false 23 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4f0 *)
Lemma RF_inflate_fast_x4f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4f0)%Z)) : word) = Some 24543267. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4f0 : is_ecall 24543267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4f0 : decode_any 24543267 = Some (Store SZ1 13 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4f4 *)
Lemma RF_inflate_fast_x4f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4f4)%Z)) : word) = Some 746819171. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4f4 : is_ecall 746819171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4f4 : decode_any 746819171 = Some (Branch BC_EQ 7 8 732, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4f8 *)
Lemma RF_inflate_fast_x4f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4f8)%Z)) : word) = Some 746884195. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4f8 : is_ecall 746884195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4f8 : decode_any 746884195 = Some (Branch BC_EQ 9 8 728, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4fc *)
Lemma RF_inflate_fast_x4fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4fc)%Z)) : word) = Some 246659. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4fc : is_ecall 246659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4fc : decode_any 246659 = Some (Load SZ1 false 7 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x500 *)
Lemma RF_inflate_fast_x500 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x500)%Z)) : word) = Some 2294547. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x500 : is_ecall 2294547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x500 : decode_any 2294547 = Some (OpImm ALU_ADD 6 6 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x504 *)
Lemma RF_inflate_fast_x504 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x504)%Z)) : word) = Some 7634979. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x504 : is_ecall 7634979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x504 : decode_any 7634979 = Some (Store SZ1 9 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x508 *)
Lemma RF_inflate_fast_x508 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x508)%Z)) : word) = Some 746783843. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x508 : is_ecall 746783843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x508 : decode_any 746783843 = Some (Branch BC_EQ 6 8 712, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x50c *)
Lemma RF_inflate_fast_x50c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x50c)%Z)) : word) = Some 2524819. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x50c : is_ecall 2524819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x50c : decode_any 2524819 = Some (OpImm ALU_ADD 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x510 *)
Lemma RF_inflate_fast_x510 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x510)%Z)) : word) = Some 747012195. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x510 : is_ecall 747012195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x510 : decode_any 747012195 = Some (Branch BC_EQ 13 8 704, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x514 *)
Lemma RF_inflate_fast_x514 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x514)%Z)) : word) = Some 213763. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x514 : is_ecall 213763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x514 : decode_any 213763 = Some (Load SZ1 false 6 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x518 *)
Lemma RF_inflate_fast_x518 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x518)%Z)) : word) = Some 4292709787. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x518 : is_ecall 4292709787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x518 : decode_any 4292709787 = Some (OpImm32 27 27 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x51c *)
Lemma RF_inflate_fast_x51c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x51c)%Z)) : word) = Some 6717475. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x51c : is_ecall 6717475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x51c : decode_any 6717475 = Some (Store SZ1 13 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x520 *)
Lemma RF_inflate_fast_x520 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x520)%Z)) : word) = Some 3310227. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x520 : is_ecall 3310227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x520 : decode_any 3310227 = Some (OpImm ALU_ADD 5 5 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x524 *)
Lemma RF_inflate_fast_x524 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x524)%Z)) : word) = Some 4223232227. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x524 : is_ecall 4223232227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x524 : decode_any 4223232227 = Some (Branch BC_LTU 18 27 8112, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x528 *)
Lemma RF_inflate_fast_x528 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x528)%Z)) : word) = Some 5966643. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x528 : is_ecall 5966643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x528 : decode_any 5966643 = Some (Op ALU_ADD 22 22 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x52c *)
Lemma RF_inflate_fast_x52c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x52c)%Z)) : word) = Some 3490546915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x52c : is_ecall 3490546915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x52c : decode_any 3490546915 = Some (Branch BC_EQ 27 0 7432, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x530 *)
Lemma RF_inflate_fast_x530 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x530)%Z)) : word) = Some 6193843. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x530 : is_ecall 6193843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x530 : decode_any 6193843 = Some (Op ALU_ADD 5 29 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x534 *)
Lemma RF_inflate_fast_x534 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x534)%Z)) : word) = Some 679644771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x534 : is_ecall 679644771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x534 : decode_any 679644771 = Some (Branch BC_EQ 5 8 668, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x538 *)
Lemma RF_inflate_fast_x538 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x538)%Z)) : word) = Some 680201315. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x538 : is_ecall 680201315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x538 : decode_any 680201315 = Some (Branch BC_EQ 22 8 664, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x53c *)
Lemma RF_inflate_fast_x53c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x53c)%Z)) : word) = Some 180995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x53c : is_ecall 180995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x53c : decode_any 180995 = Some (Load SZ1 false 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x540 *)
Lemma RF_inflate_fast_x540 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x540)%Z)) : word) = Some 1771155. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x540 : is_ecall 1771155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x540 : decode_any 1771155 = Some (OpImm ALU_ADD 13 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x544 *)
Lemma RF_inflate_fast_x544 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x544)%Z)) : word) = Some 7012387. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x544 : is_ecall 7012387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x544 : decode_any 7012387 = Some (Store SZ1 22 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x548 *)
Lemma RF_inflate_fast_x548 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x548)%Z)) : word) = Some 3475870947. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x548 : is_ecall 3475870947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x548 : decode_any 3475870947 = Some (Branch BC_NE 27 18 7400, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x54c *)
Lemma RF_inflate_fast_x54c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x54c)%Z)) : word) = Some 1213203. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x54c : is_ecall 1213203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x54c : decode_any 1213203 = Some (OpImm ALU_ADD 6 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x550 *)
Lemma RF_inflate_fast_x550 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x550)%Z)) : word) = Some 679673955. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x550 : is_ecall 679673955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x550 : decode_any 679673955 = Some (Branch BC_EQ 6 8 640, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x554 *)
Lemma RF_inflate_fast_x554 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x554)%Z)) : word) = Some 646352483. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x554 : is_ecall 646352483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x554 : decode_any 646352483 = Some (Branch BC_EQ 13 8 636, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x558 *)
Lemma RF_inflate_fast_x558 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x558)%Z)) : word) = Some 1230467. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x558 : is_ecall 1230467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x558 : decode_any 1230467 = Some (Load SZ1 false 13 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x55c *)
Lemma RF_inflate_fast_x55c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x55c)%Z)) : word) = Some 2818707. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x55c : is_ecall 2818707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x55c : decode_any 2818707 = Some (OpImm ALU_ADD 5 22 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x560 *)
Lemma RF_inflate_fast_x560 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x560)%Z)) : word) = Some 14352547. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x560 : is_ecall 14352547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x560 : decode_any 14352547 = Some (Store SZ1 22 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x564 *)
Lemma RF_inflate_fast_x564 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x564)%Z)) : word) = Some 166675. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x564 : is_ecall 166675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x564 : decode_any 166675 = Some (OpImm ALU_ADD 22 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x568 *)
Lemma RF_inflate_fast_x568 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x568)%Z)) : word) = Some 3437228143. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x568 : is_ecall 3437228143 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x568 : decode_any 3437228143 = Some (Jal 0 2096332, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x56c *)
Lemma RF_inflate_fast_x56c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x56c)%Z)) : word) = Some 8468099. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x56c : is_ecall 8468099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x56c : decode_any 8468099 = Some (Load SZ8 true 13 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x570 *)
Lemma RF_inflate_fast_x570 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x570)%Z)) : word) = Some 1079412411. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x570 : is_ecall 1079412411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x570 : decode_any 1079412411 = Some (Op32 ALU_SUB 13 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x574 *)
Lemma RF_inflate_fast_x574 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x574)%Z)) : word) = Some 33986195. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x574 : is_ecall 33986195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x574 : decode_any 33986195 = Some (ShiftImm ALU_SLL 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x578 *)
Lemma RF_inflate_fast_x578 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x578)%Z)) : word) = Some 34002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x578 : is_ecall 34002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x578 : decode_any 34002579 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x57c *)
Lemma RF_inflate_fast_x57c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x57c)%Z)) : word) = Some 42021635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x57c : is_ecall 42021635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x57c : decode_any 42021635 = Some (Load SZ8 true 6 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x580 *)
Lemma RF_inflate_fast_x580 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x580)%Z)) : word) = Some 13831859. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x580 : is_ecall 13831859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x580 : decode_any 13831859 = Some (Op ALU_ADD 29 6 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x584 *)
Lemma RF_inflate_fast_x584 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x584)%Z)) : word) = Some 611247715. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x584 : is_ecall 611247715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x584 : decode_any 611247715 = Some (Branch BC_LTU 29 6 588, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x588 *)
Lemma RF_inflate_fast_x588 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x588)%Z)) : word) = Some 42022531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x588 : is_ecall 42022531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x588 : decode_any 42022531 = Some (Load SZ8 true 13 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x58c *)
Lemma RF_inflate_fast_x58c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x58c)%Z)) : word) = Some 13645491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x58c : is_ecall 13645491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x58c : decode_any 13645491 = Some (Op ALU_SLTU 13 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x590 *)
Lemma RF_inflate_fast_x590 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x590)%Z)) : word) = Some 2011923. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x590 : is_ecall 2011923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x590 : decode_any 2011923 = Some (OpImm ALU_SLTU 6 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x594 *)
Lemma RF_inflate_fast_x594 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x594)%Z)) : word) = Some 6735539. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x594 : is_ecall 6735539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x594 : decode_any 6735539 = Some (Op ALU_XOR 13 13 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x598 *)
Lemma RF_inflate_fast_x598 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x598)%Z)) : word) = Some 570854499. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x598 : is_ecall 570854499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x598 : decode_any 570854499 = Some (Branch BC_EQ 13 0 568, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x59c *)
Lemma RF_inflate_fast_x59c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x59c)%Z)) : word) = Some 196279907. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x59c : is_ecall 196279907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x59c : decode_any 196279907 = Some (Branch BC_GEU 5 27 188, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5a0 *)
Lemma RF_inflate_fast_x5a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5a0)%Z)) : word) = Some 1079872955. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5a0 : is_ecall 1079872955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5a0 : decode_any 1079872955 = Some (Op32 ALU_SUB 27 27 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5a4 *)
Lemma RF_inflate_fast_x5a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5a4)%Z)) : word) = Some 722579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5a4 : is_ecall 722579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5a4 : decode_any 722579 = Some (OpImm ALU_ADD 13 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5a8 *)
Lemma RF_inflate_fast_x5a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5a8)%Z)) : word) = Some 951059. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5a8 : is_ecall 951059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5a8 : decode_any 951059 = Some (OpImm ALU_ADD 6 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5ac *)
Lemma RF_inflate_fast_x5ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5ac)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5ac : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5ac : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5b0 *)
Lemma RF_inflate_fast_x5b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5b0)%Z)) : word) = Some 590274659. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5b0 : is_ecall 590274659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5b0 : decode_any 590274659 = Some (Branch BC_LTU 29 18 544, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5b4 *)
Lemma RF_inflate_fast_x5b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5b4)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5b4 : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5b4 : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5b8 *)
Lemma RF_inflate_fast_x5b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5b8)%Z)) : word) = Some 556199011. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5b8 : is_ecall 556199011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5b8 : decode_any 556199011 = Some (Branch BC_LTU 13 18 536, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5bc *)
Lemma RF_inflate_fast_x5bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5bc)%Z)) : word) = Some 213891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5bc : is_ecall 213891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5bc : decode_any 213891 = Some (Load SZ1 false 7 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5c0 *)
Lemma RF_inflate_fast_x5c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5c0)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5c0 : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5c0 : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5c4 *)
Lemma RF_inflate_fast_x5c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5c4)%Z)) : word) = Some 1769619. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5c4 : is_ecall 1769619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5c4 : decode_any 1769619 = Some (OpImm ALU_ADD 1 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5c8 *)
Lemma RF_inflate_fast_x5c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5c8)%Z)) : word) = Some 4294083227. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5c8 : is_ecall 4294083227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5c8 : decode_any 4294083227 = Some (OpImm32 5 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5cc *)
Lemma RF_inflate_fast_x5cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5cc)%Z)) : word) = Some 8060963. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5cc : is_ecall 8060963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5cc : decode_any 8060963 = Some (Store SZ1 22 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5d0 *)
Lemma RF_inflate_fast_x5d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5d0)%Z)) : word) = Some 35603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5d0 : is_ecall 35603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5d0 : decode_any 35603 = Some (OpImm ALU_ADD 22 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5d4 *)
Lemma RF_inflate_fast_x5d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5d4)%Z)) : word) = Some 4228029667. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5d4 : is_ecall 4228029667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5d4 : decode_any 4228029667 = Some (Branch BC_NE 5 0 8152, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5d8 *)
Lemma RF_inflate_fast_x5d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5d8)%Z)) : word) = Some 113246319. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5d8 : is_ecall 113246319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5d8 : decode_any 113246319 = Some (Jal 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5dc *)
Lemma RF_inflate_fast_x5dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5dc)%Z)) : word) = Some 1079903931. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5dc : is_ecall 1079903931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5dc : decode_any 1079903931 = Some (Op32 ALU_SUB 13 28 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5e0 *)
Lemma RF_inflate_fast_x5e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5e0)%Z)) : word) = Some 33986195. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5e0 : is_ecall 33986195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5e0 : decode_any 33986195 = Some (ShiftImm ALU_SLL 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5e4 *)
Lemma RF_inflate_fast_x5e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5e4)%Z)) : word) = Some 34002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5e4 : is_ecall 34002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5e4 : decode_any 34002579 = Some (ShiftImm ALU_SRL 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5e8 *)
Lemma RF_inflate_fast_x5e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5e8)%Z)) : word) = Some 42021635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5e8 : is_ecall 42021635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5e8 : decode_any 42021635 = Some (Load SZ8 true 6 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5ec *)
Lemma RF_inflate_fast_x5ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5ec)%Z)) : word) = Some 13831859. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5ec : is_ecall 13831859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5ec : decode_any 13831859 = Some (Op ALU_ADD 29 6 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5f0 *)
Lemma RF_inflate_fast_x5f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5f0)%Z)) : word) = Some 510582883. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5f0 : is_ecall 510582883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5f0 : decode_any 510582883 = Some (Branch BC_LTU 29 6 480, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5f4 *)
Lemma RF_inflate_fast_x5f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5f4)%Z)) : word) = Some 42022531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5f4 : is_ecall 42022531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5f4 : decode_any 42022531 = Some (Load SZ8 true 13 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5f8 *)
Lemma RF_inflate_fast_x5f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5f8)%Z)) : word) = Some 13645491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5f8 : is_ecall 13645491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5f8 : decode_any 13645491 = Some (Op ALU_SLTU 13 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5fc *)
Lemma RF_inflate_fast_x5fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5fc)%Z)) : word) = Some 2011923. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5fc : is_ecall 2011923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5fc : decode_any 2011923 = Some (OpImm ALU_SLTU 6 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x600 *)
Lemma RF_inflate_fast_x600 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x600)%Z)) : word) = Some 6735539. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x600 : is_ecall 6735539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x600 : decode_any 6735539 = Some (Op ALU_XOR 13 13 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x604 *)
Lemma RF_inflate_fast_x604 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x604)%Z)) : word) = Some 470189667. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x604 : is_ecall 470189667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x604 : decode_any 470189667 = Some (Branch BC_EQ 13 0 460, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x608 *)
Lemma RF_inflate_fast_x608 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x608)%Z)) : word) = Some 95615075. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x608 : is_ecall 95615075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x608 : decode_any 95615075 = Some (Branch BC_GEU 5 27 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x60c *)
Lemma RF_inflate_fast_x60c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x60c)%Z)) : word) = Some 1079872955. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x60c : is_ecall 1079872955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x60c : decode_any 1079872955 = Some (Op32 ALU_SUB 27 27 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x610 *)
Lemma RF_inflate_fast_x610 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x610)%Z)) : word) = Some 722579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x610 : is_ecall 722579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x610 : decode_any 722579 = Some (OpImm ALU_ADD 13 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x614 *)
Lemma RF_inflate_fast_x614 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x614)%Z)) : word) = Some 951059. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x614 : is_ecall 951059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x614 : decode_any 951059 = Some (OpImm ALU_ADD 6 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x618 *)
Lemma RF_inflate_fast_x618 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x618)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x618 : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x618 : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x61c *)
Lemma RF_inflate_fast_x61c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x61c)%Z)) : word) = Some 456059491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x61c : is_ecall 456059491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x61c : decode_any 456059491 = Some (Branch BC_LTU 29 18 436, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x620 *)
Lemma RF_inflate_fast_x620 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x620)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x620 : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x620 : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x624 *)
Lemma RF_inflate_fast_x624 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x624)%Z)) : word) = Some 455534179. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x624 : is_ecall 455534179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x624 : decode_any 455534179 = Some (Branch BC_LTU 13 18 428, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x628 *)
Lemma RF_inflate_fast_x628 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x628)%Z)) : word) = Some 213891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x628 : is_ecall 213891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x628 : decode_any 213891 = Some (Load SZ1 false 7 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x62c *)
Lemma RF_inflate_fast_x62c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x62c)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x62c : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x62c : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x630 *)
Lemma RF_inflate_fast_x630 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x630)%Z)) : word) = Some 1769619. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x630 : is_ecall 1769619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x630 : decode_any 1769619 = Some (OpImm ALU_ADD 1 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x634 *)
Lemma RF_inflate_fast_x634 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x634)%Z)) : word) = Some 4294083227. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x634 : is_ecall 4294083227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x634 : decode_any 4294083227 = Some (OpImm32 5 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x638 *)
Lemma RF_inflate_fast_x638 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x638)%Z)) : word) = Some 8060963. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x638 : is_ecall 8060963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x638 : decode_any 8060963 = Some (Store SZ1 22 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x63c *)
Lemma RF_inflate_fast_x63c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x63c)%Z)) : word) = Some 35603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x63c : is_ecall 35603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x63c : decode_any 35603 = Some (OpImm ALU_ADD 22 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x640 *)
Lemma RF_inflate_fast_x640 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x640)%Z)) : word) = Some 4228029667. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x640 : is_ecall 4228029667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x640 : decode_any 4228029667 = Some (Branch BC_NE 5 0 8152, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x644 *)
Lemma RF_inflate_fast_x644 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x644)%Z)) : word) = Some 417068643. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x644 : is_ecall 417068643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x644 : decode_any 417068643 = Some (Branch BC_GEU 23 13 396, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x648 *)
Lemma RF_inflate_fast_x648 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x648)%Z)) : word) = Some 1097895603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x648 : is_ecall 1097895603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x648 : decode_any 1097895603 = Some (Op ALU_SUB 29 1 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x64c *)
Lemma RF_inflate_fast_x64c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x64c)%Z)) : word) = Some 3147411. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x64c : is_ecall 3147411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x64c : decode_any 3147411 = Some (OpImm ALU_ADD 13 0 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x650 *)
Lemma RF_inflate_fast_x650 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x650)%Z)) : word) = Some 14547555. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x650 : is_ecall 14547555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x650 : decode_any 14547555 = Some (Branch BC_GEU 27 13 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x654 *)
Lemma RF_inflate_fast_x654 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x654)%Z)) : word) = Some 142606447. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x654 : is_ecall 142606447 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x654 : decode_any 142606447 = Some (Jal 0 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x658 *)
Lemma RF_inflate_fast_x658 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x658)%Z)) : word) = Some 721043. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x658 : is_ecall 721043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x658 : decode_any 721043 = Some (OpImm ALU_ADD 1 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x65c *)
Lemma RF_inflate_fast_x65c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x65c)%Z)) : word) = Some 3147411. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x65c : is_ecall 3147411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x65c : decode_any 3147411 = Some (OpImm ALU_ADD 13 0 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x660 *)
Lemma RF_inflate_fast_x660 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x660)%Z)) : word) = Some 115207779. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x660 : is_ecall 115207779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x660 : decode_any 115207779 = Some (Branch BC_LTU 27 13 124, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x664 *)
Lemma RF_inflate_fast_x664 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x664)%Z)) : word) = Some 34451. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x664 : is_ecall 34451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x664 : decode_any 34451 = Some (OpImm ALU_ADD 13 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x668 *)
Lemma RF_inflate_fast_x668 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x668)%Z)) : word) = Some 950931. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x668 : is_ecall 950931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x668 : decode_any 950931 = Some (OpImm ALU_ADD 5 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x66c *)
Lemma RF_inflate_fast_x66c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x66c)%Z)) : word) = Some 1213203. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x66c : is_ecall 1213203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x66c : decode_any 1213203 = Some (OpImm ALU_ADD 6 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x670 *)
Lemma RF_inflate_fast_x670 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x670)%Z)) : word) = Some 388194403. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x670 : is_ecall 388194403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x670 : decode_any 388194403 = Some (Branch BC_LTU 6 18 352, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x674 *)
Lemma RF_inflate_fast_x674 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x674)%Z)) : word) = Some 1475347. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x674 : is_ecall 1475347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x674 : decode_any 1475347 = Some (OpImm ALU_ADD 6 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x678 *)
Lemma RF_inflate_fast_x678 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x678)%Z)) : word) = Some 354643043. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x678 : is_ecall 354643043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x678 : decode_any 354643043 = Some (Branch BC_LTU 6 18 344, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x67c *)
Lemma RF_inflate_fast_x67c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x67c)%Z)) : word) = Some 33683. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x67c : is_ecall 33683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x67c : decode_any 33683 = Some (OpImm ALU_ADD 7 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x680 *)
Lemma RF_inflate_fast_x680 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x680)%Z)) : word) = Some 953235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x680 : is_ecall 953235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x680 : decode_any 953235 = Some (OpImm ALU_ADD 23 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x684 *)
Lemma RF_inflate_fast_x684 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x684)%Z)) : word) = Some 967427. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x684 : is_ecall 967427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x684 : decode_any 967427 = Some (Load SZ1 false 6 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x688 *)
Lemma RF_inflate_fast_x688 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x688)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x688 : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x688 : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x68c *)
Lemma RF_inflate_fast_x68c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x68c)%Z)) : word) = Some 6324259. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x68c : is_ecall 6324259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x68c : decode_any 6324259 = Some (Store SZ1 1 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x690 *)
Lemma RF_inflate_fast_x690 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x690)%Z)) : word) = Some 344883299. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x690 : is_ecall 344883299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x690 : decode_any 344883299 = Some (Branch BC_EQ 29 8 320, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x694 *)
Lemma RF_inflate_fast_x694 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x694)%Z)) : word) = Some 1278739. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x694 : is_ecall 1278739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x694 : decode_any 1278739 = Some (OpImm ALU_ADD 6 7 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x698 *)
Lemma RF_inflate_fast_x698 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x698)%Z)) : word) = Some 310578275. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x698 : is_ecall 310578275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x698 : decode_any 310578275 = Some (Branch BC_EQ 6 8 312, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x69c *)
Lemma RF_inflate_fast_x69c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x69c)%Z)) : word) = Some 1819779. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x69c : is_ecall 1819779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x69c : decode_any 1819779 = Some (Load SZ1 false 9 23 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6a0 *)
Lemma RF_inflate_fast_x6a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6a0)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6a0 : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6a0 : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6a4 *)
Lemma RF_inflate_fast_x6a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6a4)%Z)) : word) = Some 9633827. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6a4 : is_ecall 9633827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6a4 : decode_any 9633827 = Some (Store SZ1 6 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6a8 *)
Lemma RF_inflate_fast_x6a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6a8)%Z)) : word) = Some 311329891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6a8 : is_ecall 311329891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6a8 : decode_any 311329891 = Some (Branch BC_EQ 29 8 296, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6ac *)
Lemma RF_inflate_fast_x6ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6ac)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6ac : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6ac : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6b0 *)
Lemma RF_inflate_fast_x6b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6b0)%Z)) : word) = Some 310575203. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6b0 : is_ecall 310575203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6b0 : decode_any 310575203 = Some (Branch BC_EQ 6 8 288, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6b4 *)
Lemma RF_inflate_fast_x6b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6b4)%Z)) : word) = Some 967811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6b4 : is_ecall 967811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6b4 : decode_any 967811 = Some (Load SZ1 false 9 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6b8 *)
Lemma RF_inflate_fast_x6b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6b8)%Z)) : word) = Some 4292709787. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6b8 : is_ecall 4292709787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6b8 : decode_any 4292709787 = Some (OpImm32 27 27 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6bc *)
Lemma RF_inflate_fast_x6bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6bc)%Z)) : word) = Some 3310227. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6bc : is_ecall 3310227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6bc : decode_any 3310227 = Some (OpImm ALU_ADD 5 5 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6c0 *)
Lemma RF_inflate_fast_x6c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6c0)%Z)) : word) = Some 3573395. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6c0 : is_ecall 3573395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6c0 : decode_any 3573395 = Some (OpImm ALU_ADD 13 13 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6c4 *)
Lemma RF_inflate_fast_x6c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6c4)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6c4 : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6c4 : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6c8 *)
Lemma RF_inflate_fast_x6c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6c8)%Z)) : word) = Some 9666851. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6c8 : is_ecall 9666851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6c8 : decode_any 9666851 = Some (Store SZ1 7 9 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6cc *)
Lemma RF_inflate_fast_x6cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6cc)%Z)) : word) = Some 1245331. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6cc : is_ecall 1245331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6cc : decode_any 1245331 = Some (OpImm ALU_ADD 1 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6d0 *)
Lemma RF_inflate_fast_x6d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6d0)%Z)) : word) = Some 4189679331. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6d0 : is_ecall 4189679331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6d0 : decode_any 4189679331 = Some (Branch BC_LTU 18 27 8092, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6d4 *)
Lemma RF_inflate_fast_x6d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6d4)%Z)) : word) = Some 3903123. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6d4 : is_ecall 3903123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6d4 : decode_any 3903123 = Some (OpImm ALU_ADD 29 23 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6d8 *)
Lemma RF_inflate_fast_x6d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6d8)%Z)) : word) = Some 3375251. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6d8 : is_ecall 3375251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6d8 : decode_any 3375251 = Some (OpImm ALU_ADD 1 7 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6dc *)
Lemma RF_inflate_fast_x6dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6dc)%Z)) : word) = Some 34442339. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6dc : is_ecall 34442339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6dc : decode_any 34442339 = Some (Branch BC_EQ 27 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6e0 *)
Lemma RF_inflate_fast_x6e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6e0)%Z)) : word) = Some 2000531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6e0 : is_ecall 2000531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6e0 : decode_any 2000531 = Some (OpImm ALU_ADD 13 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6e4 *)
Lemma RF_inflate_fast_x6e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6e4)%Z)) : word) = Some 254207587. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6e4 : is_ecall 254207587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6e4 : decode_any 254207587 = Some (Branch BC_LTU 13 18 236, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6e8 *)
Lemma RF_inflate_fast_x6e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6e8)%Z)) : word) = Some 1084179. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6e8 : is_ecall 1084179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6e8 : decode_any 1084179 = Some (OpImm ALU_ADD 22 1 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6ec *)
Lemma RF_inflate_fast_x6ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6ec)%Z)) : word) = Some 254501475. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6ec : is_ecall 254501475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6ec : decode_any 254501475 = Some (Branch BC_LTU 22 18 228, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6f0 *)
Lemma RF_inflate_fast_x6f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6f0)%Z)) : word) = Some 967299. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6f0 : is_ecall 967299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6f0 : decode_any 967299 = Some (Load SZ1 false 5 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6f4 *)
Lemma RF_inflate_fast_x6f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6f4)%Z)) : word) = Some 5275683. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6f4 : is_ecall 5275683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6f4 : decode_any 5275683 = Some (Store SZ1 1 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6f8 *)
Lemma RF_inflate_fast_x6f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6f8)%Z)) : word) = Some 3006111459. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6f8 : is_ecall 3006111459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6f8 : decode_any 3006111459 = Some (Branch BC_NE 27 18 6972, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6fc *)
Lemma RF_inflate_fast_x6fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6fc)%Z)) : word) = Some 210143843. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6fc : is_ecall 210143843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6fc : decode_any 210143843 = Some (Branch BC_EQ 13 8 212, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x700 *)
Lemma RF_inflate_fast_x700 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x700)%Z)) : word) = Some 210438243. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x700 : is_ecall 210438243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x700 : decode_any 210438243 = Some (Branch BC_EQ 22 8 208, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x704 *)
Lemma RF_inflate_fast_x704 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x704)%Z)) : word) = Some 444035. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x704 : is_ecall 444035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x704 : decode_any 444035 = Some (Load SZ1 false 13 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x708 *)
Lemma RF_inflate_fast_x708 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x708)%Z)) : word) = Some 2132755. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x708 : is_ecall 2132755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x708 : decode_any 2132755 = Some (OpImm ALU_ADD 22 1 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x70c *)
Lemma RF_inflate_fast_x70c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x70c)%Z)) : word) = Some 13664419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x70c : is_ecall 13664419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x70c : decode_any 13664419 = Some (Store SZ1 1 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x710 *)
Lemma RF_inflate_fast_x710 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x710)%Z)) : word) = Some 2992631919. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x710 : is_ecall 2992631919 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x710 : decode_any 2992631919 = Some (Jal 0 2095908, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x714 *)
Lemma RF_inflate_fast_x714 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x714)%Z)) : word) = Some 35603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x714 : is_ecall 35603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x714 : decode_any 35603 = Some (OpImm ALU_ADD 22 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x718 *)
Lemma RF_inflate_fast_x718 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x718)%Z)) : word) = Some 2984243311. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x718 : is_ecall 2984243311 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x718 : decode_any 2984243311 = Some (Jal 0 2095900, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x71c *)
Lemma RF_inflate_fast_x71c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x71c)%Z)) : word) = Some 426131. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x71c : is_ecall 426131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x71c : decode_any 426131 = Some (OpImm ALU_ADD 1 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x720 *)
Lemma RF_inflate_fast_x720 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x720)%Z)) : word) = Some 42024579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x720 : is_ecall 42024579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x720 : decode_any 42024579 = Some (Load SZ8 true 29 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x724 *)
Lemma RF_inflate_fast_x724 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x724)%Z)) : word) = Some 3147411. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x724 : is_ecall 3147411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x724 : decode_any 3147411 = Some (OpImm ALU_ADD 13 0 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x728 *)
Lemma RF_inflate_fast_x728 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x728)%Z)) : word) = Some 4208847587. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x728 : is_ecall 4208847587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x728 : decode_any 4208847587 = Some (Branch BC_LTU 27 13 8116, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x72c *)
Lemma RF_inflate_fast_x72c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x72c)%Z)) : word) = Some 4087345263. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x72c : is_ecall 4087345263 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x72c : decode_any 4087345263 = Some (Jal 0 2096952, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x730 *)
Lemma RF_inflate_fast_x730 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x730)%Z)) : word) = Some 34010771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x730 : is_ecall 34010771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x730 : decode_any 34010771 = Some (OpImm ALU_AND 13 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x734 *)
Lemma RF_inflate_fast_x734 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x734)%Z)) : word) = Some 33985635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x734 : is_ecall 33985635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x734 : decode_any 33985635 = Some (Branch BC_NE 13 0 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x738 *)
Lemma RF_inflate_fast_x738 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x738)%Z)) : word) = Some 4294874775. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x738 : is_ecall 4294874775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x738 : decode_any 4294874775 = Some (Auipc 13 1048553, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x73c *)
Lemma RF_inflate_fast_x73c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x73c)%Z)) : word) = Some 3887498899. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x73c : is_ecall 3887498899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x73c : decode_any 3887498899 = Some (OpImm ALU_ADD 13 13 3707, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x740 *)
Lemma RF_inflate_fast_x740 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x740)%Z)) : word) = Some 12583023. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x740 : is_ecall 12583023 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x740 : decode_any 12583023 = Some (Jal 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x744 *)
Lemma RF_inflate_fast_x744 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x744)%Z)) : word) = Some 4294870679. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x744 : is_ecall 4294870679 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x744 : decode_any 4294870679 = Some (Auipc 13 1048552, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x748 *)
Lemma RF_inflate_fast_x748 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x748)%Z)) : word) = Some 2104919699. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x748 : is_ecall 2104919699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x748 : decode_any 2104919699 = Some (OpImm ALU_ADD 13 13 2007, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x74c *)
Lemma RF_inflate_fast_x74c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x74c)%Z)) : word) = Some 47527971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x74c : is_ecall 47527971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x74c : decode_any 47527971 = Some (Store SZ8 10 13 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x750 *)
Lemma RF_inflate_fast_x750 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x750)%Z)) : word) = Some 18103. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x750 : is_ecall 18103 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x750 : decode_any 18103 = Some (Lui 13 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x754 *)
Lemma RF_inflate_fast_x754 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x754)%Z)) : word) = Some 4111894163. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x754 : is_ecall 4111894163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x754 : decode_any 4111894163 = Some (OpImm ALU_ADD 13 13 3921, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x758 *)
Lemma RF_inflate_fast_x758 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x758)%Z)) : word) = Some 12583023. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x758 : is_ecall 12583023 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x758 : decode_any 12583023 = Some (Jal 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x75c *)
Lemma RF_inflate_fast_x75c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x75c)%Z)) : word) = Some 18103. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x75c : is_ecall 18103 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x75c : decode_any 18103 = Some (Lui 13 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x760 *)
Lemma RF_inflate_fast_x760 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x760)%Z)) : word) = Some 4093019795. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x760 : is_ecall 4093019795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x760 : decode_any 4093019795 = Some (OpImm ALU_ADD 13 13 3903, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x764 *)
Lemma RF_inflate_fast_x764 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x764)%Z)) : word) = Some 14001187. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x764 : is_ecall 14001187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x764 : decode_any 14001187 = Some (Store SZ4 11 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x768 *)
Lemma RF_inflate_fast_x768 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x768)%Z)) : word) = Some 3659419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x768 : is_ecall 3659419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x768 : decode_any 3659419 = Some (ShiftImm32 ALU_SRL 13 15 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x76c *)
Lemma RF_inflate_fast_x76c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x76c)%Z)) : word) = Some 114844259. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x76c : is_ecall 114844259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x76c : decode_any 114844259 = Some (Branch BC_LTU 16 13 100, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x770 *)
Lemma RF_inflate_fast_x770 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x770)%Z)) : word) = Some 16791731. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x770 : is_ecall 16791731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x770 : decode_any 16791731 = Some (Op ALU_SLTU 17 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x774 *)
Lemma RF_inflate_fast_x774 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x774)%Z)) : word) = Some 14172851. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x774 : is_ecall 14172851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x774 : decode_any 14172851 = Some (Op ALU_XOR 5 16 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x778 *)
Lemma RF_inflate_fast_x778 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x778)%Z)) : word) = Some 1225363. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x778 : is_ecall 1225363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x778 : decode_any 1225363 = Some (OpImm ALU_SLTU 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x77c *)
Lemma RF_inflate_fast_x77c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x77c)%Z)) : word) = Some 5818547. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x77c : is_ecall 5818547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x77c : decode_any 5818547 = Some (Op ALU_XOR 17 17 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x780 *)
Lemma RF_inflate_fast_x780 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x780)%Z)) : word) = Some 67668067. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x780 : is_ecall 67668067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x780 : decode_any 67668067 = Some (Branch BC_EQ 17 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x784 *)
Lemma RF_inflate_fast_x784 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x784)%Z)) : word) = Some 1087899315. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x784 : is_ecall 1087899315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x784 : decode_any 1087899315 = Some (Op ALU_SUB 13 16 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x788 *)
Lemma RF_inflate_fast_x788 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x788)%Z)) : word) = Some 13971491. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x788 : is_ecall 13971491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x788 : decode_any 13971491 = Some (Store SZ8 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x78c *)
Lemma RF_inflate_fast_x78c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x78c)%Z)) : word) = Some 23411747. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x78c : is_ecall 23411747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x78c : decode_any 23411747 = Some (Store SZ8 10 22 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x790 *)
Lemma RF_inflate_fast_x790 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x790)%Z)) : word) = Some 13040227. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x790 : is_ecall 13040227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x790 : decode_any 13040227 = Some (Branch BC_GEU 13 12 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x794 *)
Lemma RF_inflate_fast_x794 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x794)%Z)) : word) = Some 1087768243. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x794 : is_ecall 1087768243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x794 : decode_any 1087768243 = Some (Op ALU_SUB 13 12 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x798 *)
Lemma RF_inflate_fast_x798 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x798)%Z)) : word) = Some 5670419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x798 : is_ecall 5670419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x798 : decode_any 5670419 = Some (OpImm ALU_ADD 12 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x79c *)
Lemma RF_inflate_fast_x79c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x79c)%Z)) : word) = Some 47599715. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x79c : is_ecall 47599715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x79c : decode_any 47599715 = Some (Branch BC_GE 12 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7a0 *)
Lemma RF_inflate_fast_x7a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7a0)%Z)) : word) = Some 50331759. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7a0 : is_ecall 50331759 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7a0 : decode_any 50331759 = Some (Jal 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7a4 *)
Lemma RF_inflate_fast_x7a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7a4)%Z)) : word) = Some 1086752435. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7a4 : is_ecall 1086752435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7a4 : decode_any 1086752435 = Some (Op ALU_SUB 13 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7a8 *)
Lemma RF_inflate_fast_x7a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7a8)%Z)) : word) = Some 5244435. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7a8 : is_ecall 5244435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7a8 : decode_any 5244435 = Some (OpImm ALU_ADD 12 0 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7ac *)
Lemma RF_inflate_fast_x7ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7ac)%Z)) : word) = Some 13641779. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7ac : is_ecall 13641779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7ac : decode_any 13641779 = Some (Op ALU_SLT 16 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7b0 *)
Lemma RF_inflate_fast_x7b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7b0)%Z)) : word) = Some 1087768115. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7b0 : is_ecall 1087768115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7b0 : decode_any 1087768115 = Some (Op ALU_SUB 12 12 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7b4 *)
Lemma RF_inflate_fast_x7b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7b4)%Z)) : word) = Some 5645971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7b4 : is_ecall 5645971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7b4 : decode_any 5645971 = Some (OpImm ALU_SLT 13 12 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7b8 *)
Lemma RF_inflate_fast_x7b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7b8)%Z)) : word) = Some 14163043. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7b8 : is_ecall 14163043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7b8 : decode_any 14163043 = Some (Branch BC_NE 16 13 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7bc *)
Lemma RF_inflate_fast_x7bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7bc)%Z)) : word) = Some 12919843. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7bc : is_ecall 12919843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7bc : decode_any 12919843 = Some (Store SZ4 10 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7c0 *)
Lemma RF_inflate_fast_x7c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7c0)%Z)) : word) = Some 22772323. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7c0 : is_ecall 22772323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7c0 : decode_any 22772323 = Some (Branch BC_GEU 22 21 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7c4 *)
Lemma RF_inflate_fast_x7c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7c4)%Z)) : word) = Some 1097500339. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7c4 : is_ecall 1097500339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7c4 : decode_any 1097500339 = Some (Op ALU_SUB 13 21 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7c8 *)
Lemma RF_inflate_fast_x7c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7c8)%Z)) : word) = Some 269911571. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7c8 : is_ecall 269911571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7c8 : decode_any 269911571 = Some (OpImm ALU_ADD 12 13 257, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7cc *)
Lemma RF_inflate_fast_x7cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7cc)%Z)) : word) = Some 47599715. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7cc : is_ecall 47599715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7cc : decode_any 47599715 = Some (Branch BC_GE 12 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7d0 *)
Lemma RF_inflate_fast_x7d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7d0)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7d0 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7d0 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7d4 *)
Lemma RF_inflate_fast_x7d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7d4)%Z)) : word) = Some 1096484403. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7d4 : is_ecall 1096484403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7d4 : decode_any 1096484403 = Some (Op ALU_SUB 12 22 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7d8 *)
Lemma RF_inflate_fast_x7d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7d8)%Z)) : word) = Some 269485715. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7d8 : is_ecall 269485715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7d8 : decode_any 269485715 = Some (OpImm ALU_ADD 13 0 257, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7dc *)
Lemma RF_inflate_fast_x7dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7dc)%Z)) : word) = Some 12593203. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7dc : is_ecall 12593203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7dc : decode_any 12593203 = Some (Op ALU_SLT 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7e0 *)
Lemma RF_inflate_fast_x7e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7e0)%Z)) : word) = Some 1086752307. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7e0 : is_ecall 1086752307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7e0 : decode_any 1086752307 = Some (Op ALU_SUB 12 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7e4 *)
Lemma RF_inflate_fast_x7e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7e4)%Z)) : word) = Some 269887123. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7e4 : is_ecall 269887123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7e4 : decode_any 269887123 = Some (OpImm ALU_SLT 13 12 257, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7e8 *)
Lemma RF_inflate_fast_x7e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7e8)%Z)) : word) = Some 4275573987. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7e8 : is_ecall 4275573987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7e8 : decode_any 4275573987 = Some (Branch BC_NE 16 13 8168, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7ec *)
Lemma RF_inflate_fast_x7ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7ec)%Z)) : word) = Some 7862163. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7ec : is_ecall 7862163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7ec : decode_any 7862163 = Some (OpImm ALU_AND 15 15 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7f0 *)
Lemma RF_inflate_fast_x7f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7f0)%Z)) : word) = Some 4293920403. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7f0 : is_ecall 4293920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7f0 : decode_any 4293920403 = Some (OpImm ALU_ADD 13 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7f4 *)
Lemma RF_inflate_fast_x7f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7f4)%Z)) : word) = Some 46473251. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7f4 : is_ecall 46473251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7f4 : decode_any 46473251 = Some (Store SZ4 10 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7f8 *)
Lemma RF_inflate_fast_x7f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7f8)%Z)) : word) = Some 16160059. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7f8 : is_ecall 16160059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7f8 : decode_any 16160059 = Some (Op32 ALU_SLL 10 13 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7fc *)
Lemma RF_inflate_fast_x7fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7fc)%Z)) : word) = Some 4294264083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7fc : is_ecall 4294264083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7fc : decode_any 4294264083 = Some (OpImm ALU_XOR 10 10 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x800 *)
Lemma RF_inflate_fast_x800 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x800)%Z)) : word) = Some 10974515. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x800 : is_ecall 10974515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x800 : decode_any 10974515 = Some (Op ALU_AND 10 14 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x804 *)
Lemma RF_inflate_fast_x804 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x804)%Z)) : word) = Some 111521827. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x804 : is_ecall 111521827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x804 : decode_any 111521827 = Some (Store SZ8 11 10 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x808 *)
Lemma RF_inflate_fast_x808 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x808)%Z)) : word) = Some 116761635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x808 : is_ecall 116761635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x808 : decode_any 116761635 = Some (Store SZ4 11 15 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x80c *)
Lemma RF_inflate_fast_x80c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x80c)%Z)) : word) = Some 159461507. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x80c : is_ecall 159461507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x80c : decode_any 159461507 = Some (Load SZ8 true 1 2 152, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x810 *)
Lemma RF_inflate_fast_x810 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x810)%Z)) : word) = Some 151073795. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x810 : is_ecall 151073795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x810 : decode_any 151073795 = Some (Load SZ8 true 8 2 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x814 *)
Lemma RF_inflate_fast_x814 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x814)%Z)) : word) = Some 142685315. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x814 : is_ecall 142685315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x814 : decode_any 142685315 = Some (Load SZ8 true 9 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x818 *)
Lemma RF_inflate_fast_x818 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x818)%Z)) : word) = Some 134297859. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x818 : is_ecall 134297859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x818 : decode_any 134297859 = Some (Load SZ8 true 18 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x81c *)
Lemma RF_inflate_fast_x81c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x81c)%Z)) : word) = Some 125909379. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x81c : is_ecall 125909379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x81c : decode_any 125909379 = Some (Load SZ8 true 19 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x820 *)
Lemma RF_inflate_fast_x820 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x820)%Z)) : word) = Some 117520899. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x820 : is_ecall 117520899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x820 : decode_any 117520899 = Some (Load SZ8 true 20 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x824 *)
Lemma RF_inflate_fast_x824 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x824)%Z)) : word) = Some 109132419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x824 : is_ecall 109132419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x824 : decode_any 109132419 = Some (Load SZ8 true 21 2 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x828 *)
Lemma RF_inflate_fast_x828 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x828)%Z)) : word) = Some 100743939. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x828 : is_ecall 100743939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x828 : decode_any 100743939 = Some (Load SZ8 true 22 2 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x82c *)
Lemma RF_inflate_fast_x82c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x82c)%Z)) : word) = Some 92355459. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x82c : is_ecall 92355459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x82c : decode_any 92355459 = Some (Load SZ8 true 23 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x830 *)
Lemma RF_inflate_fast_x830 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x830)%Z)) : word) = Some 83966979. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x830 : is_ecall 83966979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x830 : decode_any 83966979 = Some (Load SZ8 true 24 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x834 *)
Lemma RF_inflate_fast_x834 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x834)%Z)) : word) = Some 75578499. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x834 : is_ecall 75578499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x834 : decode_any 75578499 = Some (Load SZ8 true 25 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x838 *)
Lemma RF_inflate_fast_x838 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x838)%Z)) : word) = Some 67190019. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x838 : is_ecall 67190019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x838 : decode_any 67190019 = Some (Load SZ8 true 26 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x83c *)
Lemma RF_inflate_fast_x83c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x83c)%Z)) : word) = Some 58801539. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x83c : is_ecall 58801539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x83c : decode_any 58801539 = Some (Load SZ8 true 27 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x840 *)
Lemma RF_inflate_fast_x840 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x840)%Z)) : word) = Some 167837971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x840 : is_ecall 167837971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x840 : decode_any 167837971 = Some (OpImm ALU_ADD 2 2 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x844 *)
Lemma RF_inflate_fast_x844 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x844)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x844 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x844 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x848 *)
Lemma RF_inflate_fast_x848 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x848)%Z)) : word) = Some 4294870679. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x848 : is_ecall 4294870679 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x848 : decode_any 4294870679 = Some (Auipc 13 1048552, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x84c *)
Lemma RF_inflate_fast_x84c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x84c)%Z)) : word) = Some 1289127571. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x84c : is_ecall 1289127571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x84c : decode_any 1289127571 = Some (OpImm ALU_ADD 13 13 1229, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x850 *)
Lemma RF_inflate_fast_x850 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x850)%Z)) : word) = Some 4024430703. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x850 : is_ecall 4024430703 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x850 : decode_any 4024430703 = Some (Jal 0 2096892, 4%Z). Proof. vm_refl. Qed.
(* zcalloc+0x0 *)
Lemma RF_zcalloc_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_zcalloc + 0x0)%Z)) : word) = Some 45483315. Proof. vm_refl. Qed.
Lemma RE_zcalloc_x0 : is_ecall 45483315 = false. Proof. reflexivity. Qed.
Lemma RD_zcalloc_x0 : decode_any 45483315 = Some (Mul M_MUL 10 12 11, 4%Z). Proof. vm_refl. Qed.
(* zcalloc+0x4 *)
Lemma RF_zcalloc_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_zcalloc + 0x4)%Z)) : word) = Some 33887507. Proof. vm_refl. Qed.
Lemma RE_zcalloc_x4 : is_ecall 33887507 = false. Proof. reflexivity. Qed.
Lemma RD_zcalloc_x4 : decode_any 33887507 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* zcalloc+0x8 *)
Lemma RF_zcalloc_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_zcalloc + 0x8)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_zcalloc_x8 : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_zcalloc_x8 : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* zcalloc+0xc *)
Lemma RF_zcalloc_xc : fetch_word R_segs ((symaddr ((SymR2U.s_zcalloc + 0xc)%Z)) : word) = Some 255852655. Proof. vm_refl. Qed.
Lemma RE_zcalloc_xc : is_ecall 255852655 = false. Proof. reflexivity. Qed.
Lemma RD_zcalloc_xc : decode_any 255852655 = Some (Jal 0 244, 4%Z). Proof. vm_refl. Qed.
(* zcfree+0x0 *)
Lemma RF_zcfree_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_zcfree + 0x0)%Z)) : word) = Some 361747. Proof. vm_refl. Qed.
Lemma RE_zcfree_x0 : is_ecall 361747 = false. Proof. reflexivity. Qed.
Lemma RD_zcfree_x0 : decode_any 361747 = Some (OpImm ALU_ADD 10 11 0, 4%Z). Proof. vm_refl. Qed.
(* zcfree+0x4 *)
Lemma RF_zcfree_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_zcfree + 0x4)%Z)) : word) = Some 399507567. Proof. vm_refl. Qed.
Lemma RE_zcfree_x4 : is_ecall 399507567 = false. Proof. reflexivity. Qed.
Lemma RD_zcfree_x4 : decode_any 399507567 = Some (Jal 0 2428, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x0 *)
Lemma RF_memcpy_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x0)%Z)) : word) = Some 3536531. Proof. vm_refl. Qed.
Lemma RE_memcpy_x0 : is_ecall 3536531 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x0 : decode_any 3536531 = Some (OpImm ALU_AND 13 11 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x4 *)
Lemma RF_memcpy_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x4)%Z)) : word) = Some 268863587. Proof. vm_refl. Qed.
Lemma RE_memcpy_x4 : is_ecall 268863587 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x4 : decode_any 268863587 = Some (Branch BC_EQ 13 0 272, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x8 *)
Lemma RF_memcpy_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x8)%Z)) : word) = Some 33951331. Proof. vm_refl. Qed.
Lemma RE_memcpy_x8 : is_ecall 33951331 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x8 : decode_any 33951331 = Some (Branch BC_EQ 12 0 60, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xc *)
Lemma RF_memcpy_xc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xc)%Z)) : word) = Some 1410835. Proof. vm_refl. Qed.
Lemma RE_memcpy_xc : is_ecall 1410835 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xc : decode_any 1410835 = Some (OpImm ALU_ADD 14 11 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x10 *)
Lemma RF_memcpy_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x10)%Z)) : word) = Some 1050515. Proof. vm_refl. Qed.
Lemma RE_memcpy_x10 : is_ecall 1050515 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x10 : decode_any 1050515 = Some (OpImm ALU_ADD 15 0 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x14 *)
Lemma RF_memcpy_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x14)%Z)) : word) = Some 329363. Proof. vm_refl. Qed.
Lemma RE_memcpy_x14 : is_ecall 329363 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x14 : decode_any 329363 = Some (OpImm ALU_ADD 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x18 *)
Lemma RF_memcpy_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x18)%Z)) : word) = Some 379011. Proof. vm_refl. Qed.
Lemma RE_memcpy_x18 : is_ecall 379011 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x18 : decode_any 379011 = Some (Load SZ1 false 17 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1c *)
Lemma RF_memcpy_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1c)%Z)) : word) = Some 395283. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1c : is_ecall 395283 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1c : decode_any 395283 = Some (OpImm ALU_ADD 16 12 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x20 *)
Lemma RF_memcpy_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x20)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_memcpy_x20 : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x20 : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x24 *)
Lemma RF_memcpy_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x24)%Z)) : word) = Some 3633811. Proof. vm_refl. Qed.
Lemma RE_memcpy_x24 : is_ecall 3633811 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x24 : decode_any 3633811 = Some (OpImm ALU_AND 5 14 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x28 *)
Lemma RF_memcpy_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x28)%Z)) : word) = Some 18251811. Proof. vm_refl. Qed.
Lemma RE_memcpy_x28 : is_ecall 18251811 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x28 : decode_any 18251811 = Some (Store SZ1 13 17 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2c *)
Lemma RF_memcpy_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2c)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2c : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2c : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x30 *)
Lemma RF_memcpy_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x30)%Z)) : word) = Some 4294313491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x30 : is_ecall 4294313491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x30 : decode_any 4294313491 = Some (OpImm ALU_ADD 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x34 *)
Lemma RF_memcpy_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x34)%Z)) : word) = Some 166499. Proof. vm_refl. Qed.
Lemma RE_memcpy_x34 : is_ecall 166499 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x34 : decode_any 166499 = Some (Branch BC_EQ 5 0 20, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x38 *)
Lemma RF_memcpy_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x38)%Z)) : word) = Some 1509139. Proof. vm_refl. Qed.
Lemma RE_memcpy_x38 : is_ecall 1509139 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x38 : decode_any 1509139 = Some (OpImm ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3c *)
Lemma RF_memcpy_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3c)%Z)) : word) = Some 4244119267. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3c : is_ecall 4244119267 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3c : decode_any 4244119267 = Some (Branch BC_NE 16 15 8156, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x40 *)
Lemma RF_memcpy_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x40)%Z)) : word) = Some 8388719. Proof. vm_refl. Qed.
Lemma RE_memcpy_x40 : is_ecall 8388719 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x40 : decode_any 8388719 = Some (Jal 0 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x44 *)
Lemma RF_memcpy_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x44)%Z)) : word) = Some 329363. Proof. vm_refl. Qed.
Lemma RE_memcpy_x44 : is_ecall 329363 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x44 : decode_any 329363 = Some (OpImm ALU_ADD 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x48 *)
Lemma RF_memcpy_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x48)%Z)) : word) = Some 3602323. Proof. vm_refl. Qed.
Lemma RE_memcpy_x48 : is_ecall 3602323 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x48 : decode_any 3602323 = Some (OpImm ALU_AND 15 13 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x4c *)
Lemma RF_memcpy_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x4c)%Z)) : word) = Some 201820771. Proof. vm_refl. Qed.
Lemma RE_memcpy_x4c : is_ecall 201820771 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x4c : decode_any 201820771 = Some (Branch BC_EQ 15 0 212, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x50 *)
Lemma RF_memcpy_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x50)%Z)) : word) = Some 33556243. Proof. vm_refl. Qed.
Lemma RE_memcpy_x50 : is_ecall 33556243 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x50 : decode_any 33556243 = Some (OpImm ALU_ADD 14 0 32, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x54 *)
Lemma RF_memcpy_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x54)%Z)) : word) = Some 48656483. Proof. vm_refl. Qed.
Lemma RE_memcpy_x54 : is_ecall 48656483 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x54 : decode_any 48656483 = Some (Branch BC_GEU 12 14 32, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x58 *)
Lemma RF_memcpy_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x58)%Z)) : word) = Some 16779027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x58 : is_ecall 16779027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x58 : decode_any 16779027 = Some (OpImm ALU_ADD 14 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x5c *)
Lemma RF_memcpy_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x5c)%Z)) : word) = Some 619083875. Proof. vm_refl. Qed.
Lemma RE_memcpy_x5c : is_ecall 619083875 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x5c : decode_any 619083875 = Some (Branch BC_GEU 12 14 592, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x60 *)
Lemma RF_memcpy_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x60)%Z)) : word) = Some 8812307. Proof. vm_refl. Qed.
Lemma RE_memcpy_x60 : is_ecall 8812307 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x60 : decode_any 8812307 = Some (OpImm ALU_AND 14 12 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x64 *)
Lemma RF_memcpy_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x64)%Z)) : word) = Some 738664035. Proof. vm_refl. Qed.
Lemma RE_memcpy_x64 : is_ecall 738664035 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x64 : decode_any 738664035 = Some (Branch BC_NE 14 0 732, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x68 *)
Lemma RF_memcpy_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x68)%Z)) : word) = Some 4618003. Proof. vm_refl. Qed.
Lemma RE_memcpy_x68 : is_ecall 4618003 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x68 : decode_any 4618003 = Some (OpImm ALU_AND 14 12 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x6c *)
Lemma RF_memcpy_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x6c)%Z)) : word) = Some 839324771. Proof. vm_refl. Qed.
Lemma RE_memcpy_x6c : is_ecall 839324771 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x6c : decode_any 839324771 = Some (Branch BC_NE 14 0 808, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x70 *)
Lemma RF_memcpy_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x70)%Z)) : word) = Some 889192559. Proof. vm_refl. Qed.
Lemma RE_memcpy_x70 : is_ecall 889192559 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x70 : decode_any 889192559 = Some (Jal 0 848, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x74 *)
Lemma RF_memcpy_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x74)%Z)) : word) = Some 370435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x74 : is_ecall 370435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x74 : decode_any 370435 = Some (Load SZ4 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x78 *)
Lemma RF_memcpy_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x78)%Z)) : word) = Some 3147795. Proof. vm_refl. Qed.
Lemma RE_memcpy_x78 : is_ecall 3147795 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x78 : decode_any 3147795 = Some (OpImm ALU_ADD 16 0 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x7c *)
Lemma RF_memcpy_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x7c)%Z)) : word) = Some 285707875. Proof. vm_refl. Qed.
Lemma RE_memcpy_x7c : is_ecall 285707875 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x7c : decode_any 285707875 = Some (Branch BC_EQ 15 16 284, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x80 *)
Lemma RF_memcpy_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x80)%Z)) : word) = Some 2099219. Proof. vm_refl. Qed.
Lemma RE_memcpy_x80 : is_ecall 2099219 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x80 : decode_any 2099219 = Some (OpImm ALU_ADD 16 0 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x84 *)
Lemma RF_memcpy_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x84)%Z)) : word) = Some 419929187. Proof. vm_refl. Qed.
Lemma RE_memcpy_x84 : is_ecall 419929187 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x84 : decode_any 419929187 = Some (Branch BC_NE 15 16 408, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x88 *)
Lemma RF_memcpy_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x88)%Z)) : word) = Some 8869779. Proof. vm_refl. Qed.
Lemma RE_memcpy_x88 : is_ecall 8869779 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x88 : decode_any 8869779 = Some (ShiftImm ALU_SRL 15 14 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x8c *)
Lemma RF_memcpy_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x8c)%Z)) : word) = Some 4293264915. Proof. vm_refl. Qed.
Lemma RE_memcpy_x8c : is_ecall 4293264915 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x8c : decode_any 4293264915 = Some (OpImm ALU_ADD 12 12 4094, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x90 *)
Lemma RF_memcpy_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x90)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x90 : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x90 : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x94 *)
Lemma RF_memcpy_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x94)%Z)) : word) = Some 16154787. Proof. vm_refl. Qed.
Lemma RE_memcpy_x94 : is_ecall 16154787 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x94 : decode_any 16154787 = Some (Store SZ1 13 15 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x98 *)
Lemma RF_memcpy_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x98)%Z)) : word) = Some 2524819. Proof. vm_refl. Qed.
Lemma RE_memcpy_x98 : is_ecall 2524819 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x98 : decode_any 2524819 = Some (OpImm ALU_ADD 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x9c *)
Lemma RF_memcpy_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x9c)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x9c : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x9c : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xa0 *)
Lemma RF_memcpy_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xa0)%Z)) : word) = Some 17827731. Proof. vm_refl. Qed.
Lemma RE_memcpy_xa0 : is_ecall 17827731 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xa0 : decode_any 17827731 = Some (OpImm ALU_ADD 15 0 17, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xa4 *)
Lemma RF_memcpy_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xa4)%Z)) : word) = Some 17258523. Proof. vm_refl. Qed.
Lemma RE_memcpy_xa4 : is_ecall 17258523 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xa4 : decode_any 17258523 = Some (ShiftImm32 ALU_SRL 16 14 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xa8 *)
Lemma RF_memcpy_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xa8)%Z)) : word) = Some 4282755203. Proof. vm_refl. Qed.
Lemma RE_memcpy_xa8 : is_ecall 4282755203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xa8 : decode_any 4282755203 = Some (Load SZ4 true 17 11 4084, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xac *)
Lemma RF_memcpy_xac : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xac)%Z)) : word) = Some 4286947971. Proof. vm_refl. Qed.
Lemma RE_memcpy_xac : is_ecall 4286947971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xac : decode_any 4286947971 = Some (Load SZ4 true 5 11 4088, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xb0 *)
Lemma RF_memcpy_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xb0)%Z)) : word) = Some 4291142403. Proof. vm_refl. Qed.
Lemma RE_memcpy_xb0 : is_ecall 4291142403 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xb0 : decode_any 4291142403 = Some (Load SZ4 true 6 11 4092, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xb4 *)
Lemma RF_memcpy_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xb4)%Z)) : word) = Some 370435. Proof. vm_refl. Qed.
Lemma RE_memcpy_xb4 : is_ecall 370435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xb4 : decode_any 370435 = Some (Load SZ4 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xb8 *)
Lemma RF_memcpy_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xb8)%Z)) : word) = Some 17339283. Proof. vm_refl. Qed.
Lemma RE_memcpy_xb8 : is_ecall 17339283 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xb8 : decode_any 17339283 = Some (ShiftImm ALU_SLL 7 17 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xbc *)
Lemma RF_memcpy_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xbc)%Z)) : word) = Some 17356955. Proof. vm_refl. Qed.
Lemma RE_memcpy_xbc : is_ecall 17356955 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xbc : decode_any 17356955 = Some (ShiftImm32 ALU_SRL 17 17 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xc0 *)
Lemma RF_memcpy_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xc0)%Z)) : word) = Some 17033267. Proof. vm_refl. Qed.
Lemma RE_memcpy_xc0 : is_ecall 17033267 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xc0 : decode_any 17033267 = Some (Op ALU_OR 16 7 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xc4 *)
Lemma RF_memcpy_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xc4)%Z)) : word) = Some 16946067. Proof. vm_refl. Qed.
Lemma RE_memcpy_xc4 : is_ecall 16946067 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xc4 : decode_any 16946067 = Some (ShiftImm ALU_SLL 7 5 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xc8 *)
Lemma RF_memcpy_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xc8)%Z)) : word) = Some 16962203. Proof. vm_refl. Qed.
Lemma RE_memcpy_xc8 : is_ecall 16962203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xc8 : decode_any 16962203 = Some (ShiftImm32 ALU_SRL 5 5 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xcc *)
Lemma RF_memcpy_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xcc)%Z)) : word) = Some 18081971. Proof. vm_refl. Qed.
Lemma RE_memcpy_xcc : is_ecall 18081971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xcc : decode_any 18081971 = Some (Op ALU_OR 17 7 17, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xd0 *)
Lemma RF_memcpy_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xd0)%Z)) : word) = Some 16978835. Proof. vm_refl. Qed.
Lemma RE_memcpy_xd0 : is_ecall 16978835 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xd0 : decode_any 16978835 = Some (ShiftImm ALU_SLL 7 6 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xd4 *)
Lemma RF_memcpy_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xd4)%Z)) : word) = Some 16995099. Proof. vm_refl. Qed.
Lemma RE_memcpy_xd4 : is_ecall 16995099 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xd4 : decode_any 16995099 = Some (ShiftImm32 ALU_SRL 6 6 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xd8 *)
Lemma RF_memcpy_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xd8)%Z)) : word) = Some 5497523. Proof. vm_refl. Qed.
Lemma RE_memcpy_xd8 : is_ecall 5497523 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xd8 : decode_any 5497523 = Some (Op ALU_OR 5 7 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xdc *)
Lemma RF_memcpy_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xdc)%Z)) : word) = Some 17240979. Proof. vm_refl. Qed.
Lemma RE_memcpy_xdc : is_ecall 17240979 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xdc : decode_any 17240979 = Some (ShiftImm ALU_SLL 7 14 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xe0 *)
Lemma RF_memcpy_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xe0)%Z)) : word) = Some 6546227. Proof. vm_refl. Qed.
Lemma RE_memcpy_xe0 : is_ecall 6546227 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xe0 : decode_any 6546227 = Some (Op ALU_OR 6 7 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xe4 *)
Lemma RF_memcpy_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xe4)%Z)) : word) = Some 4278584851. Proof. vm_refl. Qed.
Lemma RE_memcpy_xe4 : is_ecall 4278584851 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xe4 : decode_any 4278584851 = Some (OpImm ALU_ADD 12 12 4080, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xe8 *)
Lemma RF_memcpy_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xe8)%Z)) : word) = Some 17211427. Proof. vm_refl. Qed.
Lemma RE_memcpy_xe8 : is_ecall 17211427 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xe8 : decode_any 17211427 = Some (Store SZ4 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xec *)
Lemma RF_memcpy_xec : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xec)%Z)) : word) = Some 18260515. Proof. vm_refl. Qed.
Lemma RE_memcpy_xec : is_ecall 18260515 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xec : decode_any 18260515 = Some (Store SZ4 13 17 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xf0 *)
Lemma RF_memcpy_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xf0)%Z)) : word) = Some 5678115. Proof. vm_refl. Qed.
Lemma RE_memcpy_xf0 : is_ecall 5678115 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xf0 : decode_any 5678115 = Some (Store SZ4 13 5 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xf4 *)
Lemma RF_memcpy_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xf4)%Z)) : word) = Some 6727203. Proof. vm_refl. Qed.
Lemma RE_memcpy_xf4 : is_ecall 6727203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xf4 : decode_any 6727203 = Some (Store SZ4 13 6 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xf8 *)
Lemma RF_memcpy_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xf8)%Z)) : word) = Some 17204883. Proof. vm_refl. Qed.
Lemma RE_memcpy_xf8 : is_ecall 17204883 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xf8 : decode_any 17204883 = Some (OpImm ALU_ADD 13 13 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0xfc *)
Lemma RF_memcpy_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0xfc)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_xfc : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_xfc : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x100 *)
Lemma RF_memcpy_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x100)%Z)) : word) = Some 4207403747. Proof. vm_refl. Qed.
Lemma RE_memcpy_x100 : is_ecall 4207403747 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x100 : decode_any 4207403747 = Some (Branch BC_LTU 15 12 8100, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x104 *)
Lemma RF_memcpy_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x104)%Z)) : word) = Some 4280649107. Proof. vm_refl. Qed.
Lemma RE_memcpy_x104 : is_ecall 4280649107 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x104 : decode_any 4280649107 = Some (OpImm ALU_ADD 11 11 4082, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x108 *)
Lemma RF_memcpy_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x108)%Z)) : word) = Some 16779027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x108 : is_ecall 16779027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x108 : decode_any 16779027 = Some (OpImm ALU_ADD 14 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x10c *)
Lemma RF_memcpy_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x10c)%Z)) : word) = Some 4108741347. Proof. vm_refl. Qed.
Lemma RE_memcpy_x10c : is_ecall 4108741347 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x10c : decode_any 4108741347 = Some (Branch BC_LTU 12 14 8020, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x110 *)
Lemma RF_memcpy_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x110)%Z)) : word) = Some 432013423. Proof. vm_refl. Qed.
Lemma RE_memcpy_x110 : is_ecall 432013423 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x110 : decode_any 432013423 = Some (Jal 0 412, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x114 *)
Lemma RF_memcpy_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x114)%Z)) : word) = Some 329363. Proof. vm_refl. Qed.
Lemma RE_memcpy_x114 : is_ecall 329363 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x114 : decode_any 329363 = Some (OpImm ALU_ADD 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x118 *)
Lemma RF_memcpy_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x118)%Z)) : word) = Some 3504019. Proof. vm_refl. Qed.
Lemma RE_memcpy_x118 : is_ecall 3504019 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x118 : decode_any 3504019 = Some (OpImm ALU_AND 15 10 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x11c *)
Lemma RF_memcpy_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x11c)%Z)) : word) = Some 4060584675. Proof. vm_refl. Qed.
Lemma RE_memcpy_x11c : is_ecall 4060584675 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x11c : decode_any 4060584675 = Some (Branch BC_NE 15 0 7988, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x120 *)
Lemma RF_memcpy_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x120)%Z)) : word) = Some 16779027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x120 : is_ecall 16779027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x120 : decode_any 16779027 = Some (OpImm ALU_ADD 14 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x124 *)
Lemma RF_memcpy_x124 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x124)%Z)) : word) = Some 48655459. Proof. vm_refl. Qed.
Lemma RE_memcpy_x124 : is_ecall 48655459 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x124 : decode_any 48655459 = Some (Branch BC_LTU 12 14 56, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x128 *)
Lemma RF_memcpy_x128 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x128)%Z)) : word) = Some 15730451. Proof. vm_refl. Qed.
Lemma RE_memcpy_x128 : is_ecall 15730451 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x128 : decode_any 15730451 = Some (OpImm ALU_ADD 14 0 15, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x12c *)
Lemma RF_memcpy_x12c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x12c)%Z)) : word) = Some 370563. Proof. vm_refl. Qed.
Lemma RE_memcpy_x12c : is_ecall 370563 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x12c : decode_any 370563 = Some (Load SZ4 true 15 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x130 *)
Lemma RF_memcpy_x130 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x130)%Z)) : word) = Some 4564995. Proof. vm_refl. Qed.
Lemma RE_memcpy_x130 : is_ecall 4564995 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x130 : decode_any 4564995 = Some (Load SZ4 true 16 11 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x134 *)
Lemma RF_memcpy_x134 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x134)%Z)) : word) = Some 8759427. Proof. vm_refl. Qed.
Lemma RE_memcpy_x134 : is_ecall 8759427 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x134 : decode_any 8759427 = Some (Load SZ4 true 17 11 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x138 *)
Lemma RF_memcpy_x138 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x138)%Z)) : word) = Some 12952195. Proof. vm_refl. Qed.
Lemma RE_memcpy_x138 : is_ecall 12952195 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x138 : decode_any 12952195 = Some (Load SZ4 true 5 11 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x13c *)
Lemma RF_memcpy_x13c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x13c)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x13c : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x13c : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x140 *)
Lemma RF_memcpy_x140 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x140)%Z)) : word) = Some 4278584851. Proof. vm_refl. Qed.
Lemma RE_memcpy_x140 : is_ecall 4278584851 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x140 : decode_any 4278584851 = Some (OpImm ALU_ADD 12 12 4080, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x144 *)
Lemma RF_memcpy_x144 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x144)%Z)) : word) = Some 16162851. Proof. vm_refl. Qed.
Lemma RE_memcpy_x144 : is_ecall 16162851 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x144 : decode_any 16162851 = Some (Store SZ4 13 15 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x148 *)
Lemma RF_memcpy_x148 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x148)%Z)) : word) = Some 17211939. Proof. vm_refl. Qed.
Lemma RE_memcpy_x148 : is_ecall 17211939 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x148 : decode_any 17211939 = Some (Store SZ4 13 16 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x14c *)
Lemma RF_memcpy_x14c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x14c)%Z)) : word) = Some 18261027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x14c : is_ecall 18261027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x14c : decode_any 18261027 = Some (Store SZ4 13 17 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x150 *)
Lemma RF_memcpy_x150 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x150)%Z)) : word) = Some 5678627. Proof. vm_refl. Qed.
Lemma RE_memcpy_x150 : is_ecall 5678627 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x150 : decode_any 5678627 = Some (Store SZ4 13 5 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x154 *)
Lemma RF_memcpy_x154 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x154)%Z)) : word) = Some 17204883. Proof. vm_refl. Qed.
Lemma RE_memcpy_x154 : is_ecall 17204883 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x154 : decode_any 17204883 = Some (OpImm ALU_ADD 13 13 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x158 *)
Lemma RF_memcpy_x158 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x158)%Z)) : word) = Some 4240927459. Proof. vm_refl. Qed.
Lemma RE_memcpy_x158 : is_ecall 4240927459 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x158 : decode_any 4240927459 = Some (Branch BC_LTU 14 12 8148, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x15c *)
Lemma RF_memcpy_x15c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x15c)%Z)) : word) = Some 8390419. Proof. vm_refl. Qed.
Lemma RE_memcpy_x15c : is_ecall 8390419 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x15c : decode_any 8390419 = Some (OpImm ALU_ADD 14 0 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x160 *)
Lemma RF_memcpy_x160 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x160)%Z)) : word) = Some 15101539. Proof. vm_refl. Qed.
Lemma RE_memcpy_x160 : is_ecall 15101539 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x160 : decode_any 15101539 = Some (Branch BC_LTU 12 14 28, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x164 *)
Lemma RF_memcpy_x164 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x164)%Z)) : word) = Some 370435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x164 : is_ecall 370435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x164 : decode_any 370435 = Some (Load SZ4 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x168 *)
Lemma RF_memcpy_x168 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x168)%Z)) : word) = Some 4564867. Proof. vm_refl. Qed.
Lemma RE_memcpy_x168 : is_ecall 4564867 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x168 : decode_any 4564867 = Some (Load SZ4 true 15 11 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x16c *)
Lemma RF_memcpy_x16c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x16c)%Z)) : word) = Some 15114275. Proof. vm_refl. Qed.
Lemma RE_memcpy_x16c : is_ecall 15114275 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x16c : decode_any 15114275 = Some (Store SZ4 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x170 *)
Lemma RF_memcpy_x170 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x170)%Z)) : word) = Some 16163363. Proof. vm_refl. Qed.
Lemma RE_memcpy_x170 : is_ecall 16163363 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x170 : decode_any 16163363 = Some (Store SZ4 13 15 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x174 *)
Lemma RF_memcpy_x174 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x174)%Z)) : word) = Some 8816275. Proof. vm_refl. Qed.
Lemma RE_memcpy_x174 : is_ecall 8816275 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x174 : decode_any 8816275 = Some (OpImm ALU_ADD 13 13 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x178 *)
Lemma RF_memcpy_x178 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x178)%Z)) : word) = Some 8750483. Proof. vm_refl. Qed.
Lemma RE_memcpy_x178 : is_ecall 8750483 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x178 : decode_any 8750483 = Some (OpImm ALU_ADD 11 11 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x17c *)
Lemma RF_memcpy_x17c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x17c)%Z)) : word) = Some 4618003. Proof. vm_refl. Qed.
Lemma RE_memcpy_x17c : is_ecall 4618003 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x17c : decode_any 4618003 = Some (OpImm ALU_AND 14 12 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x180 *)
Lemma RF_memcpy_x180 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x180)%Z)) : word) = Some 604438627. Proof. vm_refl. Qed.
Lemma RE_memcpy_x180 : is_ecall 604438627 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x180 : decode_any 604438627 = Some (Branch BC_EQ 14 0 576, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x184 *)
Lemma RF_memcpy_x184 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x184)%Z)) : word) = Some 370435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x184 : is_ecall 370435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x184 : decode_any 370435 = Some (Load SZ4 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x188 *)
Lemma RF_memcpy_x188 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x188)%Z)) : word) = Some 4556179. Proof. vm_refl. Qed.
Lemma RE_memcpy_x188 : is_ecall 4556179 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x188 : decode_any 4556179 = Some (OpImm ALU_ADD 11 11 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x18c *)
Lemma RF_memcpy_x18c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x18c)%Z)) : word) = Some 15114275. Proof. vm_refl. Qed.
Lemma RE_memcpy_x18c : is_ecall 15114275 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x18c : decode_any 15114275 = Some (Store SZ4 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x190 *)
Lemma RF_memcpy_x190 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x190)%Z)) : word) = Some 4621971. Proof. vm_refl. Qed.
Lemma RE_memcpy_x190 : is_ecall 4621971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x190 : decode_any 4621971 = Some (OpImm ALU_ADD 13 13 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x194 *)
Lemma RF_memcpy_x194 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x194)%Z)) : word) = Some 583008367. Proof. vm_refl. Qed.
Lemma RE_memcpy_x194 : is_ecall 583008367 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x194 : decode_any 583008367 = Some (Jal 0 556, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x198 *)
Lemma RF_memcpy_x198 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x198)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x198 : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x198 : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x19c *)
Lemma RF_memcpy_x19c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x19c)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_memcpy_x19c : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x19c : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1a0 *)
Lemma RF_memcpy_x1a0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1a0)%Z)) : word) = Some 4294313491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1a0 : is_ecall 4294313491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1a0 : decode_any 4294313491 = Some (OpImm ALU_ADD 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1a4 *)
Lemma RF_memcpy_x1a4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1a4)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1a4 : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1a4 : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1a8 *)
Lemma RF_memcpy_x1a8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1a8)%Z)) : word) = Some 18876307. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1a8 : is_ecall 18876307 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1a8 : decode_any 18876307 = Some (OpImm ALU_ADD 15 0 18, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1ac *)
Lemma RF_memcpy_x1ac : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1ac)%Z)) : word) = Some 8869915. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1ac : is_ecall 8869915 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1ac : decode_any 8869915 = Some (ShiftImm32 ALU_SRL 16 14 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1b0 *)
Lemma RF_memcpy_x1b0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1b0)%Z)) : word) = Some 4282755203. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1b0 : is_ecall 4282755203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1b0 : decode_any 4282755203 = Some (Load SZ4 true 17 11 4084, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1b4 *)
Lemma RF_memcpy_x1b4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1b4)%Z)) : word) = Some 4286947971. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1b4 : is_ecall 4286947971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1b4 : decode_any 4286947971 = Some (Load SZ4 true 5 11 4088, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1b8 *)
Lemma RF_memcpy_x1b8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1b8)%Z)) : word) = Some 4291142403. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1b8 : is_ecall 4291142403 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1b8 : decode_any 4291142403 = Some (Load SZ4 true 6 11 4092, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1bc *)
Lemma RF_memcpy_x1bc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1bc)%Z)) : word) = Some 370435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1bc : is_ecall 370435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1bc : decode_any 370435 = Some (Load SZ4 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1c0 *)
Lemma RF_memcpy_x1c0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1c0)%Z)) : word) = Some 25727891. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1c0 : is_ecall 25727891 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1c0 : decode_any 25727891 = Some (ShiftImm ALU_SLL 7 17 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1c4 *)
Lemma RF_memcpy_x1c4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1c4)%Z)) : word) = Some 8968347. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1c4 : is_ecall 8968347 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1c4 : decode_any 8968347 = Some (ShiftImm32 ALU_SRL 17 17 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1c8 *)
Lemma RF_memcpy_x1c8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1c8)%Z)) : word) = Some 17033267. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1c8 : is_ecall 17033267 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1c8 : decode_any 17033267 = Some (Op ALU_OR 16 7 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1cc *)
Lemma RF_memcpy_x1cc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1cc)%Z)) : word) = Some 25334675. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1cc : is_ecall 25334675 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1cc : decode_any 25334675 = Some (ShiftImm ALU_SLL 7 5 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1d0 *)
Lemma RF_memcpy_x1d0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1d0)%Z)) : word) = Some 8573595. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1d0 : is_ecall 8573595 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1d0 : decode_any 8573595 = Some (ShiftImm32 ALU_SRL 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1d4 *)
Lemma RF_memcpy_x1d4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1d4)%Z)) : word) = Some 18081971. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1d4 : is_ecall 18081971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1d4 : decode_any 18081971 = Some (Op ALU_OR 17 7 17, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1d8 *)
Lemma RF_memcpy_x1d8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1d8)%Z)) : word) = Some 25367443. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1d8 : is_ecall 25367443 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1d8 : decode_any 25367443 = Some (ShiftImm ALU_SLL 7 6 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1dc *)
Lemma RF_memcpy_x1dc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1dc)%Z)) : word) = Some 8606491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1dc : is_ecall 8606491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1dc : decode_any 8606491 = Some (ShiftImm32 ALU_SRL 6 6 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1e0 *)
Lemma RF_memcpy_x1e0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1e0)%Z)) : word) = Some 5497523. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1e0 : is_ecall 5497523 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1e0 : decode_any 5497523 = Some (Op ALU_OR 5 7 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1e4 *)
Lemma RF_memcpy_x1e4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1e4)%Z)) : word) = Some 25629587. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1e4 : is_ecall 25629587 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1e4 : decode_any 25629587 = Some (ShiftImm ALU_SLL 7 14 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1e8 *)
Lemma RF_memcpy_x1e8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1e8)%Z)) : word) = Some 6546227. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1e8 : is_ecall 6546227 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1e8 : decode_any 6546227 = Some (Op ALU_OR 6 7 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1ec *)
Lemma RF_memcpy_x1ec : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1ec)%Z)) : word) = Some 4278584851. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1ec : is_ecall 4278584851 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1ec : decode_any 4278584851 = Some (OpImm ALU_ADD 12 12 4080, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1f0 *)
Lemma RF_memcpy_x1f0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1f0)%Z)) : word) = Some 17211427. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1f0 : is_ecall 17211427 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1f0 : decode_any 17211427 = Some (Store SZ4 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1f4 *)
Lemma RF_memcpy_x1f4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1f4)%Z)) : word) = Some 18260515. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1f4 : is_ecall 18260515 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1f4 : decode_any 18260515 = Some (Store SZ4 13 17 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1f8 *)
Lemma RF_memcpy_x1f8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1f8)%Z)) : word) = Some 5678115. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1f8 : is_ecall 5678115 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1f8 : decode_any 5678115 = Some (Store SZ4 13 5 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x1fc *)
Lemma RF_memcpy_x1fc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x1fc)%Z)) : word) = Some 6727203. Proof. vm_refl. Qed.
Lemma RE_memcpy_x1fc : is_ecall 6727203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x1fc : decode_any 6727203 = Some (Store SZ4 13 6 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x200 *)
Lemma RF_memcpy_x200 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x200)%Z)) : word) = Some 17204883. Proof. vm_refl. Qed.
Lemma RE_memcpy_x200 : is_ecall 17204883 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x200 : decode_any 17204883 = Some (OpImm ALU_ADD 13 13 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x204 *)
Lemma RF_memcpy_x204 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x204)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x204 : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x204 : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x208 *)
Lemma RF_memcpy_x208 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x208)%Z)) : word) = Some 4207403747. Proof. vm_refl. Qed.
Lemma RE_memcpy_x208 : is_ecall 4207403747 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x208 : decode_any 4207403747 = Some (Branch BC_LTU 15 12 8100, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x20c *)
Lemma RF_memcpy_x20c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x20c)%Z)) : word) = Some 4279600531. Proof. vm_refl. Qed.
Lemma RE_memcpy_x20c : is_ecall 4279600531 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x20c : decode_any 4279600531 = Some (OpImm ALU_ADD 11 11 4081, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x210 *)
Lemma RF_memcpy_x210 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x210)%Z)) : word) = Some 16779027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x210 : is_ecall 16779027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x210 : decode_any 16779027 = Some (OpImm ALU_ADD 14 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x214 *)
Lemma RF_memcpy_x214 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x214)%Z)) : word) = Some 3840304867. Proof. vm_refl. Qed.
Lemma RE_memcpy_x214 : is_ecall 3840304867 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x214 : decode_any 3840304867 = Some (Branch BC_LTU 12 14 7756, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x218 *)
Lemma RF_memcpy_x218 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x218)%Z)) : word) = Some 155189359. Proof. vm_refl. Qed.
Lemma RE_memcpy_x218 : is_ecall 155189359 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x218 : decode_any 155189359 = Some (Jal 0 148, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x21c *)
Lemma RF_memcpy_x21c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x21c)%Z)) : word) = Some 8869779. Proof. vm_refl. Qed.
Lemma RE_memcpy_x21c : is_ecall 8869779 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x21c : decode_any 8869779 = Some (ShiftImm ALU_SRL 15 14 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x220 *)
Lemma RF_memcpy_x220 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x220)%Z)) : word) = Some 17258515. Proof. vm_refl. Qed.
Lemma RE_memcpy_x220 : is_ecall 17258515 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x220 : decode_any 17258515 = Some (ShiftImm ALU_SRL 16 14 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x224 *)
Lemma RF_memcpy_x224 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x224)%Z)) : word) = Some 4292216339. Proof. vm_refl. Qed.
Lemma RE_memcpy_x224 : is_ecall 4292216339 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x224 : decode_any 4292216339 = Some (OpImm ALU_ADD 12 12 4093, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x228 *)
Lemma RF_memcpy_x228 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x228)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x228 : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x228 : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x22c *)
Lemma RF_memcpy_x22c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x22c)%Z)) : word) = Some 16154787. Proof. vm_refl. Qed.
Lemma RE_memcpy_x22c : is_ecall 16154787 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x22c : decode_any 16154787 = Some (Store SZ1 13 15 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x230 *)
Lemma RF_memcpy_x230 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x230)%Z)) : word) = Some 17203491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x230 : is_ecall 17203491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x230 : decode_any 17203491 = Some (Store SZ1 13 16 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x234 *)
Lemma RF_memcpy_x234 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x234)%Z)) : word) = Some 3573395. Proof. vm_refl. Qed.
Lemma RE_memcpy_x234 : is_ecall 3573395 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x234 : decode_any 3573395 = Some (OpImm ALU_ADD 13 13 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x238 *)
Lemma RF_memcpy_x238 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x238)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x238 : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x238 : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x23c *)
Lemma RF_memcpy_x23c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x23c)%Z)) : word) = Some 16779155. Proof. vm_refl. Qed.
Lemma RE_memcpy_x23c : is_ecall 16779155 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x23c : decode_any 16779155 = Some (OpImm ALU_ADD 15 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x240 *)
Lemma RF_memcpy_x240 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x240)%Z)) : word) = Some 25647131. Proof. vm_refl. Qed.
Lemma RE_memcpy_x240 : is_ecall 25647131 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x240 : decode_any 25647131 = Some (ShiftImm32 ALU_SRL 16 14 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x244 *)
Lemma RF_memcpy_x244 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x244)%Z)) : word) = Some 4282755203. Proof. vm_refl. Qed.
Lemma RE_memcpy_x244 : is_ecall 4282755203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x244 : decode_any 4282755203 = Some (Load SZ4 true 17 11 4084, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x248 *)
Lemma RF_memcpy_x248 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x248)%Z)) : word) = Some 4286947971. Proof. vm_refl. Qed.
Lemma RE_memcpy_x248 : is_ecall 4286947971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x248 : decode_any 4286947971 = Some (Load SZ4 true 5 11 4088, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x24c *)
Lemma RF_memcpy_x24c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x24c)%Z)) : word) = Some 4291142403. Proof. vm_refl. Qed.
Lemma RE_memcpy_x24c : is_ecall 4291142403 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x24c : decode_any 4291142403 = Some (Load SZ4 true 6 11 4092, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x250 *)
Lemma RF_memcpy_x250 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x250)%Z)) : word) = Some 370435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x250 : is_ecall 370435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x250 : decode_any 370435 = Some (Load SZ4 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x254 *)
Lemma RF_memcpy_x254 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x254)%Z)) : word) = Some 8950675. Proof. vm_refl. Qed.
Lemma RE_memcpy_x254 : is_ecall 8950675 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x254 : decode_any 8950675 = Some (ShiftImm ALU_SLL 7 17 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x258 *)
Lemma RF_memcpy_x258 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x258)%Z)) : word) = Some 25745563. Proof. vm_refl. Qed.
Lemma RE_memcpy_x258 : is_ecall 25745563 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x258 : decode_any 25745563 = Some (ShiftImm32 ALU_SRL 17 17 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x25c *)
Lemma RF_memcpy_x25c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x25c)%Z)) : word) = Some 17033267. Proof. vm_refl. Qed.
Lemma RE_memcpy_x25c : is_ecall 17033267 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x25c : decode_any 17033267 = Some (Op ALU_OR 16 7 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x260 *)
Lemma RF_memcpy_x260 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x260)%Z)) : word) = Some 8557459. Proof. vm_refl. Qed.
Lemma RE_memcpy_x260 : is_ecall 8557459 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x260 : decode_any 8557459 = Some (ShiftImm ALU_SLL 7 5 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x264 *)
Lemma RF_memcpy_x264 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x264)%Z)) : word) = Some 25350811. Proof. vm_refl. Qed.
Lemma RE_memcpy_x264 : is_ecall 25350811 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x264 : decode_any 25350811 = Some (ShiftImm32 ALU_SRL 5 5 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x268 *)
Lemma RF_memcpy_x268 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x268)%Z)) : word) = Some 18081971. Proof. vm_refl. Qed.
Lemma RE_memcpy_x268 : is_ecall 18081971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x268 : decode_any 18081971 = Some (Op ALU_OR 17 7 17, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x26c *)
Lemma RF_memcpy_x26c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x26c)%Z)) : word) = Some 8590227. Proof. vm_refl. Qed.
Lemma RE_memcpy_x26c : is_ecall 8590227 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x26c : decode_any 8590227 = Some (ShiftImm ALU_SLL 7 6 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x270 *)
Lemma RF_memcpy_x270 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x270)%Z)) : word) = Some 25383707. Proof. vm_refl. Qed.
Lemma RE_memcpy_x270 : is_ecall 25383707 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x270 : decode_any 25383707 = Some (ShiftImm32 ALU_SRL 6 6 24, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x274 *)
Lemma RF_memcpy_x274 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x274)%Z)) : word) = Some 5497523. Proof. vm_refl. Qed.
Lemma RE_memcpy_x274 : is_ecall 5497523 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x274 : decode_any 5497523 = Some (Op ALU_OR 5 7 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x278 *)
Lemma RF_memcpy_x278 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x278)%Z)) : word) = Some 8852371. Proof. vm_refl. Qed.
Lemma RE_memcpy_x278 : is_ecall 8852371 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x278 : decode_any 8852371 = Some (ShiftImm ALU_SLL 7 14 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x27c *)
Lemma RF_memcpy_x27c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x27c)%Z)) : word) = Some 6546227. Proof. vm_refl. Qed.
Lemma RE_memcpy_x27c : is_ecall 6546227 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x27c : decode_any 6546227 = Some (Op ALU_OR 6 7 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x280 *)
Lemma RF_memcpy_x280 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x280)%Z)) : word) = Some 4278584851. Proof. vm_refl. Qed.
Lemma RE_memcpy_x280 : is_ecall 4278584851 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x280 : decode_any 4278584851 = Some (OpImm ALU_ADD 12 12 4080, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x284 *)
Lemma RF_memcpy_x284 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x284)%Z)) : word) = Some 17211427. Proof. vm_refl. Qed.
Lemma RE_memcpy_x284 : is_ecall 17211427 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x284 : decode_any 17211427 = Some (Store SZ4 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x288 *)
Lemma RF_memcpy_x288 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x288)%Z)) : word) = Some 18260515. Proof. vm_refl. Qed.
Lemma RE_memcpy_x288 : is_ecall 18260515 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x288 : decode_any 18260515 = Some (Store SZ4 13 17 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x28c *)
Lemma RF_memcpy_x28c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x28c)%Z)) : word) = Some 5678115. Proof. vm_refl. Qed.
Lemma RE_memcpy_x28c : is_ecall 5678115 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x28c : decode_any 5678115 = Some (Store SZ4 13 5 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x290 *)
Lemma RF_memcpy_x290 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x290)%Z)) : word) = Some 6727203. Proof. vm_refl. Qed.
Lemma RE_memcpy_x290 : is_ecall 6727203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x290 : decode_any 6727203 = Some (Store SZ4 13 6 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x294 *)
Lemma RF_memcpy_x294 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x294)%Z)) : word) = Some 17204883. Proof. vm_refl. Qed.
Lemma RE_memcpy_x294 : is_ecall 17204883 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x294 : decode_any 17204883 = Some (OpImm ALU_ADD 13 13 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x298 *)
Lemma RF_memcpy_x298 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x298)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x298 : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x298 : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x29c *)
Lemma RF_memcpy_x29c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x29c)%Z)) : word) = Some 4207403747. Proof. vm_refl. Qed.
Lemma RE_memcpy_x29c : is_ecall 4207403747 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x29c : decode_any 4207403747 = Some (Branch BC_LTU 15 12 8100, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2a0 *)
Lemma RF_memcpy_x2a0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2a0)%Z)) : word) = Some 4281697683. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2a0 : is_ecall 4281697683 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2a0 : decode_any 4281697683 = Some (OpImm ALU_ADD 11 11 4083, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2a4 *)
Lemma RF_memcpy_x2a4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2a4)%Z)) : word) = Some 16779027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2a4 : is_ecall 16779027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2a4 : decode_any 16779027 = Some (OpImm ALU_ADD 14 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2a8 *)
Lemma RF_memcpy_x2a8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2a8)%Z)) : word) = Some 3672534243. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2a8 : is_ecall 3672534243 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2a8 : decode_any 3672534243 = Some (Branch BC_LTU 12 14 7608, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2ac *)
Lemma RF_memcpy_x2ac : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2ac)%Z)) : word) = Some 378627. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2ac : is_ecall 378627 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2ac : decode_any 378627 = Some (Load SZ1 false 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2b0 *)
Lemma RF_memcpy_x2b0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2b0)%Z)) : word) = Some 1427331. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2b0 : is_ecall 1427331 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2b0 : decode_any 1427331 = Some (Load SZ1 false 15 11 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2b4 *)
Lemma RF_memcpy_x2b4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2b4)%Z)) : word) = Some 2476035. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2b4 : is_ecall 2476035 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2b4 : decode_any 2476035 = Some (Load SZ1 false 16 11 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2b8 *)
Lemma RF_memcpy_x2b8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2b8)%Z)) : word) = Some 3524739. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2b8 : is_ecall 3524739 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2b8 : decode_any 3524739 = Some (Load SZ1 false 17 11 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2bc *)
Lemma RF_memcpy_x2bc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2bc)%Z)) : word) = Some 4571779. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2bc : is_ecall 4571779 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2bc : decode_any 4571779 = Some (Load SZ1 false 5 11 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2c0 *)
Lemma RF_memcpy_x2c0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2c0)%Z)) : word) = Some 5620483. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2c0 : is_ecall 5620483 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2c0 : decode_any 5620483 = Some (Load SZ1 false 6 11 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2c4 *)
Lemma RF_memcpy_x2c4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2c4)%Z)) : word) = Some 6669187. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2c4 : is_ecall 6669187 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2c4 : decode_any 6669187 = Some (Load SZ1 false 7 11 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2c8 *)
Lemma RF_memcpy_x2c8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2c8)%Z)) : word) = Some 7720451. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2c8 : is_ecall 7720451 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2c8 : decode_any 7720451 = Some (Load SZ1 false 28 11 7, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2cc *)
Lemma RF_memcpy_x2cc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2cc)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2cc : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2cc : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2d0 *)
Lemma RF_memcpy_x2d0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2d0)%Z)) : word) = Some 16154787. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2d0 : is_ecall 16154787 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2d0 : decode_any 16154787 = Some (Store SZ1 13 15 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2d4 *)
Lemma RF_memcpy_x2d4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2d4)%Z)) : word) = Some 17203491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2d4 : is_ecall 17203491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2d4 : decode_any 17203491 = Some (Store SZ1 13 16 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2d8 *)
Lemma RF_memcpy_x2d8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2d8)%Z)) : word) = Some 18252195. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2d8 : is_ecall 18252195 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2d8 : decode_any 18252195 = Some (Store SZ1 13 17 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2dc *)
Lemma RF_memcpy_x2dc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2dc)%Z)) : word) = Some 8767235. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2dc : is_ecall 8767235 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2dc : decode_any 8767235 = Some (Load SZ1 false 14 11 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2e0 *)
Lemma RF_memcpy_x2e0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2e0)%Z)) : word) = Some 9815939. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2e0 : is_ecall 9815939 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2e0 : decode_any 9815939 = Some (Load SZ1 false 15 11 9, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2e4 *)
Lemma RF_memcpy_x2e4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2e4)%Z)) : word) = Some 10864643. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2e4 : is_ecall 10864643 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2e4 : decode_any 10864643 = Some (Load SZ1 false 16 11 10, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2e8 *)
Lemma RF_memcpy_x2e8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2e8)%Z)) : word) = Some 11913347. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2e8 : is_ecall 11913347 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2e8 : decode_any 11913347 = Some (Load SZ1 false 17 11 11, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2ec *)
Lemma RF_memcpy_x2ec : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2ec)%Z)) : word) = Some 5669411. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2ec : is_ecall 5669411 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2ec : decode_any 5669411 = Some (Store SZ1 13 5 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2f0 *)
Lemma RF_memcpy_x2f0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2f0)%Z)) : word) = Some 6718115. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2f0 : is_ecall 6718115 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2f0 : decode_any 6718115 = Some (Store SZ1 13 6 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2f4 *)
Lemma RF_memcpy_x2f4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2f4)%Z)) : word) = Some 7766819. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2f4 : is_ecall 7766819 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2f4 : decode_any 7766819 = Some (Store SZ1 13 7 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2f8 *)
Lemma RF_memcpy_x2f8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2f8)%Z)) : word) = Some 29787043. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2f8 : is_ecall 29787043 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2f8 : decode_any 29787043 = Some (Store SZ1 13 28 7, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x2fc *)
Lemma RF_memcpy_x2fc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x2fc)%Z)) : word) = Some 12960387. Proof. vm_refl. Qed.
Lemma RE_memcpy_x2fc : is_ecall 12960387 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x2fc : decode_any 12960387 = Some (Load SZ1 false 5 11 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x300 *)
Lemma RF_memcpy_x300 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x300)%Z)) : word) = Some 14009091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x300 : is_ecall 14009091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x300 : decode_any 14009091 = Some (Load SZ1 false 6 11 13, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x304 *)
Lemma RF_memcpy_x304 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x304)%Z)) : word) = Some 15057795. Proof. vm_refl. Qed.
Lemma RE_memcpy_x304 : is_ecall 15057795 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x304 : decode_any 15057795 = Some (Load SZ1 false 7 11 14, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x308 *)
Lemma RF_memcpy_x308 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x308)%Z)) : word) = Some 16109059. Proof. vm_refl. Qed.
Lemma RE_memcpy_x308 : is_ecall 16109059 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x308 : decode_any 16109059 = Some (Load SZ1 false 28 11 15, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x30c *)
Lemma RF_memcpy_x30c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x30c)%Z)) : word) = Some 17139091. Proof. vm_refl. Qed.
Lemma RE_memcpy_x30c : is_ecall 17139091 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x30c : decode_any 17139091 = Some (OpImm ALU_ADD 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x310 *)
Lemma RF_memcpy_x310 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x310)%Z)) : word) = Some 15107107. Proof. vm_refl. Qed.
Lemma RE_memcpy_x310 : is_ecall 15107107 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x310 : decode_any 15107107 = Some (Store SZ1 13 14 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x314 *)
Lemma RF_memcpy_x314 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x314)%Z)) : word) = Some 16155811. Proof. vm_refl. Qed.
Lemma RE_memcpy_x314 : is_ecall 16155811 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x314 : decode_any 16155811 = Some (Store SZ1 13 15 9, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x318 *)
Lemma RF_memcpy_x318 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x318)%Z)) : word) = Some 17204515. Proof. vm_refl. Qed.
Lemma RE_memcpy_x318 : is_ecall 17204515 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x318 : decode_any 17204515 = Some (Store SZ1 13 16 10, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x31c *)
Lemma RF_memcpy_x31c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x31c)%Z)) : word) = Some 18253219. Proof. vm_refl. Qed.
Lemma RE_memcpy_x31c : is_ecall 18253219 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x31c : decode_any 18253219 = Some (Store SZ1 13 17 11, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x320 *)
Lemma RF_memcpy_x320 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x320)%Z)) : word) = Some 17205011. Proof. vm_refl. Qed.
Lemma RE_memcpy_x320 : is_ecall 17205011 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x320 : decode_any 17205011 = Some (OpImm ALU_ADD 14 13 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x324 *)
Lemma RF_memcpy_x324 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x324)%Z)) : word) = Some 5670435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x324 : is_ecall 5670435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x324 : decode_any 5670435 = Some (Store SZ1 13 5 12, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x328 *)
Lemma RF_memcpy_x328 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x328)%Z)) : word) = Some 6719139. Proof. vm_refl. Qed.
Lemma RE_memcpy_x328 : is_ecall 6719139 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x328 : decode_any 6719139 = Some (Store SZ1 13 6 13, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x32c *)
Lemma RF_memcpy_x32c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x32c)%Z)) : word) = Some 7767843. Proof. vm_refl. Qed.
Lemma RE_memcpy_x32c : is_ecall 7767843 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x32c : decode_any 7767843 = Some (Store SZ1 13 7 14, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x330 *)
Lemma RF_memcpy_x330 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x330)%Z)) : word) = Some 29788067. Proof. vm_refl. Qed.
Lemma RE_memcpy_x330 : is_ecall 29788067 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x330 : decode_any 29788067 = Some (Store SZ1 13 28 15, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x334 *)
Lemma RF_memcpy_x334 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x334)%Z)) : word) = Some 460435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x334 : is_ecall 460435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x334 : decode_any 460435 = Some (OpImm ALU_ADD 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x338 *)
Lemma RF_memcpy_x338 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x338)%Z)) : word) = Some 8812307. Proof. vm_refl. Qed.
Lemma RE_memcpy_x338 : is_ecall 8812307 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x338 : decode_any 8812307 = Some (OpImm ALU_AND 14 12 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x33c *)
Lemma RF_memcpy_x33c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x33c)%Z)) : word) = Some 3523675875. Proof. vm_refl. Qed.
Lemma RE_memcpy_x33c : is_ecall 3523675875 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x33c : decode_any 3523675875 = Some (Branch BC_EQ 14 0 7468, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x340 *)
Lemma RF_memcpy_x340 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x340)%Z)) : word) = Some 378627. Proof. vm_refl. Qed.
Lemma RE_memcpy_x340 : is_ecall 378627 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x340 : decode_any 378627 = Some (Load SZ1 false 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x344 *)
Lemma RF_memcpy_x344 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x344)%Z)) : word) = Some 1427331. Proof. vm_refl. Qed.
Lemma RE_memcpy_x344 : is_ecall 1427331 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x344 : decode_any 1427331 = Some (Load SZ1 false 15 11 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x348 *)
Lemma RF_memcpy_x348 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x348)%Z)) : word) = Some 2476035. Proof. vm_refl. Qed.
Lemma RE_memcpy_x348 : is_ecall 2476035 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x348 : decode_any 2476035 = Some (Load SZ1 false 16 11 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x34c *)
Lemma RF_memcpy_x34c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x34c)%Z)) : word) = Some 3524739. Proof. vm_refl. Qed.
Lemma RE_memcpy_x34c : is_ecall 3524739 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x34c : decode_any 3524739 = Some (Load SZ1 false 17 11 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x350 *)
Lemma RF_memcpy_x350 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x350)%Z)) : word) = Some 4571779. Proof. vm_refl. Qed.
Lemma RE_memcpy_x350 : is_ecall 4571779 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x350 : decode_any 4571779 = Some (Load SZ1 false 5 11 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x354 *)
Lemma RF_memcpy_x354 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x354)%Z)) : word) = Some 5620483. Proof. vm_refl. Qed.
Lemma RE_memcpy_x354 : is_ecall 5620483 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x354 : decode_any 5620483 = Some (Load SZ1 false 6 11 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x358 *)
Lemma RF_memcpy_x358 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x358)%Z)) : word) = Some 6669187. Proof. vm_refl. Qed.
Lemma RE_memcpy_x358 : is_ecall 6669187 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x358 : decode_any 6669187 = Some (Load SZ1 false 7 11 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x35c *)
Lemma RF_memcpy_x35c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x35c)%Z)) : word) = Some 7720451. Proof. vm_refl. Qed.
Lemma RE_memcpy_x35c : is_ecall 7720451 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x35c : decode_any 7720451 = Some (Load SZ1 false 28 11 7, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x360 *)
Lemma RF_memcpy_x360 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x360)%Z)) : word) = Some 8750483. Proof. vm_refl. Qed.
Lemma RE_memcpy_x360 : is_ecall 8750483 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x360 : decode_any 8750483 = Some (OpImm ALU_ADD 11 11 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x364 *)
Lemma RF_memcpy_x364 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x364)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x364 : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x364 : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x368 *)
Lemma RF_memcpy_x368 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x368)%Z)) : word) = Some 16154787. Proof. vm_refl. Qed.
Lemma RE_memcpy_x368 : is_ecall 16154787 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x368 : decode_any 16154787 = Some (Store SZ1 13 15 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x36c *)
Lemma RF_memcpy_x36c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x36c)%Z)) : word) = Some 17203491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x36c : is_ecall 17203491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x36c : decode_any 17203491 = Some (Store SZ1 13 16 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x370 *)
Lemma RF_memcpy_x370 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x370)%Z)) : word) = Some 18252195. Proof. vm_refl. Qed.
Lemma RE_memcpy_x370 : is_ecall 18252195 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x370 : decode_any 18252195 = Some (Store SZ1 13 17 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x374 *)
Lemma RF_memcpy_x374 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x374)%Z)) : word) = Some 8816403. Proof. vm_refl. Qed.
Lemma RE_memcpy_x374 : is_ecall 8816403 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x374 : decode_any 8816403 = Some (OpImm ALU_ADD 14 13 8, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x378 *)
Lemma RF_memcpy_x378 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x378)%Z)) : word) = Some 5669411. Proof. vm_refl. Qed.
Lemma RE_memcpy_x378 : is_ecall 5669411 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x378 : decode_any 5669411 = Some (Store SZ1 13 5 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x37c *)
Lemma RF_memcpy_x37c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x37c)%Z)) : word) = Some 6718115. Proof. vm_refl. Qed.
Lemma RE_memcpy_x37c : is_ecall 6718115 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x37c : decode_any 6718115 = Some (Store SZ1 13 6 5, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x380 *)
Lemma RF_memcpy_x380 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x380)%Z)) : word) = Some 7766819. Proof. vm_refl. Qed.
Lemma RE_memcpy_x380 : is_ecall 7766819 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x380 : decode_any 7766819 = Some (Store SZ1 13 7 6, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x384 *)
Lemma RF_memcpy_x384 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x384)%Z)) : word) = Some 29787043. Proof. vm_refl. Qed.
Lemma RE_memcpy_x384 : is_ecall 29787043 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x384 : decode_any 29787043 = Some (Store SZ1 13 28 7, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x388 *)
Lemma RF_memcpy_x388 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x388)%Z)) : word) = Some 460435. Proof. vm_refl. Qed.
Lemma RE_memcpy_x388 : is_ecall 460435 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x388 : decode_any 460435 = Some (OpImm ALU_ADD 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x38c *)
Lemma RF_memcpy_x38c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x38c)%Z)) : word) = Some 4618003. Proof. vm_refl. Qed.
Lemma RE_memcpy_x38c : is_ecall 4618003 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x38c : decode_any 4618003 = Some (OpImm ALU_AND 14 12 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x390 *)
Lemma RF_memcpy_x390 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x390)%Z)) : word) = Some 34015331. Proof. vm_refl. Qed.
Lemma RE_memcpy_x390 : is_ecall 34015331 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x390 : decode_any 34015331 = Some (Branch BC_EQ 14 0 48, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x394 *)
Lemma RF_memcpy_x394 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x394)%Z)) : word) = Some 378627. Proof. vm_refl. Qed.
Lemma RE_memcpy_x394 : is_ecall 378627 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x394 : decode_any 378627 = Some (Load SZ1 false 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x398 *)
Lemma RF_memcpy_x398 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x398)%Z)) : word) = Some 1427331. Proof. vm_refl. Qed.
Lemma RE_memcpy_x398 : is_ecall 1427331 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x398 : decode_any 1427331 = Some (Load SZ1 false 15 11 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x39c *)
Lemma RF_memcpy_x39c : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x39c)%Z)) : word) = Some 2476035. Proof. vm_refl. Qed.
Lemma RE_memcpy_x39c : is_ecall 2476035 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x39c : decode_any 2476035 = Some (Load SZ1 false 16 11 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3a0 *)
Lemma RF_memcpy_x3a0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3a0)%Z)) : word) = Some 3524739. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3a0 : is_ecall 3524739 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3a0 : decode_any 3524739 = Some (Load SZ1 false 17 11 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3a4 *)
Lemma RF_memcpy_x3a4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3a4)%Z)) : word) = Some 4556179. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3a4 : is_ecall 4556179 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3a4 : decode_any 4556179 = Some (OpImm ALU_ADD 11 11 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3a8 *)
Lemma RF_memcpy_x3a8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3a8)%Z)) : word) = Some 4620947. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3a8 : is_ecall 4620947 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3a8 : decode_any 4620947 = Some (OpImm ALU_ADD 5 13 4, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3ac *)
Lemma RF_memcpy_x3ac : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3ac)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3ac : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3ac : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3b0 *)
Lemma RF_memcpy_x3b0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3b0)%Z)) : word) = Some 16154787. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3b0 : is_ecall 16154787 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3b0 : decode_any 16154787 = Some (Store SZ1 13 15 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3b4 *)
Lemma RF_memcpy_x3b4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3b4)%Z)) : word) = Some 17203491. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3b4 : is_ecall 17203491 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3b4 : decode_any 17203491 = Some (Store SZ1 13 16 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3b8 *)
Lemma RF_memcpy_x3b8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3b8)%Z)) : word) = Some 18252195. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3b8 : is_ecall 18252195 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3b8 : decode_any 18252195 = Some (Store SZ1 13 17 3, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3bc *)
Lemma RF_memcpy_x3bc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3bc)%Z)) : word) = Some 165523. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3bc : is_ecall 165523 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3bc : decode_any 165523 = Some (OpImm ALU_ADD 13 5 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3c0 *)
Lemma RF_memcpy_x3c0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3c0)%Z)) : word) = Some 2520851. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3c0 : is_ecall 2520851 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3c0 : decode_any 2520851 = Some (OpImm ALU_AND 14 12 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3c4 *)
Lemma RF_memcpy_x3c4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3c4)%Z)) : word) = Some 464995. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3c4 : is_ecall 464995 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3c4 : decode_any 464995 = Some (Branch BC_NE 14 0 16, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3c8 *)
Lemma RF_memcpy_x3c8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3c8)%Z)) : word) = Some 1472019. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3c8 : is_ecall 1472019 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3c8 : decode_any 1472019 = Some (OpImm ALU_AND 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3cc *)
Lemma RF_memcpy_x3cc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3cc)%Z)) : word) = Some 33953379. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3cc : is_ecall 33953379 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3cc : decode_any 33953379 = Some (Branch BC_NE 12 0 44, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3d0 *)
Lemma RF_memcpy_x3d0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3d0)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3d0 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3d0 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3d4 *)
Lemma RF_memcpy_x3d4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3d4)%Z)) : word) = Some 378627. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3d4 : is_ecall 378627 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3d4 : decode_any 378627 = Some (Load SZ1 false 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3d8 *)
Lemma RF_memcpy_x3d8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3d8)%Z)) : word) = Some 1427331. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3d8 : is_ecall 1427331 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3d8 : decode_any 1427331 = Some (Load SZ1 false 15 11 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3dc *)
Lemma RF_memcpy_x3dc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3dc)%Z)) : word) = Some 2459027. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3dc : is_ecall 2459027 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3dc : decode_any 2459027 = Some (OpImm ALU_ADD 11 11 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3e0 *)
Lemma RF_memcpy_x3e0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3e0)%Z)) : word) = Some 2525203. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3e0 : is_ecall 2525203 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3e0 : decode_any 2525203 = Some (OpImm ALU_ADD 16 13 2, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3e4 *)
Lemma RF_memcpy_x3e4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3e4)%Z)) : word) = Some 15106083. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3e4 : is_ecall 15106083 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3e4 : decode_any 15106083 = Some (Store SZ1 13 14 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3e8 *)
Lemma RF_memcpy_x3e8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3e8)%Z)) : word) = Some 16154787. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3e8 : is_ecall 16154787 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3e8 : decode_any 16154787 = Some (Store SZ1 13 15 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3ec *)
Lemma RF_memcpy_x3ec : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3ec)%Z)) : word) = Some 525971. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3ec : is_ecall 525971 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3ec : decode_any 525971 = Some (OpImm ALU_ADD 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3f0 *)
Lemma RF_memcpy_x3f0 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3f0)%Z)) : word) = Some 1472019. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3f0 : is_ecall 1472019 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3f0 : decode_any 1472019 = Some (OpImm ALU_AND 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3f4 *)
Lemma RF_memcpy_x3f4 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3f4)%Z)) : word) = Some 4228255459. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3f4 : is_ecall 4228255459 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3f4 : decode_any 4228255459 = Some (Branch BC_EQ 12 0 8156, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3f8 *)
Lemma RF_memcpy_x3f8 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3f8)%Z)) : word) = Some 378243. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3f8 : is_ecall 378243 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3f8 : decode_any 378243 = Some (Load SZ1 false 11 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x3fc *)
Lemma RF_memcpy_x3fc : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x3fc)%Z)) : word) = Some 11960355. Proof. vm_refl. Qed.
Lemma RE_memcpy_x3fc : is_ecall 11960355 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x3fc : decode_any 11960355 = Some (Store SZ1 13 11 0, 4%Z). Proof. vm_refl. Qed.
(* memcpy+0x400 *)
Lemma RF_memcpy_x400 : fetch_word R_segs ((symaddr ((SymR2U.s_memcpy + 0x400)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_memcpy_x400 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_memcpy_x400 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
End FXG.
