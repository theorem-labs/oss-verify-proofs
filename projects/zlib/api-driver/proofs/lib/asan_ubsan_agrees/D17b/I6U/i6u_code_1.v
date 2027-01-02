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
   Style i6u (chunk 1 of 5): RF_<n> : fetch_word R_segs (w64 PC) = Some WORD; RE_<n> : is_ecall WORD = ..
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
(* inflate+0x7dc *)
Lemma RF_inflate_x7dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7dc)%Z)) : word) = Some 1690304623. Proof. vm_refl. Qed.
Lemma RE_inflate_x7dc : is_ecall 1690304623 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7dc : decode_any 1690304623 = Some (Jal 0 1612, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7e0 *)
Lemma RF_inflate_x7e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7e0)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x7e0 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7e0 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7e4 *)
Lemma RF_inflate_x7e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7e4)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x7e4 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7e4 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7e8 *)
Lemma RF_inflate_x7e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7e8)%Z)) : word) = Some 624019. Proof. vm_refl. Qed.
Lemma RE_inflate_x7e8 : is_ecall 624019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7e8 : decode_any 624019 = Some (OpImm ALU_ADD 11 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7ec *)
Lemma RF_inflate_x7ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7ec)%Z)) : word) = Some 33355795. Proof. vm_refl. Qed.
Lemma RE_inflate_x7ec : is_ecall 33355795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7ec : decode_any 33355795 = Some (OpImm ALU_AND 16 25 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7f0 *)
Lemma RF_inflate_x7f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7f0)%Z)) : word) = Some 57448339. Proof. vm_refl. Qed.
Lemma RE_inflate_x7f0 : is_ecall 57448339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7f0 : decode_any 57448339 = Some (ShiftImm ALU_SLL 15 25 54, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7f4 *)
Lemma RF_inflate_x7f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7f4)%Z)) : word) = Some 53254291. Proof. vm_refl. Qed.
Lemma RE_inflate_x7f4 : is_ecall 53254291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7f4 : decode_any 53254291 = Some (ShiftImm ALU_SLL 17 25 50, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7f8 *)
Lemma RF_inflate_x7f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7f8)%Z)) : word) = Some 15522963. Proof. vm_refl. Qed.
Lemma RE_inflate_x7f8 : is_ecall 15522963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7f8 : decode_any 15522963 = Some (ShiftImm ALU_SRL 25 25 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x7fc *)
Lemma RF_inflate_x7fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x7fc)%Z)) : word) = Some 270008979. Proof. vm_refl. Qed.
Lemma RE_inflate_x7fc : is_ecall 270008979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x7fc : decode_any 270008979 = Some (OpImm ALU_ADD 5 16 257, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x800 *)
Lemma RF_inflate_x800 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x800)%Z)) : word) = Some 62379923. Proof. vm_refl. Qed.
Lemma RE_inflate_x800 : is_ecall 62379923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x800 : decode_any 62379923 = Some (ShiftImm ALU_SRL 15 15 59, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x804 *)
Lemma RF_inflate_x804 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x804)%Z)) : word) = Some 63494291. Proof. vm_refl. Qed.
Lemma RE_inflate_x804 : is_ecall 63494291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x804 : decode_any 63494291 = Some (ShiftImm ALU_SRL 17 17 60, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x808 *)
Lemma RF_inflate_x808 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x808)%Z)) : word) = Some 1540883. Proof. vm_refl. Qed.
Lemma RE_inflate_x808 : is_ecall 1540883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x808 : decode_any 1540883 = Some (OpImm ALU_ADD 6 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x80c *)
Lemma RF_inflate_x80c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x80c)%Z)) : word) = Some 4753555. Proof. vm_refl. Qed.
Lemma RE_inflate_x80c : is_ecall 4753555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x80c : decode_any 4753555 = Some (OpImm ALU_ADD 17 17 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x810 *)
Lemma RF_inflate_x810 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x810)%Z)) : word) = Some 152315939. Proof. vm_refl. Qed.
Lemma RE_inflate_x810 : is_ecall 152315939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x810 : decode_any 152315939 = Some (Store SZ4 8 17 144, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x814 *)
Lemma RF_inflate_x814 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x814)%Z)) : word) = Some 139733539. Proof. vm_refl. Qed.
Lemma RE_inflate_x814 : is_ecall 139733539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x814 : decode_any 139733539 = Some (Store SZ4 8 5 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x818 *)
Lemma RF_inflate_x818 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x818)%Z)) : word) = Some 140782627. Proof. vm_refl. Qed.
Lemma RE_inflate_x818 : is_ecall 140782627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x818 : decode_any 140782627 = Some (Store SZ4 8 6 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x81c *)
Lemma RF_inflate_x81c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x81c)%Z)) : word) = Some 30410899. Proof. vm_refl. Qed.
Lemma RE_inflate_x81c : is_ecall 30410899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x81c : decode_any 30410899 = Some (OpImm ALU_ADD 17 0 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x820 *)
Lemma RF_inflate_x820 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x820)%Z)) : word) = Some 4280650139. Proof. vm_refl. Qed.
Lemma RE_inflate_x820 : is_ecall 4280650139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x820 : decode_any 4280650139 = Some (OpImm32 19 11 4082, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x824 *)
Lemma RF_inflate_x824 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x824)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x824 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x824 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x828 *)
Lemma RF_inflate_x828 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x828)%Z)) : word) = Some 1627974755. Proof. vm_refl. Qed.
Lemma RE_inflate_x828 : is_ecall 1627974755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x828 : decode_any 1627974755 = Some (Branch BC_LTU 17 16 1560, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x82c *)
Lemma RF_inflate_x82c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x82c)%Z)) : word) = Some 31459347. Proof. vm_refl. Qed.
Lemma RE_inflate_x82c : is_ecall 31459347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x82c : decode_any 31459347 = Some (OpImm ALU_ADD 16 0 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x830 *)
Lemma RF_inflate_x830 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x830)%Z)) : word) = Some 1627912291. Proof. vm_refl. Qed.
Lemma RE_inflate_x830 : is_ecall 1627912291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x830 : decode_any 1627912291 = Some (Branch BC_GEU 15 16 1552, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x834 *)
Lemma RF_inflate_x834 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x834)%Z)) : word) = Some 2195. Proof. vm_refl. Qed.
Lemma RE_inflate_x834 : is_ecall 2195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x834 : decode_any 2195 = Some (OpImm ALU_ADD 17 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x838 *)
Lemma RF_inflate_x838 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x838)%Z)) : word) = Some 4282418451. Proof. vm_refl. Qed.
Lemma RE_inflate_x838 : is_ecall 4282418451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x838 : decode_any 4282418451 = Some (OpImm ALU_ADD 10 1 4084, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x83c *)
Lemma RF_inflate_x83c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x83c)%Z)) : word) = Some 10757155. Proof. vm_refl. Qed.
Lemma RE_inflate_x83c : is_ecall 10757155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x83c : decode_any 10757155 = Some (Store SZ4 8 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x840 *)
Lemma RF_inflate_x840 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x840)%Z)) : word) = Some 134491683. Proof. vm_refl. Qed.
Lemma RE_inflate_x840 : is_ecall 134491683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x840 : decode_any 134491683 = Some (Store SZ4 8 0 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x844 *)
Lemma RF_inflate_x844 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x844)%Z)) : word) = Some 151266691. Proof. vm_refl. Qed.
Lemma RE_inflate_x844 : is_ecall 151266691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x844 : decode_any 151266691 = Some (Load SZ4 true 11 8 144, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x848 *)
Lemma RF_inflate_x848 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x848)%Z)) : word) = Some 4294898967. Proof. vm_refl. Qed.
Lemma RE_inflate_x848 : is_ecall 4294898967 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x848 : decode_any 4294898967 = Some (Auipc 10 1048559, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x84c *)
Lemma RF_inflate_x84c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x84c)%Z)) : word) = Some 2126841107. Proof. vm_refl. Qed.
Lemma RE_inflate_x84c : is_ecall 2126841107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x84c : decode_any 2126841107 = Some (OpImm ALU_ADD 10 10 2028, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x850 *)
Lemma RF_inflate_x850 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x850)%Z)) : word) = Some 213447779. Proof. vm_refl. Qed.
Lemma RE_inflate_x850 : is_ecall 213447779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x850 : decode_any 213447779 = Some (Branch BC_GEU 17 11 200, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x854 *)
Lemma RF_inflate_x854 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x854)%Z)) : word) = Some 19924883. Proof. vm_refl. Qed.
Lemma RE_inflate_x854 : is_ecall 19924883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x854 : decode_any 19924883 = Some (OpImm ALU_ADD 15 0 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x858 *)
Lemma RF_inflate_x858 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x858)%Z)) : word) = Some 558739. Proof. vm_refl. Qed.
Lemma RE_inflate_x858 : is_ecall 558739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x858 : decode_any 558739 = Some (OpImm ALU_ADD 13 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x85c *)
Lemma RF_inflate_x85c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x85c)%Z)) : word) = Some 18343011. Proof. vm_refl. Qed.
Lemma RE_inflate_x85c : is_ecall 18343011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x85c : decode_any 18343011 = Some (Branch BC_LTU 15 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x860 *)
Lemma RF_inflate_x860 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x860)%Z)) : word) = Some 19924627. Proof. vm_refl. Qed.
Lemma RE_inflate_x860 : is_ecall 19924627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x860 : decode_any 19924627 = Some (OpImm ALU_ADD 13 0 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x864 *)
Lemma RF_inflate_x864 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x864)%Z)) : word) = Some 1087375035. Proof. vm_refl. Qed.
Lemma RE_inflate_x864 : is_ecall 1087375035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x864 : decode_any 1087375035 = Some (Op32 ALU_SUB 13 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x868 *)
Lemma RF_inflate_x868 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x868)%Z)) : word) = Some 1607571. Proof. vm_refl. Qed.
Lemma RE_inflate_x868 : is_ecall 1607571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x868 : decode_any 1607571 = Some (OpImm ALU_ADD 15 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x86c *)
Lemma RF_inflate_x86c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x86c)%Z)) : word) = Some 1085278267. Proof. vm_refl. Qed.
Lemma RE_inflate_x86c : is_ecall 1085278267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x86c : decode_any 1085278267 = Some (Op32 ALU_SUB 16 0 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x870 *)
Lemma RF_inflate_x870 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x870)%Z)) : word) = Some 34117779. Proof. vm_refl. Qed.
Lemma RE_inflate_x870 : is_ecall 34117779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x870 : decode_any 34117779 = Some (ShiftImm ALU_SLL 17 17 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x874 *)
Lemma RF_inflate_x874 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x874)%Z)) : word) = Some 33085587. Proof. vm_refl. Qed.
Lemma RE_inflate_x874 : is_ecall 33085587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x874 : decode_any 33085587 = Some (ShiftImm ALU_SRL 17 17 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x878 *)
Lemma RF_inflate_x878 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x878)%Z)) : word) = Some 2097811. Proof. vm_refl. Qed.
Lemma RE_inflate_x878 : is_ecall 2097811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x878 : decode_any 2097811 = Some (OpImm ALU_ADD 5 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x87c *)
Lemma RF_inflate_x87c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x87c)%Z)) : word) = Some 53668451. Proof. vm_refl. Qed.
Lemma RE_inflate_x87c : is_ecall 53668451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x87c : decode_any 53668451 = Some (Branch BC_LTU 5 19 52, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x880 *)
Lemma RF_inflate_x880 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x880)%Z)) : word) = Some 398435. Proof. vm_refl. Qed.
Lemma RE_inflate_x880 : is_ecall 398435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x880 : decode_any 398435 = Some (Branch BC_NE 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x884 *)
Lemma RF_inflate_x884 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x884)%Z)) : word) = Some 1179652207. Proof. vm_refl. Qed.
Lemma RE_inflate_x884 : is_ecall 1179652207 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x884 : decode_any 1179652207 = Some (Jal 0 7268, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x888 *)
Lemma RF_inflate_x888 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x888)%Z)) : word) = Some 1507987. Proof. vm_refl. Qed.
Lemma RE_inflate_x888 : is_ecall 1507987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x888 : decode_any 1507987 = Some (OpImm ALU_ADD 5 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x88c *)
Lemma RF_inflate_x88c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x88c)%Z)) : word) = Some 2097939. Proof. vm_refl. Qed.
Lemma RE_inflate_x88c : is_ecall 2097939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x88c : decode_any 2097939 = Some (OpImm ALU_ADD 6 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x890 *)
Lemma RF_inflate_x890 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x890)%Z)) : word) = Some 6485091. Proof. vm_refl. Qed.
Lemma RE_inflate_x890 : is_ecall 6485091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x890 : decode_any 6485091 = Some (Branch BC_GEU 5 6 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x894 *)
Lemma RF_inflate_x894 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x894)%Z)) : word) = Some 2060456047. Proof. vm_refl. Qed.
Lemma RE_inflate_x894 : is_ecall 2060456047 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x894 : decode_any 2060456047 = Some (Jal 0 8108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x898 *)
Lemma RF_inflate_x898 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x898)%Z)) : word) = Some 476931. Proof. vm_refl. Qed.
Lemma RE_inflate_x898 : is_ecall 476931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x898 : decode_any 476931 = Some (Load SZ1 false 14 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x89c *)
Lemma RF_inflate_x89c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x89c)%Z)) : word) = Some 20387635. Proof. vm_refl. Qed.
Lemma RE_inflate_x89c : is_ecall 20387635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x89c : decode_any 20387635 = Some (Op ALU_SLL 14 14 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8a0 *)
Lemma RF_inflate_x8a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8a0)%Z)) : word) = Some 9038227. Proof. vm_refl. Qed.
Lemma RE_inflate_x8a0 : is_ecall 9038227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8a0 : decode_any 9038227 = Some (OpImm ALU_OR 19 19 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8a4 *)
Lemma RF_inflate_x8a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8a4)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x8a4 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8a4 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8a8 *)
Lemma RF_inflate_x8a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8a8)%Z)) : word) = Some 26676403. Proof. vm_refl. Qed.
Lemma RE_inflate_x8a8 : is_ecall 26676403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8a8 : decode_any 26676403 = Some (Op ALU_ADD 25 14 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8ac *)
Lemma RF_inflate_x8ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8ac)%Z)) : word) = Some 165651. Proof. vm_refl. Qed.
Lemma RE_inflate_x8ac : is_ecall 165651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8ac : decode_any 165651 = Some (OpImm ALU_ADD 14 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8b0 *)
Lemma RF_inflate_x8b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8b0)%Z)) : word) = Some 16155323. Proof. vm_refl. Qed.
Lemma RE_inflate_x8b0 : is_ecall 16155323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8b0 : decode_any 16155323 = Some (Op32 ALU_ADD 5 13 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8b4 *)
Lemma RF_inflate_x8b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8b4)%Z)) : word) = Some 1049363. Proof. vm_refl. Qed.
Lemma RE_inflate_x8b4 : is_ecall 1049363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8b4 : decode_any 1049363 = Some (OpImm ALU_ADD 6 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8b8 *)
Lemma RF_inflate_x8b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8b8)%Z)) : word) = Some 150220323. Proof. vm_refl. Qed.
Lemma RE_inflate_x8b8 : is_ecall 150220323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8b8 : decode_any 150220323 = Some (Store SZ4 8 15 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8bc *)
Lemma RF_inflate_x8bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8bc)%Z)) : word) = Some 6460515. Proof. vm_refl. Qed.
Lemma RE_inflate_x8bc : is_ecall 6460515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8bc : decode_any 6460515 = Some (Branch BC_NE 5 6 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8c0 *)
Lemma RF_inflate_x8c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8c0)%Z)) : word) = Some 2014318703. Proof. vm_refl. Qed.
Lemma RE_inflate_x8c0 : is_ecall 2014318703 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8c0 : decode_any 2014318703 = Some (Jal 0 8064, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8c4 *)
Lemma RF_inflate_x8c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8c4)%Z)) : word) = Some 4294263443. Proof. vm_refl. Qed.
Lemma RE_inflate_x8c4 : is_ecall 4294263443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8c4 : decode_any 4294263443 = Some (OpImm ALU_XOR 5 10 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8c8 *)
Lemma RF_inflate_x8c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8c8)%Z)) : word) = Some 18019427. Proof. vm_refl. Qed.
Lemma RE_inflate_x8c8 : is_ecall 18019427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8c8 : decode_any 18019427 = Some (Branch BC_GEU 5 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8cc *)
Lemma RF_inflate_x8cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8cc)%Z)) : word) = Some 2001735791. Proof. vm_refl. Qed.
Lemma RE_inflate_x8cc : is_ecall 2001735791 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8cc : decode_any 2001735791 = Some (Jal 0 8052, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8d0 *)
Lemma RF_inflate_x8d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8d0)%Z)) : word) = Some 18154163. Proof. vm_refl. Qed.
Lemma RE_inflate_x8d0 : is_ecall 18154163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8d0 : decode_any 18154163 = Some (Op ALU_ADD 5 10 17, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8d4 *)
Lemma RF_inflate_x8d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8d4)%Z)) : word) = Some 184963. Proof. vm_refl. Qed.
Lemma RE_inflate_x8d4 : is_ecall 184963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8d4 : decode_any 184963 = Some (Load SZ2 false 5 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8d8 *)
Lemma RF_inflate_x8d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8d8)%Z)) : word) = Some 1217171. Proof. vm_refl. Qed.
Lemma RE_inflate_x8d8 : is_ecall 1217171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8d8 : decode_any 1217171 = Some (ShiftImm ALU_SLL 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8dc *)
Lemma RF_inflate_x8dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8dc)%Z)) : word) = Some 125907715. Proof. vm_refl. Qed.
Lemma RE_inflate_x8dc : is_ecall 125907715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8dc : decode_any 125907715 = Some (Load SZ8 true 6 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8e0 *)
Lemma RF_inflate_x8e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8e0)%Z)) : word) = Some 5469283. Proof. vm_refl. Qed.
Lemma RE_inflate_x8e0 : is_ecall 5469283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8e0 : decode_any 5469283 = Some (Branch BC_GEU 6 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8e4 *)
Lemma RF_inflate_x8e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8e4)%Z)) : word) = Some 1976569967. Proof. vm_refl. Qed.
Lemma RE_inflate_x8e4 : is_ecall 1976569967 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8e4 : decode_any 1976569967 = Some (Jal 0 8028, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8e8 *)
Lemma RF_inflate_x8e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8e8)%Z)) : word) = Some 8188691. Proof. vm_refl. Qed.
Lemma RE_inflate_x8e8 : is_ecall 8188691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8e8 : decode_any 8188691 = Some (OpImm ALU_AND 6 25 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8ec *)
Lemma RF_inflate_x8ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8ec)%Z)) : word) = Some 134296451. Proof. vm_refl. Qed.
Lemma RE_inflate_x8ec : is_ecall 134296451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8ec : decode_any 134296451 = Some (Load SZ8 true 7 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8f0 *)
Lemma RF_inflate_x8f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8f0)%Z)) : word) = Some 5472947. Proof. vm_refl. Qed.
Lemma RE_inflate_x8f0 : is_ecall 5472947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8f0 : decode_any 5472947 = Some (Op ALU_ADD 5 7 5, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8f4 *)
Lemma RF_inflate_x8f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8f4)%Z)) : word) = Some 3988627. Proof. vm_refl. Qed.
Lemma RE_inflate_x8f4 : is_ecall 3988627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8f4 : decode_any 3988627 = Some (ShiftImm ALU_SRL 25 25 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8f8 *)
Lemma RF_inflate_x8f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8f8)%Z)) : word) = Some 4292446619. Proof. vm_refl. Qed.
Lemma RE_inflate_x8f8 : is_ecall 4292446619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8f8 : decode_any 4292446619 = Some (OpImm32 19 19 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x8fc *)
Lemma RF_inflate_x8fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x8fc)%Z)) : word) = Some 1542035. Proof. vm_refl. Qed.
Lemma RE_inflate_x8fc : is_ecall 1542035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x8fc : decode_any 1542035 = Some (OpImm ALU_ADD 15 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x900 *)
Lemma RF_inflate_x900 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x900)%Z)) : word) = Some 6459427. Proof. vm_refl. Qed.
Lemma RE_inflate_x900 : is_ecall 6459427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x900 : decode_any 6459427 = Some (Store SZ2 5 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x904 *)
Lemma RF_inflate_x904 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x904)%Z)) : word) = Some 16253627. Proof. vm_refl. Qed.
Lemma RE_inflate_x904 : is_ecall 16253627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x904 : decode_any 16253627 = Some (Op32 ALU_ADD 5 16 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x908 *)
Lemma RF_inflate_x908 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x908)%Z)) : word) = Some 1049363. Proof. vm_refl. Qed.
Lemma RE_inflate_x908 : is_ecall 1049363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x908 : decode_any 1049363 = Some (OpImm ALU_ADD 6 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x90c *)
Lemma RF_inflate_x90c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x90c)%Z)) : word) = Some 2656403. Proof. vm_refl. Qed.
Lemma RE_inflate_x90c : is_ecall 2656403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x90c : decode_any 2656403 = Some (OpImm ALU_ADD 17 17 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x910 *)
Lemma RF_inflate_x910 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x910)%Z)) : word) = Some 4133655779. Proof. vm_refl. Qed.
Lemma RE_inflate_x910 : is_ecall 4133655779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x910 : decode_any 4133655779 = Some (Branch BC_NE 5 6 8040, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x914 *)
Lemma RF_inflate_x914 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x914)%Z)) : word) = Some 362643. Proof. vm_refl. Qed.
Lemma RE_inflate_x914 : is_ecall 362643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x914 : decode_any 362643 = Some (OpImm ALU_ADD 17 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x918 *)
Lemma RF_inflate_x918 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x918)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x918 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x918 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x91c *)
Lemma RF_inflate_x91c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x91c)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x91c : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x91c : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x920 *)
Lemma RF_inflate_x920 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x920)%Z)) : word) = Some 18875795. Proof. vm_refl. Qed.
Lemma RE_inflate_x920 : is_ecall 18875795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x920 : decode_any 18875795 = Some (OpImm ALU_ADD 11 0 18, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x924 *)
Lemma RF_inflate_x924 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x924)%Z)) : word) = Some 85322851. Proof. vm_refl. Qed.
Lemma RE_inflate_x924 : is_ecall 85322851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x924 : decode_any 85322851 = Some (Branch BC_LTU 11 17 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x928 *)
Lemma RF_inflate_x928 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x928)%Z)) : word) = Some 1611155. Proof. vm_refl. Qed.
Lemma RE_inflate_x928 : is_ecall 1611155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x928 : decode_any 1611155 = Some (ShiftImm ALU_SLL 11 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x92c *)
Lemma RF_inflate_x92c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x92c)%Z)) : word) = Some 11863603. Proof. vm_refl. Qed.
Lemma RE_inflate_x92c : is_ecall 11863603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x92c : decode_any 11863603 = Some (Op ALU_ADD 12 10 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x930 *)
Lemma RF_inflate_x930 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x930)%Z)) : word) = Some 1607699. Proof. vm_refl. Qed.
Lemma RE_inflate_x930 : is_ecall 1607699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x930 : decode_any 1607699 = Some (OpImm ALU_ADD 16 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x934 *)
Lemma RF_inflate_x934 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x934)%Z)) : word) = Some 4294264467. Proof. vm_refl. Qed.
Lemma RE_inflate_x934 : is_ecall 4294264467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x934 : decode_any 4294264467 = Some (OpImm ALU_XOR 13 10 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x938 *)
Lemma RF_inflate_x938 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x938)%Z)) : word) = Some 11990115. Proof. vm_refl. Qed.
Lemma RE_inflate_x938 : is_ecall 11990115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x938 : decode_any 11990115 = Some (Branch BC_GEU 13 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x93c *)
Lemma RF_inflate_x93c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x93c)%Z)) : word) = Some 1880100975. Proof. vm_refl. Qed.
Lemma RE_inflate_x93c : is_ecall 1880100975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x93c : decode_any 1880100975 = Some (Jal 0 7936, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x940 *)
Lemma RF_inflate_x940 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x940)%Z)) : word) = Some 415363. Proof. vm_refl. Qed.
Lemma RE_inflate_x940 : is_ecall 415363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x940 : decode_any 415363 = Some (Load SZ2 false 13 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x944 *)
Lemma RF_inflate_x944 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x944)%Z)) : word) = Some 1480339. Proof. vm_refl. Qed.
Lemma RE_inflate_x944 : is_ecall 1480339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x944 : decode_any 1480339 = Some (ShiftImm ALU_SLL 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x948 *)
Lemma RF_inflate_x948 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x948)%Z)) : word) = Some 125908739. Proof. vm_refl. Qed.
Lemma RE_inflate_x948 : is_ecall 125908739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x948 : decode_any 125908739 = Some (Load SZ8 true 14 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x94c *)
Lemma RF_inflate_x94c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x94c)%Z)) : word) = Some 14120035. Proof. vm_refl. Qed.
Lemma RE_inflate_x94c : is_ecall 14120035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x94c : decode_any 14120035 = Some (Branch BC_GEU 14 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x950 *)
Lemma RF_inflate_x950 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x950)%Z)) : word) = Some 1859129455. Proof. vm_refl. Qed.
Lemma RE_inflate_x950 : is_ecall 1859129455 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x950 : decode_any 1859129455 = Some (Jal 0 7916, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x954 *)
Lemma RF_inflate_x954 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x954)%Z)) : word) = Some 134297347. Proof. vm_refl. Qed.
Lemma RE_inflate_x954 : is_ecall 134297347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x954 : decode_any 134297347 = Some (Load SZ8 true 14 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x958 *)
Lemma RF_inflate_x958 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x958)%Z)) : word) = Some 14091955. Proof. vm_refl. Qed.
Lemma RE_inflate_x958 : is_ecall 14091955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x958 : decode_any 14091955 = Some (Op ALU_ADD 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x95c *)
Lemma RF_inflate_x95c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x95c)%Z)) : word) = Some 2491923. Proof. vm_refl. Qed.
Lemma RE_inflate_x95c : is_ecall 2491923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x95c : decode_any 2491923 = Some (OpImm ALU_ADD 12 12 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x960 *)
Lemma RF_inflate_x960 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x960)%Z)) : word) = Some 2459027. Proof. vm_refl. Qed.
Lemma RE_inflate_x960 : is_ecall 2459027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x960 : decode_any 2459027 = Some (OpImm ALU_ADD 11 11 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x964 *)
Lemma RF_inflate_x964 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x964)%Z)) : word) = Some 430115. Proof. vm_refl. Qed.
Lemma RE_inflate_x964 : is_ecall 430115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x964 : decode_any 430115 = Some (Store SZ2 13 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x968 *)
Lemma RF_inflate_x968 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x968)%Z)) : word) = Some 39847571. Proof. vm_refl. Qed.
Lemma RE_inflate_x968 : is_ecall 39847571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x968 : decode_any 39847571 = Some (OpImm ALU_ADD 13 0 38, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x96c *)
Lemma RF_inflate_x96c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x96c)%Z)) : word) = Some 1574931. Proof. vm_refl. Qed.
Lemma RE_inflate_x96c : is_ecall 1574931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x96c : decode_any 1574931 = Some (OpImm ALU_ADD 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x970 *)
Lemma RF_inflate_x970 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x970)%Z)) : word) = Some 4241855203. Proof. vm_refl. Qed.
Lemma RE_inflate_x970 : is_ecall 4241855203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x970 : decode_any 4241855203 = Some (Branch BC_NE 11 13 8132, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x974 *)
Lemma RF_inflate_x974 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x974)%Z)) : word) = Some 19924243. Proof. vm_refl. Qed.
Lemma RE_inflate_x974 : is_ecall 19924243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x974 : decode_any 19924243 = Some (OpImm ALU_ADD 10 0 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x978 *)
Lemma RF_inflate_x978 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x978)%Z)) : word) = Some 144977443. Proof. vm_refl. Qed.
Lemma RE_inflate_x978 : is_ecall 144977443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x978 : decode_any 144977443 = Some (Store SZ4 8 10 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x97c *)
Lemma RF_inflate_x97c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x97c)%Z)) : word) = Some 7341331. Proof. vm_refl. Qed.
Lemma RE_inflate_x97c : is_ecall 7341331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x97c : decode_any 7341331 = Some (OpImm ALU_ADD 10 0 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x980 *)
Lemma RF_inflate_x980 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x980)%Z)) : word) = Some 25245059. Proof. vm_refl. Qed.
Lemma RE_inflate_x980 : is_ecall 25245059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x980 : decode_any 25245059 = Some (Load SZ8 true 11 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x984 *)
Lemma RF_inflate_x984 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x984)%Z)) : word) = Some 112475171. Proof. vm_refl. Qed.
Lemma RE_inflate_x984 : is_ecall 112475171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x984 : decode_any 112475171 = Some (Store SZ8 8 11 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x988 *)
Lemma RF_inflate_x988 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x988)%Z)) : word) = Some 146026531. Proof. vm_refl. Qed.
Lemma RE_inflate_x988 : is_ecall 146026531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x988 : decode_any 146026531 = Some (Store SZ8 8 11 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x98c *)
Lemma RF_inflate_x98c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x98c)%Z)) : word) = Some 144974883. Proof. vm_refl. Qed.
Lemma RE_inflate_x98c : is_ecall 144974883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x98c : decode_any 144974883 = Some (Store SZ4 8 10 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x990 *)
Lemma RF_inflate_x990 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x990)%Z)) : word) = Some 179580963. Proof. vm_refl. Qed.
Lemma RE_inflate_x990 : is_ecall 179580963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x990 : decode_any 179580963 = Some (Store SZ8 8 11 160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x994 *)
Lemma RF_inflate_x994 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x994)%Z)) : word) = Some 19924499. Proof. vm_refl. Qed.
Lemma RE_inflate_x994 : is_ecall 19924499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x994 : decode_any 19924499 = Some (OpImm ALU_ADD 12 0 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x998 *)
Lemma RF_inflate_x998 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x998)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_x998 : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x998 : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x99c *)
Lemma RF_inflate_x99c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x99c)%Z)) : word) = Some 134296963. Proof. vm_refl. Qed.
Lemma RE_inflate_x99c : is_ecall 134296963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x99c : decode_any 134296963 = Some (Load SZ8 true 11 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9a0 *)
Lemma RF_inflate_x9a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9a0)%Z)) : word) = Some 42022531. Proof. vm_refl. Qed.
Lemma RE_inflate_x9a0 : is_ecall 42022531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9a0 : decode_any 42022531 = Some (Load SZ8 true 13 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9a4 *)
Lemma RF_inflate_x9a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9a4)%Z)) : word) = Some 16856835. Proof. vm_refl. Qed.
Lemma RE_inflate_x9a4 : is_ecall 16856835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9a4 : decode_any 16856835 = Some (Load SZ8 true 14 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9a8 *)
Lemma RF_inflate_x9a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9a8)%Z)) : word) = Some 33634179. Proof. vm_refl. Qed.
Lemma RE_inflate_x9a8 : is_ecall 33634179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9a8 : decode_any 33634179 = Some (Load SZ8 true 15 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9ac *)
Lemma RF_inflate_x9ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9ac)%Z)) : word) = Some 1578119407. Proof. vm_refl. Qed.
Lemma RE_inflate_x9ac : is_ecall 1578119407 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9ac : decode_any 1578119407 = Some (Jal 1 15840, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9b0 *)
Lemma RF_inflate_x9b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9b0)%Z)) : word) = Some 330339. Proof. vm_refl. Qed.
Lemma RE_inflate_x9b0 : is_ecall 330339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9b0 : decode_any 330339 = Some (Branch BC_EQ 10 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9b4 *)
Lemma RF_inflate_x9b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9b4)%Z)) : word) = Some 77672483. Proof. vm_refl. Qed.
Lemma RE_inflate_x9b4 : is_ecall 77672483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9b4 : decode_any 77672483 = Some (Store SZ8 2 10 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9b8 *)
Lemma RF_inflate_x9b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9b8)%Z)) : word) = Some 4294894871. Proof. vm_refl. Qed.
Lemma RE_inflate_x9b8 : is_ecall 4294894871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9b8 : decode_any 4294894871 = Some (Auipc 10 1048558, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9bc *)
Lemma RF_inflate_x9bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9bc)%Z)) : word) = Some 6620435. Proof. vm_refl. Qed.
Lemma RE_inflate_x9bc : is_ecall 6620435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9bc : decode_any 6620435 = Some (OpImm ALU_ADD 10 10 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9c0 *)
Lemma RF_inflate_x9c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9c0)%Z)) : word) = Some 1983905903. Proof. vm_refl. Qed.
Lemma RE_inflate_x9c0 : is_ecall 1983905903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9c0 : decode_any 1983905903 = Some (Jal 0 1892, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9c4 *)
Lemma RF_inflate_x9c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9c4)%Z)) : word) = Some 67186723. Proof. vm_refl. Qed.
Lemma RE_inflate_x9c4 : is_ecall 67186723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9c4 : decode_any 67186723 = Some (Store SZ8 2 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9c8 *)
Lemma RF_inflate_x9c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9c8)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x9c8 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9c8 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9cc *)
Lemma RF_inflate_x9cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9cc)%Z)) : word) = Some 4283467027. Proof. vm_refl. Qed.
Lemma RE_inflate_x9cc : is_ecall 4283467027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9cc : decode_any 4283467027 = Some (OpImm ALU_ADD 10 1 4085, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9d0 *)
Lemma RF_inflate_x9d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9d0)%Z)) : word) = Some 10757155. Proof. vm_refl. Qed.
Lemma RE_inflate_x9d0 : is_ecall 10757155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9d0 : decode_any 10757155 = Some (Store SZ4 8 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9d4 *)
Lemma RF_inflate_x9d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9d4)%Z)) : word) = Some 134491683. Proof. vm_refl. Qed.
Lemma RE_inflate_x9d4 : is_ecall 134491683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9d4 : decode_any 134491683 = Some (Store SZ4 8 0 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9d8 *)
Lemma RF_inflate_x9d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9d8)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x9d8 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9d8 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9dc *)
Lemma RF_inflate_x9dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9dc)%Z)) : word) = Some 155461123. Proof. vm_refl. Qed.
Lemma RE_inflate_x9dc : is_ecall 155461123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9dc : decode_any 155461123 = Some (Load SZ4 true 12 8 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9e0 *)
Lemma RF_inflate_x9e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9e0)%Z)) : word) = Some 159655299. Proof. vm_refl. Qed.
Lemma RE_inflate_x9e0 : is_ecall 159655299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9e0 : decode_any 159655299 = Some (Load SZ4 true 11 8 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9e4 *)
Lemma RF_inflate_x9e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9e4)%Z)) : word) = Some 163850243. Proof. vm_refl. Qed.
Lemma RE_inflate_x9e4 : is_ecall 163850243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9e4 : decode_any 163850243 = Some (Load SZ4 true 16 8 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9e8 *)
Lemma RF_inflate_x9e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9e8)%Z)) : word) = Some 12944827. Proof. vm_refl. Qed.
Lemma RE_inflate_x9e8 : is_ecall 12944827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9e8 : decode_any 12944827 = Some (Op32 ALU_ADD 11 11 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9ec *)
Lemma RF_inflate_x9ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9ec)%Z)) : word) = Some 985168995. Proof. vm_refl. Qed.
Lemma RE_inflate_x9ec : is_ecall 985168995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9ec : decode_any 985168995 = Some (Branch BC_GEU 16 11 952, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9f0 *)
Lemma RF_inflate_x9f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9f0)%Z)) : word) = Some 142894723. Proof. vm_refl. Qed.
Lemma RE_inflate_x9f0 : is_ecall 142894723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9f0 : decode_any 142894723 = Some (Load SZ4 false 13 8 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9f4 *)
Lemma RF_inflate_x9f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9f4)%Z)) : word) = Some 126105347. Proof. vm_refl. Qed.
Lemma RE_inflate_x9f4 : is_ecall 126105347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9f4 : decode_any 126105347 = Some (Load SZ8 true 14 8 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9f8 *)
Lemma RF_inflate_x9f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9f8)%Z)) : word) = Some 4293920659. Proof. vm_refl. Qed.
Lemma RE_inflate_x9f8 : is_ecall 4293920659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9f8 : decode_any 4293920659 = Some (OpImm ALU_ADD 15 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x9fc *)
Lemma RF_inflate_x9fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x9fc)%Z)) : word) = Some 14129083. Proof. vm_refl. Qed.
Lemma RE_inflate_x9fc : is_ecall 14129083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x9fc : decode_any 14129083 = Some (Op32 ALU_SLL 15 15 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa00 *)
Lemma RF_inflate_xa00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa00)%Z)) : word) = Some 4294428563. Proof. vm_refl. Qed.
Lemma RE_inflate_xa00 : is_ecall 4294428563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa00 : decode_any 4294428563 = Some (OpImm ALU_XOR 15 15 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa04 *)
Lemma RF_inflate_xa04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa04)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_xa04 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa04 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa08 *)
Lemma RF_inflate_xa08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa08)%Z)) : word) = Some 757651. Proof. vm_refl. Qed.
Lemma RE_inflate_xa08 : is_ecall 757651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa08 : decode_any 757651 = Some (OpImm ALU_ADD 31 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa0c *)
Lemma RF_inflate_xa0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa0c)%Z)) : word) = Some 32506515. Proof. vm_refl. Qed.
Lemma RE_inflate_xa0c : is_ecall 32506515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa0c : decode_any 32506515 = Some (OpImm ALU_ADD 5 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa10 *)
Lemma RF_inflate_xa10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa10)%Z)) : word) = Some 13825123. Proof. vm_refl. Qed.
Lemma RE_inflate_xa10 : is_ecall 13825123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa10 : decode_any 13825123 = Some (Branch BC_GEU 5 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa14 *)
Lemma RF_inflate_xa14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa14)%Z)) : word) = Some 1657802863. Proof. vm_refl. Qed.
Lemma RE_inflate_xa14 : is_ecall 1657802863 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa14 : decode_any 1657802863 = Some (Jal 0 7724, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa18 *)
Lemma RF_inflate_xa18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa18)%Z)) : word) = Some 26738355. Proof. vm_refl. Qed.
Lemma RE_inflate_xa18 : is_ecall 26738355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa18 : decode_any 26738355 = Some (Op ALU_AND 29 15 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa1c *)
Lemma RF_inflate_xa1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa1c)%Z)) : word) = Some 3052179. Proof. vm_refl. Qed.
Lemma RE_inflate_xa1c : is_ecall 3052179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa1c : decode_any 3052179 = Some (ShiftImm ALU_SLL 5 29 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa20 *)
Lemma RF_inflate_xa20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa20)%Z)) : word) = Some 14844595. Proof. vm_refl. Qed.
Lemma RE_inflate_xa20 : is_ecall 14844595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa20 : decode_any 14844595 = Some (Op ALU_ADD 5 5 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa24 *)
Lemma RF_inflate_xa24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa24)%Z)) : word) = Some 14873699. Proof. vm_refl. Qed.
Lemma RE_inflate_xa24 : is_ecall 14873699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa24 : decode_any 14873699 = Some (Branch BC_GEU 5 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa28 *)
Lemma RF_inflate_xa28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa28)%Z)) : word) = Some 1636831343. Proof. vm_refl. Qed.
Lemma RE_inflate_xa28 : is_ecall 1636831343 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa28 : decode_any 1636831343 = Some (Jal 0 7704, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa2c *)
Lemma RF_inflate_xa2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa2c)%Z)) : word) = Some 14695091. Proof. vm_refl. Qed.
Lemma RE_inflate_xa2c : is_ecall 14695091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa2c : decode_any 14695091 = Some (Op ALU_SLTU 21 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa30 *)
Lemma RF_inflate_xa30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa30)%Z)) : word) = Some 1225363. Proof. vm_refl. Qed.
Lemma RE_inflate_xa30 : is_ecall 1225363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa30 : decode_any 1225363 = Some (OpImm ALU_SLTU 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa34 *)
Lemma RF_inflate_xa34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa34)%Z)) : word) = Some 5948083. Proof. vm_refl. Qed.
Lemma RE_inflate_xa34 : is_ecall 5948083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa34 : decode_any 5948083 = Some (Op ALU_XOR 5 21 5, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa38 *)
Lemma RF_inflate_xa38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa38)%Z)) : word) = Some 169059. Proof. vm_refl. Qed.
Lemma RE_inflate_xa38 : is_ecall 169059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa38 : decode_any 169059 = Some (Branch BC_NE 5 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa3c *)
Lemma RF_inflate_xa3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa3c)%Z)) : word) = Some 1615859823. Proof. vm_refl. Qed.
Lemma RE_inflate_xa3c : is_ecall 1615859823 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa3c : decode_any 1615859823 = Some (Jal 0 7684, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa40 *)
Lemma RF_inflate_xa40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa40)%Z)) : word) = Some 34181779. Proof. vm_refl. Qed.
Lemma RE_inflate_xa40 : is_ecall 34181779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa40 : decode_any 34181779 = Some (ShiftImm ALU_SLL 5 19 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa44 *)
Lemma RF_inflate_xa44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa44)%Z)) : word) = Some 1093667387. Proof. vm_refl. Qed.
Lemma RE_inflate_xa44 : is_ecall 1093667387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa44 : decode_any 1093667387 = Some (Op32 ALU_SUB 20 0 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa48 *)
Lemma RF_inflate_xa48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa48)%Z)) : word) = Some 34577171. Proof. vm_refl. Qed.
Lemma RE_inflate_xa48 : is_ecall 34577171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa48 : decode_any 34577171 = Some (ShiftImm ALU_SLL 22 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa4c *)
Lemma RF_inflate_xa4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa4c)%Z)) : word) = Some 33739667. Proof. vm_refl. Qed.
Lemma RE_inflate_xa4c : is_ecall 33739667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa4c : decode_any 33739667 = Some (ShiftImm ALU_SRL 7 5 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa50 *)
Lemma RF_inflate_xa50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa50)%Z)) : word) = Some 34296595. Proof. vm_refl. Qed.
Lemma RE_inflate_xa50 : is_ecall 34296595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa50 : decode_any 34296595 = Some (ShiftImm ALU_SRL 6 22 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa54 *)
Lemma RF_inflate_xa54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa54)%Z)) : word) = Some 623251. Proof. vm_refl. Qed.
Lemma RE_inflate_xa54 : is_ecall 623251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa54 : decode_any 623251 = Some (OpImm ALU_ADD 5 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa58 *)
Lemma RF_inflate_xa58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa58)%Z)) : word) = Some 560659. Proof. vm_refl. Qed.
Lemma RE_inflate_xa58 : is_ecall 560659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa58 : decode_any 560659 = Some (OpImm ALU_ADD 28 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa5c *)
Lemma RF_inflate_xa5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa5c)%Z)) : word) = Some 560403. Proof. vm_refl. Qed.
Lemma RE_inflate_xa5c : is_ecall 560403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa5c : decode_any 560403 = Some (OpImm ALU_ADD 26 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa60 *)
Lemma RF_inflate_xa60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa60)%Z)) : word) = Some 1018771. Proof. vm_refl. Qed.
Lemma RE_inflate_xa60 : is_ecall 1018771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa60 : decode_any 1018771 = Some (OpImm ALU_ADD 23 31 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa64 *)
Lemma RF_inflate_xa64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa64)%Z)) : word) = Some 3055251. Proof. vm_refl. Qed.
Lemma RE_inflate_xa64 : is_ecall 3055251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa64 : decode_any 3055251 = Some (ShiftImm ALU_SLL 29 29 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa68 *)
Lemma RF_inflate_xa68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa68)%Z)) : word) = Some 30871219. Proof. vm_refl. Qed.
Lemma RE_inflate_xa68 : is_ecall 30871219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa68 : decode_any 30871219 = Some (Op ALU_ADD 29 14 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa6c *)
Lemma RF_inflate_xa6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa6c)%Z)) : word) = Some 3071747. Proof. vm_refl. Qed.
Lemma RE_inflate_xa6c : is_ecall 3071747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa6c : decode_any 3071747 = Some (Load SZ2 false 30 29 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa70 *)
Lemma RF_inflate_xa70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa70)%Z)) : word) = Some 974467. Proof. vm_refl. Qed.
Lemma RE_inflate_xa70 : is_ecall 974467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa70 : decode_any 974467 = Some (Load SZ2 false 29 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa74 *)
Lemma RF_inflate_xa74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa74)%Z)) : word) = Some 17768211. Proof. vm_refl. Qed.
Lemma RE_inflate_xa74 : is_ecall 17768211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa74 : decode_any 17768211 = Some (ShiftImm ALU_SLL 30 30 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa78 *)
Lemma RF_inflate_xa78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa78)%Z)) : word) = Some 31419443. Proof. vm_refl. Qed.
Lemma RE_inflate_xa78 : is_ecall 31419443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa78 : decode_any 31419443 = Some (Op ALU_OR 24 30 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa7c *)
Lemma RF_inflate_xa7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa7c)%Z)) : word) = Some 9199251. Proof. vm_refl. Qed.
Lemma RE_inflate_xa7c : is_ecall 9199251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa7c : decode_any 9199251 = Some (ShiftImm ALU_SRL 29 24 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa80 *)
Lemma RF_inflate_xa80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa80)%Z)) : word) = Some 268369683. Proof. vm_refl. Qed.
Lemma RE_inflate_xa80 : is_ecall 268369683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa80 : decode_any 268369683 = Some (OpImm ALU_AND 30 29 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa84 *)
Lemma RF_inflate_xa84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa84)%Z)) : word) = Some 132380771. Proof. vm_refl. Qed.
Lemma RE_inflate_xa84 : is_ecall 132380771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa84 : decode_any 132380771 = Some (Branch BC_GEU 7 30 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa88 *)
Lemma RF_inflate_xa88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa88)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_xa88 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa88 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa8c *)
Lemma RF_inflate_xa8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa8c)%Z)) : word) = Some 483397743. Proof. vm_refl. Qed.
Lemma RE_inflate_xa8c : is_ecall 483397743 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa8c : decode_any 483397743 = Some (Jal 0 6604, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa90 *)
Lemma RF_inflate_xa90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa90)%Z)) : word) = Some 1969683. Proof. vm_refl. Qed.
Lemma RE_inflate_xa90 : is_ecall 1969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa90 : decode_any 1969683 = Some (OpImm ALU_ADD 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa94 *)
Lemma RF_inflate_xa94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa94)%Z)) : word) = Some 2100883. Proof. vm_refl. Qed.
Lemma RE_inflate_xa94 : is_ecall 2100883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa94 : decode_any 2100883 = Some (OpImm ALU_ADD 29 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa98 *)
Lemma RF_inflate_xa98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa98)%Z)) : word) = Some 31356003. Proof. vm_refl. Qed.
Lemma RE_inflate_xa98 : is_ecall 31356003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa98 : decode_any 31356003 = Some (Branch BC_GEU 28 29 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xa9c *)
Lemma RF_inflate_xa9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xa9c)%Z)) : word) = Some 1515196527. Proof. vm_refl. Qed.
Lemma RE_inflate_xa9c : is_ecall 1515196527 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xa9c : decode_any 1515196527 = Some (Jal 0 7588, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaa0 *)
Lemma RF_inflate_xaa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaa0)%Z)) : word) = Some 66064019. Proof. vm_refl. Qed.
Lemma RE_inflate_xaa0 : is_ecall 66064019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaa0 : decode_any 66064019 = Some (OpImm ALU_ADD 29 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaa4 *)
Lemma RF_inflate_xaa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaa4)%Z)) : word) = Some 8320099. Proof. vm_refl. Qed.
Lemma RE_inflate_xaa4 : is_ecall 8320099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaa4 : decode_any 8320099 = Some (Branch BC_GEU 29 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaa8 *)
Lemma RF_inflate_xaa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaa8)%Z)) : word) = Some 1502613615. Proof. vm_refl. Qed.
Lemma RE_inflate_xaa8 : is_ecall 1502613615 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaa8 : decode_any 1502613615 = Some (Jal 0 7576, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaac *)
Lemma RF_inflate_xaac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaac)%Z)) : word) = Some 872067. Proof. vm_refl. Qed.
Lemma RE_inflate_xaac : is_ecall 872067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaac : decode_any 872067 = Some (Load SZ1 false 29 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xab0 *)
Lemma RF_inflate_xab0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xab0)%Z)) : word) = Some 8298163. Proof. vm_refl. Qed.
Lemma RE_inflate_xab0 : is_ecall 8298163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xab0 : decode_any 8298163 = Some (Op ALU_SLL 29 29 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xab4 *)
Lemma RF_inflate_xab4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xab4)%Z)) : word) = Some 27167923. Proof. vm_refl. Qed.
Lemma RE_inflate_xab4 : is_ecall 27167923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xab4 : decode_any 27167923 = Some (Op ALU_ADD 25 29 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xab8 *)
Lemma RF_inflate_xab8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xab8)%Z)) : word) = Some 26738355. Proof. vm_refl. Qed.
Lemma RE_inflate_xab8 : is_ecall 26738355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xab8 : decode_any 26738355 = Some (Op ALU_AND 29 15 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xabc *)
Lemma RF_inflate_xabc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xabc)%Z)) : word) = Some 3055379. Proof. vm_refl. Qed.
Lemma RE_inflate_xabc : is_ecall 3055379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xabc : decode_any 3055379 = Some (ShiftImm ALU_SLL 30 29 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xac0 *)
Lemma RF_inflate_xac0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xac0)%Z)) : word) = Some 15666995. Proof. vm_refl. Qed.
Lemma RE_inflate_xac0 : is_ecall 15666995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xac0 : decode_any 15666995 = Some (Op ALU_ADD 30 30 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xac4 *)
Lemma RF_inflate_xac4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xac4)%Z)) : word) = Some 15692899. Proof. vm_refl. Qed.
Lemma RE_inflate_xac4 : is_ecall 15692899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xac4 : decode_any 15692899 = Some (Branch BC_GEU 30 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xac8 *)
Lemma RF_inflate_xac8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xac8)%Z)) : word) = Some 1469059183. Proof. vm_refl. Qed.
Lemma RE_inflate_xac8 : is_ecall 1469059183 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xac8 : decode_any 1469059183 = Some (Jal 0 7544, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xacc *)
Lemma RF_inflate_xacc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xacc)%Z)) : word) = Some 1903891. Proof. vm_refl. Qed.
Lemma RE_inflate_xacc : is_ecall 1903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xacc : decode_any 1903891 = Some (OpImm ALU_ADD 26 26 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xad0 *)
Lemma RF_inflate_xad0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xad0)%Z)) : word) = Some 8618899. Proof. vm_refl. Qed.
Lemma RE_inflate_xad0 : is_ecall 8618899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xad0 : decode_any 8618899 = Some (OpImm ALU_ADD 7 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xad4 *)
Lemma RF_inflate_xad4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xad4)%Z)) : word) = Some 2047763. Proof. vm_refl. Qed.
Lemma RE_inflate_xad4 : is_ecall 2047763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xad4 : decode_any 2047763 = Some (OpImm ALU_SLTU 30 30 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xad8 *)
Lemma RF_inflate_xad8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xad8)%Z)) : word) = Some 4287236627. Proof. vm_refl. Qed.
Lemma RE_inflate_xad8 : is_ecall 4287236627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xad8 : decode_any 4287236627 = Some (OpImm ALU_ADD 20 20 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xadc *)
Lemma RF_inflate_xadc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xadc)%Z)) : word) = Some 4294116115. Proof. vm_refl. Qed.
Lemma RE_inflate_xadc : is_ecall 4294116115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xadc : decode_any 4294116115 = Some (OpImm ALU_ADD 6 6 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xae0 *)
Lemma RF_inflate_xae0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xae0)%Z)) : word) = Some 32165683. Proof. vm_refl. Qed.
Lemma RE_inflate_xae0 : is_ecall 32165683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xae0 : decode_any 32165683 = Some (Op ALU_XOR 30 21 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xae4 *)
Lemma RF_inflate_xae4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xae4)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_xae4 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xae4 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xae8 *)
Lemma RF_inflate_xae8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xae8)%Z)) : word) = Some 8553107. Proof. vm_refl. Qed.
Lemma RE_inflate_xae8 : is_ecall 8553107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xae8 : decode_any 8553107 = Some (OpImm ALU_ADD 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaec *)
Lemma RF_inflate_xaec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaec)%Z)) : word) = Some 4128185571. Proof. vm_refl. Qed.
Lemma RE_inflate_xaec : is_ecall 4128185571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaec : decode_any 4128185571 = Some (Branch BC_NE 30 0 8056, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaf0 *)
Lemma RF_inflate_xaf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaf0)%Z)) : word) = Some 1427116143. Proof. vm_refl. Qed.
Lemma RE_inflate_xaf0 : is_ecall 1427116143 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaf0 : decode_any 1427116143 = Some (Jal 0 7504, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaf4 *)
Lemma RF_inflate_xaf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaf4)%Z)) : word) = Some 21782419. Proof. vm_refl. Qed.
Lemma RE_inflate_xaf4 : is_ecall 21782419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaf4 : decode_any 21782419 = Some (ShiftImm ALU_SRL 31 24 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xaf8 *)
Lemma RF_inflate_xaf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xaf8)%Z)) : word) = Some 17586323. Proof. vm_refl. Qed.
Lemma RE_inflate_xaf8 : is_ecall 17586323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xaf8 : decode_any 17586323 = Some (ShiftImm ALU_SRL 17 24 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xafc *)
Lemma RF_inflate_xafc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xafc)%Z)) : word) = Some 101684323. Proof. vm_refl. Qed.
Lemma RE_inflate_xafc : is_ecall 101684323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xafc : decode_any 101684323 = Some (Branch BC_NE 31 0 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb00 *)
Lemma RF_inflate_xb00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb00)%Z)) : word) = Some 66060947. Proof. vm_refl. Qed.
Lemma RE_inflate_xb00 : is_ecall 66060947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb00 : decode_any 66060947 = Some (OpImm ALU_ADD 5 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb04 *)
Lemma RF_inflate_xb04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb04)%Z)) : word) = Some 31650915. Proof. vm_refl. Qed.
Lemma RE_inflate_xb04 : is_ecall 31650915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb04 : decode_any 31650915 = Some (Branch BC_GEU 5 30 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb08 *)
Lemma RF_inflate_xb08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb08)%Z)) : word) = Some 1401950319. Proof. vm_refl. Qed.
Lemma RE_inflate_xb08 : is_ecall 1401950319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb08 : decode_any 1401950319 = Some (Jal 0 7480, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb0c *)
Lemma RF_inflate_xb0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb0c)%Z)) : word) = Some 1573531. Proof. vm_refl. Qed.
Lemma RE_inflate_xb0c : is_ecall 1573531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb0c : decode_any 1573531 = Some (OpImm32 5 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb10 *)
Lemma RF_inflate_xb10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb10)%Z)) : word) = Some 334496531. Proof. vm_refl. Qed.
Lemma RE_inflate_xb10 : is_ecall 334496531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb10 : decode_any 334496531 = Some (OpImm ALU_ADD 6 0 319, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb14 *)
Lemma RF_inflate_xb14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb14)%Z)) : word) = Some 139734563. Proof. vm_refl. Qed.
Lemma RE_inflate_xb14 : is_ecall 139734563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb14 : decode_any 139734563 = Some (Store SZ4 8 5 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb18 *)
Lemma RF_inflate_xb18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb18)%Z)) : word) = Some 17003619. Proof. vm_refl. Qed.
Lemma RE_inflate_xb18 : is_ecall 17003619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb18 : decode_any 17003619 = Some (Branch BC_GEU 6 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb1c *)
Lemma RF_inflate_xb1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb1c)%Z)) : word) = Some 1380978799. Proof. vm_refl. Qed.
Lemma RE_inflate_xb1c : is_ecall 1380978799 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb1c : decode_any 1380978799 = Some (Jal 0 7460, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb20 *)
Lemma RF_inflate_xb20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb20)%Z)) : word) = Some 1579027. Proof. vm_refl. Qed.
Lemma RE_inflate_xb20 : is_ecall 1579027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb20 : decode_any 1579027 = Some (ShiftImm ALU_SLL 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb24 *)
Lemma RF_inflate_xb24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb24)%Z)) : word) = Some 125907715. Proof. vm_refl. Qed.
Lemma RE_inflate_xb24 : is_ecall 125907715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb24 : decode_any 125907715 = Some (Load SZ8 true 6 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb28 *)
Lemma RF_inflate_xb28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb28)%Z)) : word) = Some 17003619. Proof. vm_refl. Qed.
Lemma RE_inflate_xb28 : is_ecall 17003619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb28 : decode_any 17003619 = Some (Branch BC_GEU 6 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb2c *)
Lemma RF_inflate_xb2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb2c)%Z)) : word) = Some 1364201583. Proof. vm_refl. Qed.
Lemma RE_inflate_xb2c : is_ecall 1364201583 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb2c : decode_any 1364201583 = Some (Jal 0 7444, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb30 *)
Lemma RF_inflate_xb30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb30)%Z)) : word) = Some 31251635. Proof. vm_refl. Qed.
Lemma RE_inflate_xb30 : is_ecall 31251635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb30 : decode_any 31251635 = Some (Op ALU_SRL 25 25 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb34 *)
Lemma RF_inflate_xb34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb34)%Z)) : word) = Some 51125267. Proof. vm_refl. Qed.
Lemma RE_inflate_xb34 : is_ecall 51125267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb34 : decode_any 51125267 = Some (ShiftImm ALU_SLL 24 24 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb38 *)
Lemma RF_inflate_xb38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb38)%Z)) : word) = Some 1094714171. Proof. vm_refl. Qed.
Lemma RE_inflate_xb38 : is_ecall 1094714171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb38 : decode_any 1094714171 = Some (Op32 ALU_SUB 6 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb3c *)
Lemma RF_inflate_xb3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb3c)%Z)) : word) = Some 134296451. Proof. vm_refl. Qed.
Lemma RE_inflate_xb3c : is_ecall 134296451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb3c : decode_any 134296451 = Some (Load SZ8 true 7 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb40 *)
Lemma RF_inflate_xb40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb40)%Z)) : word) = Some 17008691. Proof. vm_refl. Qed.
Lemma RE_inflate_xb40 : is_ecall 17008691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb40 : decode_any 17008691 = Some (Op ALU_ADD 16 7 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb44 *)
Lemma RF_inflate_xb44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb44)%Z)) : word) = Some 59528083. Proof. vm_refl. Qed.
Lemma RE_inflate_xb44 : is_ecall 59528083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb44 : decode_any 59528083 = Some (ShiftImm ALU_SRL 7 24 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb48 *)
Lemma RF_inflate_xb48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb48)%Z)) : word) = Some 1081280955. Proof. vm_refl. Qed.
Lemma RE_inflate_xb48 : is_ecall 1081280955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb48 : decode_any 1081280955 = Some (Op32 ALU_SUB 19 6 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb4c *)
Lemma RF_inflate_xb4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb4c)%Z)) : word) = Some 18354211. Proof. vm_refl. Qed.
Lemma RE_inflate_xb4c : is_ecall 18354211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb4c : decode_any 18354211 = Some (Store SZ2 16 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb50 *)
Lemma RF_inflate_xb50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb50)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_xb50 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb50 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb54 *)
Lemma RF_inflate_xb54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb54)%Z)) : word) = Some 757651. Proof. vm_refl. Qed.
Lemma RE_inflate_xb54 : is_ecall 757651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb54 : decode_any 757651 = Some (OpImm ALU_ADD 31 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb58 *)
Lemma RF_inflate_xb58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb58)%Z)) : word) = Some 165907. Proof. vm_refl. Qed.
Lemma RE_inflate_xb58 : is_ecall 165907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb58 : decode_any 165907 = Some (OpImm ALU_ADD 16 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb5c *)
Lemma RF_inflate_xb5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb5c)%Z)) : word) = Some 3937593571. Proof. vm_refl. Qed.
Lemma RE_inflate_xb5c : is_ecall 3937593571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb5c : decode_any 3937593571 = Some (Branch BC_LTU 5 11 7856, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb60 *)
Lemma RF_inflate_xb60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb60)%Z)) : word) = Some 608174191. Proof. vm_refl. Qed.
Lemma RE_inflate_xb60 : is_ecall 608174191 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb60 : decode_any 608174191 = Some (Jal 0 580, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb64 *)
Lemma RF_inflate_xb64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb64)%Z)) : word) = Some 16781203. Proof. vm_refl. Qed.
Lemma RE_inflate_xb64 : is_ecall 16781203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb64 : decode_any 16781203 = Some (OpImm ALU_ADD 31 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb68 *)
Lemma RF_inflate_xb68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb68)%Z)) : word) = Some 1094715835. Proof. vm_refl. Qed.
Lemma RE_inflate_xb68 : is_ecall 1094715835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb68 : decode_any 1094715835 = Some (Op32 ALU_SUB 19 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb6c *)
Lemma RF_inflate_xb6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb6c)%Z)) : word) = Some 133726819. Proof. vm_refl. Qed.
Lemma RE_inflate_xb6c : is_ecall 133726819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb6c : decode_any 133726819 = Some (Branch BC_EQ 17 31 100, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb70 *)
Lemma RF_inflate_xb70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb70)%Z)) : word) = Some 17829779. Proof. vm_refl. Qed.
Lemma RE_inflate_xb70 : is_ecall 17829779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb70 : decode_any 17829779 = Some (OpImm ALU_ADD 31 0 17, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb74 *)
Lemma RF_inflate_xb74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb74)%Z)) : word) = Some 200841827. Proof. vm_refl. Qed.
Lemma RE_inflate_xb74 : is_ecall 200841827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb74 : decode_any 200841827 = Some (Branch BC_NE 17 31 180, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb78 *)
Lemma RF_inflate_xb78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb78)%Z)) : word) = Some 4132755. Proof. vm_refl. Qed.
Lemma RE_inflate_xb78 : is_ecall 4132755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb78 : decode_any 4132755 = Some (OpImm ALU_ADD 31 30 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb7c *)
Lemma RF_inflate_xb7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb7c)%Z)) : word) = Some 301593187. Proof. vm_refl. Qed.
Lemma RE_inflate_xb7c : is_ecall 301593187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb7c : decode_any 301593187 = Some (Branch BC_GEU 19 31 260, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb80 *)
Lemma RF_inflate_xb80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb80)%Z)) : word) = Some 854419. Proof. vm_refl. Qed.
Lemma RE_inflate_xb80 : is_ecall 854419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb80 : decode_any 854419 = Some (OpImm ALU_ADD 19 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb84 *)
Lemma RF_inflate_xb84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb84)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_xb84 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb84 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb88 *)
Lemma RF_inflate_xb88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb88)%Z)) : word) = Some 475009135. Proof. vm_refl. Qed.
Lemma RE_inflate_xb88 : is_ecall 475009135 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb88 : decode_any 475009135 = Some (Jal 0 6596, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb8c *)
Lemma RF_inflate_xb8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb8c)%Z)) : word) = Some 1969683. Proof. vm_refl. Qed.
Lemma RE_inflate_xb8c : is_ecall 1969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb8c : decode_any 1969683 = Some (OpImm ALU_ADD 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb90 *)
Lemma RF_inflate_xb90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb90)%Z)) : word) = Some 2099347. Proof. vm_refl. Qed.
Lemma RE_inflate_xb90 : is_ecall 2099347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb90 : decode_any 2099347 = Some (OpImm ALU_ADD 17 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb94 *)
Lemma RF_inflate_xb94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb94)%Z)) : word) = Some 18773091. Proof. vm_refl. Qed.
Lemma RE_inflate_xb94 : is_ecall 18773091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb94 : decode_any 18773091 = Some (Branch BC_GEU 28 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb98 *)
Lemma RF_inflate_xb98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb98)%Z)) : word) = Some 1250955375. Proof. vm_refl. Qed.
Lemma RE_inflate_xb98 : is_ecall 1250955375 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb98 : decode_any 1250955375 = Some (Jal 0 7336, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xb9c *)
Lemma RF_inflate_xb9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xb9c)%Z)) : word) = Some 66062483. Proof. vm_refl. Qed.
Lemma RE_inflate_xb9c : is_ecall 66062483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xb9c : decode_any 66062483 = Some (OpImm ALU_ADD 17 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xba0 *)
Lemma RF_inflate_xba0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xba0)%Z)) : word) = Some 7926883. Proof. vm_refl. Qed.
Lemma RE_inflate_xba0 : is_ecall 7926883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xba0 : decode_any 7926883 = Some (Branch BC_GEU 17 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xba4 *)
Lemma RF_inflate_xba4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xba4)%Z)) : word) = Some 1238372463. Proof. vm_refl. Qed.
Lemma RE_inflate_xba4 : is_ecall 1238372463 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xba4 : decode_any 1238372463 = Some (Jal 0 7324, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xba8 *)
Lemma RF_inflate_xba8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xba8)%Z)) : word) = Some 641539. Proof. vm_refl. Qed.
Lemma RE_inflate_xba8 : is_ecall 641539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xba8 : decode_any 641539 = Some (Load SZ1 false 20 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbac *)
Lemma RF_inflate_xbac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbac)%Z)) : word) = Some 1673363. Proof. vm_refl. Qed.
Lemma RE_inflate_xbac : is_ecall 1673363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbac : decode_any 1673363 = Some (OpImm ALU_ADD 17 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbb0 *)
Lemma RF_inflate_xbb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbb0)%Z)) : word) = Some 8553107. Proof. vm_refl. Qed.
Lemma RE_inflate_xbb0 : is_ecall 8553107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbb0 : decode_any 8553107 = Some (OpImm ALU_ADD 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbb4 *)
Lemma RF_inflate_xbb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbb4)%Z)) : word) = Some 8001971. Proof. vm_refl. Qed.
Lemma RE_inflate_xbb4 : is_ecall 8001971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbb4 : decode_any 8001971 = Some (Op ALU_SLL 19 20 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbb8 *)
Lemma RF_inflate_xbb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbb8)%Z)) : word) = Some 8618899. Proof. vm_refl. Qed.
Lemma RE_inflate_xbb8 : is_ecall 8618899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbb8 : decode_any 8618899 = Some (OpImm ALU_ADD 7 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbbc *)
Lemma RF_inflate_xbbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbbc)%Z)) : word) = Some 26840243. Proof. vm_refl. Qed.
Lemma RE_inflate_xbbc : is_ecall 26840243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbbc : decode_any 26840243 = Some (Op ALU_ADD 25 19 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbc0 *)
Lemma RF_inflate_xbc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbc0)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_xbc0 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbc0 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbc4 *)
Lemma RF_inflate_xbc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbc4)%Z)) : word) = Some 559507. Proof. vm_refl. Qed.
Lemma RE_inflate_xbc4 : is_ecall 559507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbc4 : decode_any 559507 = Some (OpImm ALU_ADD 19 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbc8 *)
Lemma RF_inflate_xbc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbc8)%Z)) : word) = Some 4227067619. Proof. vm_refl. Qed.
Lemma RE_inflate_xbc8 : is_ecall 4227067619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbc8 : decode_any 4227067619 = Some (Branch BC_LTU 7 31 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbcc *)
Lemma RF_inflate_xbcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbcc)%Z)) : word) = Some 197132399. Proof. vm_refl. Qed.
Lemma RE_inflate_xbcc : is_ecall 197132399 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbcc : decode_any 197132399 = Some (Jal 0 188, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbd0 *)
Lemma RF_inflate_xbd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbd0)%Z)) : word) = Some 3084179. Proof. vm_refl. Qed.
Lemma RE_inflate_xbd0 : is_ecall 3084179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbd0 : decode_any 3084179 = Some (OpImm ALU_ADD 31 30 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbd4 *)
Lemma RF_inflate_xbd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbd4)%Z)) : word) = Some 268038243. Proof. vm_refl. Qed.
Lemma RE_inflate_xbd4 : is_ecall 268038243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbd4 : decode_any 268038243 = Some (Branch BC_GEU 19 31 224, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbd8 *)
Lemma RF_inflate_xbd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbd8)%Z)) : word) = Some 854419. Proof. vm_refl. Qed.
Lemma RE_inflate_xbd8 : is_ecall 854419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbd8 : decode_any 854419 = Some (OpImm ALU_ADD 19 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbdc *)
Lemma RF_inflate_xbdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbdc)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_xbdc : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbdc : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbe0 *)
Lemma RF_inflate_xbe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbe0)%Z)) : word) = Some 382734447. Proof. vm_refl. Qed.
Lemma RE_inflate_xbe0 : is_ecall 382734447 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbe0 : decode_any 382734447 = Some (Jal 0 6508, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbe4 *)
Lemma RF_inflate_xbe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbe4)%Z)) : word) = Some 1969683. Proof. vm_refl. Qed.
Lemma RE_inflate_xbe4 : is_ecall 1969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbe4 : decode_any 1969683 = Some (OpImm ALU_ADD 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbe8 *)
Lemma RF_inflate_xbe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbe8)%Z)) : word) = Some 2099347. Proof. vm_refl. Qed.
Lemma RE_inflate_xbe8 : is_ecall 2099347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbe8 : decode_any 2099347 = Some (OpImm ALU_ADD 17 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbec *)
Lemma RF_inflate_xbec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbec)%Z)) : word) = Some 18773091. Proof. vm_refl. Qed.
Lemma RE_inflate_xbec : is_ecall 18773091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbec : decode_any 18773091 = Some (Branch BC_GEU 28 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbf0 *)
Lemma RF_inflate_xbf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbf0)%Z)) : word) = Some 1158680687. Proof. vm_refl. Qed.
Lemma RE_inflate_xbf0 : is_ecall 1158680687 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbf0 : decode_any 1158680687 = Some (Jal 0 7248, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbf4 *)
Lemma RF_inflate_xbf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbf4)%Z)) : word) = Some 66062483. Proof. vm_refl. Qed.
Lemma RE_inflate_xbf4 : is_ecall 66062483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbf4 : decode_any 66062483 = Some (OpImm ALU_ADD 17 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbf8 *)
Lemma RF_inflate_xbf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbf8)%Z)) : word) = Some 7926883. Proof. vm_refl. Qed.
Lemma RE_inflate_xbf8 : is_ecall 7926883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbf8 : decode_any 7926883 = Some (Branch BC_GEU 17 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xbfc *)
Lemma RF_inflate_xbfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xbfc)%Z)) : word) = Some 1146097775. Proof. vm_refl. Qed.
Lemma RE_inflate_xbfc : is_ecall 1146097775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xbfc : decode_any 1146097775 = Some (Jal 0 7236, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc00 *)
Lemma RF_inflate_xc00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc00)%Z)) : word) = Some 641539. Proof. vm_refl. Qed.
Lemma RE_inflate_xc00 : is_ecall 641539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc00 : decode_any 641539 = Some (Load SZ1 false 20 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc04 *)
Lemma RF_inflate_xc04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc04)%Z)) : word) = Some 1673363. Proof. vm_refl. Qed.
Lemma RE_inflate_xc04 : is_ecall 1673363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc04 : decode_any 1673363 = Some (OpImm ALU_ADD 17 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc08 *)
Lemma RF_inflate_xc08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc08)%Z)) : word) = Some 8553107. Proof. vm_refl. Qed.
Lemma RE_inflate_xc08 : is_ecall 8553107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc08 : decode_any 8553107 = Some (OpImm ALU_ADD 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc0c *)
Lemma RF_inflate_xc0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc0c)%Z)) : word) = Some 8001971. Proof. vm_refl. Qed.
Lemma RE_inflate_xc0c : is_ecall 8001971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc0c : decode_any 8001971 = Some (Op ALU_SLL 19 20 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc10 *)
Lemma RF_inflate_xc10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc10)%Z)) : word) = Some 8618899. Proof. vm_refl. Qed.
Lemma RE_inflate_xc10 : is_ecall 8618899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc10 : decode_any 8618899 = Some (OpImm ALU_ADD 7 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc14 *)
Lemma RF_inflate_xc14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc14)%Z)) : word) = Some 26840243. Proof. vm_refl. Qed.
Lemma RE_inflate_xc14 : is_ecall 26840243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc14 : decode_any 26840243 = Some (Op ALU_ADD 25 19 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc18 *)
Lemma RF_inflate_xc18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc18)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_xc18 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc18 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc1c *)
Lemma RF_inflate_xc1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc1c)%Z)) : word) = Some 559507. Proof. vm_refl. Qed.
Lemma RE_inflate_xc1c : is_ecall 559507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc1c : decode_any 559507 = Some (OpImm ALU_ADD 19 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc20 *)
Lemma RF_inflate_xc20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc20)%Z)) : word) = Some 4227067619. Proof. vm_refl. Qed.
Lemma RE_inflate_xc20 : is_ecall 4227067619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc20 : decode_any 4227067619 = Some (Branch BC_LTU 7 31 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc24 *)
Lemma RF_inflate_xc24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc24)%Z)) : word) = Some 159383663. Proof. vm_refl. Qed.
Lemma RE_inflate_xc24 : is_ecall 159383663 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc24 : decode_any 159383663 = Some (Jal 0 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc28 *)
Lemma RF_inflate_xc28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc28)%Z)) : word) = Some 8327059. Proof. vm_refl. Qed.
Lemma RE_inflate_xc28 : is_ecall 8327059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc28 : decode_any 8327059 = Some (OpImm ALU_ADD 31 30 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc2c *)
Lemma RF_inflate_xc2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc2c)%Z)) : word) = Some 268039779. Proof. vm_refl. Qed.
Lemma RE_inflate_xc2c : is_ecall 268039779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc2c : decode_any 268039779 = Some (Branch BC_GEU 19 31 236, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc30 *)
Lemma RF_inflate_xc30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc30)%Z)) : word) = Some 854419. Proof. vm_refl. Qed.
Lemma RE_inflate_xc30 : is_ecall 854419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc30 : decode_any 854419 = Some (OpImm ALU_ADD 19 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc34 *)
Lemma RF_inflate_xc34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc34)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_xc34 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc34 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc38 *)
Lemma RF_inflate_xc38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc38)%Z)) : word) = Some 290459759. Proof. vm_refl. Qed.
Lemma RE_inflate_xc38 : is_ecall 290459759 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc38 : decode_any 290459759 = Some (Jal 0 6420, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc3c *)
Lemma RF_inflate_xc3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc3c)%Z)) : word) = Some 1969683. Proof. vm_refl. Qed.
Lemma RE_inflate_xc3c : is_ecall 1969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc3c : decode_any 1969683 = Some (OpImm ALU_ADD 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc40 *)
Lemma RF_inflate_xc40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc40)%Z)) : word) = Some 2099347. Proof. vm_refl. Qed.
Lemma RE_inflate_xc40 : is_ecall 2099347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc40 : decode_any 2099347 = Some (OpImm ALU_ADD 17 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc44 *)
Lemma RF_inflate_xc44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc44)%Z)) : word) = Some 18773091. Proof. vm_refl. Qed.
Lemma RE_inflate_xc44 : is_ecall 18773091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc44 : decode_any 18773091 = Some (Branch BC_GEU 28 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc48 *)
Lemma RF_inflate_xc48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc48)%Z)) : word) = Some 1066405999. Proof. vm_refl. Qed.
Lemma RE_inflate_xc48 : is_ecall 1066405999 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc48 : decode_any 1066405999 = Some (Jal 0 7160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc4c *)
Lemma RF_inflate_xc4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc4c)%Z)) : word) = Some 66062483. Proof. vm_refl. Qed.
Lemma RE_inflate_xc4c : is_ecall 66062483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc4c : decode_any 66062483 = Some (OpImm ALU_ADD 17 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc50 *)
Lemma RF_inflate_xc50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc50)%Z)) : word) = Some 7926883. Proof. vm_refl. Qed.
Lemma RE_inflate_xc50 : is_ecall 7926883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc50 : decode_any 7926883 = Some (Branch BC_GEU 17 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc54 *)
Lemma RF_inflate_xc54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc54)%Z)) : word) = Some 1053823087. Proof. vm_refl. Qed.
Lemma RE_inflate_xc54 : is_ecall 1053823087 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc54 : decode_any 1053823087 = Some (Jal 0 7148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc58 *)
Lemma RF_inflate_xc58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc58)%Z)) : word) = Some 641539. Proof. vm_refl. Qed.
Lemma RE_inflate_xc58 : is_ecall 641539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc58 : decode_any 641539 = Some (Load SZ1 false 20 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc5c *)
Lemma RF_inflate_xc5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc5c)%Z)) : word) = Some 1673363. Proof. vm_refl. Qed.
Lemma RE_inflate_xc5c : is_ecall 1673363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc5c : decode_any 1673363 = Some (OpImm ALU_ADD 17 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc60 *)
Lemma RF_inflate_xc60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc60)%Z)) : word) = Some 8553107. Proof. vm_refl. Qed.
Lemma RE_inflate_xc60 : is_ecall 8553107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc60 : decode_any 8553107 = Some (OpImm ALU_ADD 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc64 *)
Lemma RF_inflate_xc64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc64)%Z)) : word) = Some 8001971. Proof. vm_refl. Qed.
Lemma RE_inflate_xc64 : is_ecall 8001971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc64 : decode_any 8001971 = Some (Op ALU_SLL 19 20 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc68 *)
Lemma RF_inflate_xc68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc68)%Z)) : word) = Some 8618899. Proof. vm_refl. Qed.
Lemma RE_inflate_xc68 : is_ecall 8618899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc68 : decode_any 8618899 = Some (OpImm ALU_ADD 7 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc6c *)
Lemma RF_inflate_xc6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc6c)%Z)) : word) = Some 26840243. Proof. vm_refl. Qed.
Lemma RE_inflate_xc6c : is_ecall 26840243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc6c : decode_any 26840243 = Some (Op ALU_ADD 25 19 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc70 *)
Lemma RF_inflate_xc70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc70)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_xc70 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc70 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc74 *)
Lemma RF_inflate_xc74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc74)%Z)) : word) = Some 559507. Proof. vm_refl. Qed.
Lemma RE_inflate_xc74 : is_ecall 559507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc74 : decode_any 559507 = Some (OpImm ALU_ADD 19 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc78 *)
Lemma RF_inflate_xc78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc78)%Z)) : word) = Some 4227067619. Proof. vm_refl. Qed.
Lemma RE_inflate_xc78 : is_ecall 4227067619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc78 : decode_any 4227067619 = Some (Branch BC_LTU 7 31 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc7c *)
Lemma RF_inflate_xc7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc7c)%Z)) : word) = Some 171966575. Proof. vm_refl. Qed.
Lemma RE_inflate_xc7c : is_ecall 171966575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc7c : decode_any 171966575 = Some (Jal 0 164, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc80 *)
Lemma RF_inflate_xc80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc80)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_xc80 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc80 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc84 *)
Lemma RF_inflate_xc84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc84)%Z)) : word) = Some 623251. Proof. vm_refl. Qed.
Lemma RE_inflate_xc84 : is_ecall 623251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc84 : decode_any 623251 = Some (OpImm ALU_ADD 5 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc88 *)
Lemma RF_inflate_xc88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc88)%Z)) : word) = Some 66061075. Proof. vm_refl. Qed.
Lemma RE_inflate_xc88 : is_ecall 66061075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc88 : decode_any 66061075 = Some (OpImm ALU_ADD 6 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc8c *)
Lemma RF_inflate_xc8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc8c)%Z)) : word) = Some 31683683. Proof. vm_refl. Qed.
Lemma RE_inflate_xc8c : is_ecall 31683683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc8c : decode_any 31683683 = Some (Branch BC_GEU 6 30 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc90 *)
Lemma RF_inflate_xc90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc90)%Z)) : word) = Some 990908527. Proof. vm_refl. Qed.
Lemma RE_inflate_xc90 : is_ecall 990908527 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc90 : decode_any 990908527 = Some (Jal 0 7088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc94 *)
Lemma RF_inflate_xc94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc94)%Z)) : word) = Some 787. Proof. vm_refl. Qed.
Lemma RE_inflate_xc94 : is_ecall 787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc94 : decode_any 787 = Some (OpImm ALU_ADD 6 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc98 *)
Lemma RF_inflate_xc98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc98)%Z)) : word) = Some 31249331. Proof. vm_refl. Qed.
Lemma RE_inflate_xc98 : is_ecall 31249331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc98 : decode_any 31249331 = Some (Op ALU_SRL 7 25 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xc9c *)
Lemma RF_inflate_xc9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xc9c)%Z)) : word) = Some 1105365435. Proof. vm_refl. Qed.
Lemma RE_inflate_xc9c : is_ecall 1105365435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xc9c : decode_any 1105365435 = Some (Op32 ALU_SUB 19 5 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xca0 *)
Lemma RF_inflate_xca0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xca0)%Z)) : word) = Some 7598739. Proof. vm_refl. Qed.
Lemma RE_inflate_xca0 : is_ecall 7598739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xca0 : decode_any 7598739 = Some (OpImm ALU_AND 5 7 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xca4 *)
Lemma RF_inflate_xca4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xca4)%Z)) : word) = Some 3398803. Proof. vm_refl. Qed.
Lemma RE_inflate_xca4 : is_ecall 3398803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xca4 : decode_any 3398803 = Some (ShiftImm ALU_SRL 25 7 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xca8 *)
Lemma RF_inflate_xca8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xca8)%Z)) : word) = Some 3310227. Proof. vm_refl. Qed.
Lemma RE_inflate_xca8 : is_ecall 3310227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xca8 : decode_any 3310227 = Some (OpImm ALU_ADD 5 5 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcac *)
Lemma RF_inflate_xcac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcac)%Z)) : word) = Some 4292446619. Proof. vm_refl. Qed.
Lemma RE_inflate_xcac : is_ecall 4292446619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcac : decode_any 4292446619 = Some (OpImm32 19 19 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcb0 *)
Lemma RF_inflate_xcb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcb0)%Z)) : word) = Some 159383663. Proof. vm_refl. Qed.
Lemma RE_inflate_xcb0 : is_ecall 159383663 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcb0 : decode_any 159383663 = Some (Jal 0 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcb4 *)
Lemma RF_inflate_xcb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcb4)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_xcb4 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcb4 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcb8 *)
Lemma RF_inflate_xcb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcb8)%Z)) : word) = Some 623251. Proof. vm_refl. Qed.
Lemma RE_inflate_xcb8 : is_ecall 623251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcb8 : decode_any 623251 = Some (OpImm ALU_ADD 5 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcbc *)
Lemma RF_inflate_xcbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcbc)%Z)) : word) = Some 66061075. Proof. vm_refl. Qed.
Lemma RE_inflate_xcbc : is_ecall 66061075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcbc : decode_any 66061075 = Some (OpImm ALU_ADD 6 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcc0 *)
Lemma RF_inflate_xcc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcc0)%Z)) : word) = Some 31683683. Proof. vm_refl. Qed.
Lemma RE_inflate_xcc0 : is_ecall 31683683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcc0 : decode_any 31683683 = Some (Branch BC_GEU 6 30 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcc4 *)
Lemma RF_inflate_xcc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcc4)%Z)) : word) = Some 936382575. Proof. vm_refl. Qed.
Lemma RE_inflate_xcc4 : is_ecall 936382575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcc4 : decode_any 936382575 = Some (Jal 0 7036, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcc8 *)
Lemma RF_inflate_xcc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcc8)%Z)) : word) = Some 31251635. Proof. vm_refl. Qed.
Lemma RE_inflate_xcc8 : is_ecall 31251635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcc8 : decode_any 31251635 = Some (Op ALU_SRL 25 25 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xccc *)
Lemma RF_inflate_xccc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xccc)%Z)) : word) = Some 1105365435. Proof. vm_refl. Qed.
Lemma RE_inflate_xccc : is_ecall 1105365435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xccc : decode_any 1105365435 = Some (Op32 ALU_SUB 19 5 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcd0 *)
Lemma RF_inflate_xcd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcd0)%Z)) : word) = Some 529507. Proof. vm_refl. Qed.
Lemma RE_inflate_xcd0 : is_ecall 529507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcd0 : decode_any 529507 = Some (Branch BC_NE 16 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcd4 *)
Lemma RF_inflate_xcd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcd4)%Z)) : word) = Some 1874858095. Proof. vm_refl. Qed.
Lemma RE_inflate_xcd4 : is_ecall 1874858095 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcd4 : decode_any 1874858095 = Some (Jal 0 5884, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcd8 *)
Lemma RF_inflate_xcd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcd8)%Z)) : word) = Some 335544979. Proof. vm_refl. Qed.
Lemma RE_inflate_xcd8 : is_ecall 335544979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcd8 : decode_any 335544979 = Some (OpImm ALU_ADD 5 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcdc *)
Lemma RF_inflate_xcdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcdc)%Z)) : word) = Some 16970851. Proof. vm_refl. Qed.
Lemma RE_inflate_xcdc : is_ecall 16970851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcdc : decode_any 16970851 = Some (Branch BC_GEU 5 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xce0 *)
Lemma RF_inflate_xce0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xce0)%Z)) : word) = Some 907022447. Proof. vm_refl. Qed.
Lemma RE_inflate_xce0 : is_ecall 907022447 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xce0 : decode_any 907022447 = Some (Jal 0 7008, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xce4 *)
Lemma RF_inflate_xce4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xce4)%Z)) : word) = Some 4294443675. Proof. vm_refl. Qed.
Lemma RE_inflate_xce4 : is_ecall 4294443675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xce4 : decode_any 4294443675 = Some (OpImm32 5 16 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xce8 *)
Lemma RF_inflate_xce8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xce8)%Z)) : word) = Some 1217171. Proof. vm_refl. Qed.
Lemma RE_inflate_xce8 : is_ecall 1217171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xce8 : decode_any 1217171 = Some (ShiftImm ALU_SLL 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcec *)
Lemma RF_inflate_xcec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcec)%Z)) : word) = Some 125907715. Proof. vm_refl. Qed.
Lemma RE_inflate_xcec : is_ecall 125907715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcec : decode_any 125907715 = Some (Load SZ8 true 6 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcf0 *)
Lemma RF_inflate_xcf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcf0)%Z)) : word) = Some 5469283. Proof. vm_refl. Qed.
Lemma RE_inflate_xcf0 : is_ecall 5469283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcf0 : decode_any 5469283 = Some (Branch BC_GEU 6 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcf4 *)
Lemma RF_inflate_xcf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcf4)%Z)) : word) = Some 886050927. Proof. vm_refl. Qed.
Lemma RE_inflate_xcf4 : is_ecall 886050927 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcf4 : decode_any 886050927 = Some (Jal 0 6988, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcf8 *)
Lemma RF_inflate_xcf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcf8)%Z)) : word) = Some 134296323. Proof. vm_refl. Qed.
Lemma RE_inflate_xcf8 : is_ecall 134296323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcf8 : decode_any 134296323 = Some (Load SZ8 true 6 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xcfc *)
Lemma RF_inflate_xcfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xcfc)%Z)) : word) = Some 5440179. Proof. vm_refl. Qed.
Lemma RE_inflate_xcfc : is_ecall 5440179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xcfc : decode_any 5440179 = Some (Op ALU_ADD 5 6 5, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd00 *)
Lemma RF_inflate_xd00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd00)%Z)) : word) = Some 185091. Proof. vm_refl. Qed.
Lemma RE_inflate_xd00 : is_ecall 185091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd00 : decode_any 185091 = Some (Load SZ2 false 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd04 *)
Lemma RF_inflate_xd04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd04)%Z)) : word) = Some 3994259. Proof. vm_refl. Qed.
Lemma RE_inflate_xd04 : is_ecall 3994259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd04 : decode_any 3994259 = Some (OpImm ALU_AND 5 25 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd08 *)
Lemma RF_inflate_xd08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd08)%Z)) : word) = Some 3310227. Proof. vm_refl. Qed.
Lemma RE_inflate_xd08 : is_ecall 3310227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd08 : decode_any 3310227 = Some (OpImm ALU_ADD 5 5 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd0c *)
Lemma RF_inflate_xd0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd0c)%Z)) : word) = Some 2940051. Proof. vm_refl. Qed.
Lemma RE_inflate_xd0c : is_ecall 2940051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd0c : decode_any 2940051 = Some (ShiftImm ALU_SRL 25 25 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd10 *)
Lemma RF_inflate_xd10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd10)%Z)) : word) = Some 4293495195. Proof. vm_refl. Qed.
Lemma RE_inflate_xd10 : is_ecall 4293495195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd10 : decode_any 4293495195 = Some (OpImm32 19 19 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd14 *)
Lemma RF_inflate_xd14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd14)%Z)) : word) = Some 54526063. Proof. vm_refl. Qed.
Lemma RE_inflate_xd14 : is_ecall 54526063 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd14 : decode_any 54526063 = Some (Jal 0 52, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd18 *)
Lemma RF_inflate_xd18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd18)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_xd18 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd18 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd1c *)
Lemma RF_inflate_xd1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd1c)%Z)) : word) = Some 623251. Proof. vm_refl. Qed.
Lemma RE_inflate_xd1c : is_ecall 623251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd1c : decode_any 623251 = Some (OpImm ALU_ADD 5 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd20 *)
Lemma RF_inflate_xd20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd20)%Z)) : word) = Some 66061075. Proof. vm_refl. Qed.
Lemma RE_inflate_xd20 : is_ecall 66061075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd20 : decode_any 66061075 = Some (OpImm ALU_ADD 6 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd24 *)
Lemma RF_inflate_xd24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd24)%Z)) : word) = Some 31683683. Proof. vm_refl. Qed.
Lemma RE_inflate_xd24 : is_ecall 31683683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd24 : decode_any 31683683 = Some (Branch BC_GEU 6 30 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd28 *)
Lemma RF_inflate_xd28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd28)%Z)) : word) = Some 831524975. Proof. vm_refl. Qed.
Lemma RE_inflate_xd28 : is_ecall 831524975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd28 : decode_any 831524975 = Some (Jal 0 6936, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd2c *)
Lemma RF_inflate_xd2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd2c)%Z)) : word) = Some 787. Proof. vm_refl. Qed.
Lemma RE_inflate_xd2c : is_ecall 787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd2c : decode_any 787 = Some (OpImm ALU_ADD 6 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd30 *)
Lemma RF_inflate_xd30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd30)%Z)) : word) = Some 31249331. Proof. vm_refl. Qed.
Lemma RE_inflate_xd30 : is_ecall 31249331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd30 : decode_any 31249331 = Some (Op ALU_SRL 7 25 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd34 *)
Lemma RF_inflate_xd34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd34)%Z)) : word) = Some 1105365435. Proof. vm_refl. Qed.
Lemma RE_inflate_xd34 : is_ecall 1105365435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd34 : decode_any 1105365435 = Some (Op32 ALU_SUB 19 5 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd38 *)
Lemma RF_inflate_xd38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd38)%Z)) : word) = Some 133427859. Proof. vm_refl. Qed.
Lemma RE_inflate_xd38 : is_ecall 133427859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd38 : decode_any 133427859 = Some (OpImm ALU_AND 5 7 127, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd3c *)
Lemma RF_inflate_xd3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd3c)%Z)) : word) = Some 7593107. Proof. vm_refl. Qed.
Lemma RE_inflate_xd3c : is_ecall 7593107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd3c : decode_any 7593107 = Some (ShiftImm ALU_SRL 25 7 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd40 *)
Lemma RF_inflate_xd40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd40)%Z)) : word) = Some 11698835. Proof. vm_refl. Qed.
Lemma RE_inflate_xd40 : is_ecall 11698835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd40 : decode_any 11698835 = Some (OpImm ALU_ADD 5 5 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd44 *)
Lemma RF_inflate_xd44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd44)%Z)) : word) = Some 4288252315. Proof. vm_refl. Qed.
Lemma RE_inflate_xd44 : is_ecall 4288252315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd44 : decode_any 4288252315 = Some (OpImm32 19 19 4089, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd48 *)
Lemma RF_inflate_xd48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd48)%Z)) : word) = Some 16942011. Proof. vm_refl. Qed.
Lemma RE_inflate_xd48 : is_ecall 16942011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd48 : decode_any 16942011 = Some (Op32 ALU_ADD 7 5 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd4c *)
Lemma RF_inflate_xd4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd4c)%Z)) : word) = Some 7730275. Proof. vm_refl. Qed.
Lemma RE_inflate_xd4c : is_ecall 7730275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd4c : decode_any 7730275 = Some (Branch BC_GEU 11 7 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd50 *)
Lemma RF_inflate_xd50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd50)%Z)) : word) = Some 1614811247. Proof. vm_refl. Qed.
Lemma RE_inflate_xd50 : is_ecall 1614811247 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd50 : decode_any 1614811247 = Some (Jal 0 5636, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd54 *)
Lemma RF_inflate_xd54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd54)%Z)) : word) = Some 335547923. Proof. vm_refl. Qed.
Lemma RE_inflate_xd54 : is_ecall 335547923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd54 : decode_any 335547923 = Some (OpImm ALU_ADD 28 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd58 *)
Lemma RF_inflate_xd58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd58)%Z)) : word) = Some 525203. Proof. vm_refl. Qed.
Lemma RE_inflate_xd58 : is_ecall 525203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd58 : decode_any 525203 = Some (OpImm ALU_ADD 7 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd5c *)
Lemma RF_inflate_xd5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd5c)%Z)) : word) = Some 17720419. Proof. vm_refl. Qed.
Lemma RE_inflate_xd5c : is_ecall 17720419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd5c : decode_any 17720419 = Some (Branch BC_LTU 28 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd60 *)
Lemma RF_inflate_xd60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd60)%Z)) : word) = Some 335545235. Proof. vm_refl. Qed.
Lemma RE_inflate_xd60 : is_ecall 335545235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd60 : decode_any 335545235 = Some (OpImm ALU_ADD 7 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd64 *)
Lemma RF_inflate_xd64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd64)%Z)) : word) = Some 17011811. Proof. vm_refl. Qed.
Lemma RE_inflate_xd64 : is_ecall 17011811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd64 : decode_any 17011811 = Some (Branch BC_NE 7 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd68 *)
Lemma RF_inflate_xd68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd68)%Z)) : word) = Some 756027503. Proof. vm_refl. Qed.
Lemma RE_inflate_xd68 : is_ecall 756027503 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd68 : decode_any 756027503 = Some (Jal 0 6864, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd6c *)
Lemma RF_inflate_xd6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd6c)%Z)) : word) = Some 1580563. Proof. vm_refl. Qed.
Lemma RE_inflate_xd6c : is_ecall 1580563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd6c : decode_any 1580563 = Some (ShiftImm ALU_SLL 28 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd70 *)
Lemma RF_inflate_xd70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd70)%Z)) : word) = Some 125910659. Proof. vm_refl. Qed.
Lemma RE_inflate_xd70 : is_ecall 125910659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd70 : decode_any 125910659 = Some (Load SZ8 true 29 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd74 *)
Lemma RF_inflate_xd74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd74)%Z)) : word) = Some 30340195. Proof. vm_refl. Qed.
Lemma RE_inflate_xd74 : is_ecall 30340195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd74 : decode_any 30340195 = Some (Branch BC_GEU 29 28 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd78 *)
Lemma RF_inflate_xd78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd78)%Z)) : word) = Some 739250287. Proof. vm_refl. Qed.
Lemma RE_inflate_xd78 : is_ecall 739250287 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd78 : decode_any 739250287 = Some (Jal 0 6848, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd7c *)
Lemma RF_inflate_xd7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd7c)%Z)) : word) = Some 4294083227. Proof. vm_refl. Qed.
Lemma RE_inflate_xd7c : is_ecall 4294083227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd7c : decode_any 4294083227 = Some (OpImm32 5 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd80 *)
Lemma RF_inflate_xd80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd80)%Z)) : word) = Some 134299267. Proof. vm_refl. Qed.
Lemma RE_inflate_xd80 : is_ecall 134299267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd80 : decode_any 134299267 = Some (Load SZ8 true 29 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd84 *)
Lemma RF_inflate_xd84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd84)%Z)) : word) = Some 30314035. Proof. vm_refl. Qed.
Lemma RE_inflate_xd84 : is_ecall 30314035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd84 : decode_any 30314035 = Some (Op ALU_ADD 28 29 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd88 *)
Lemma RF_inflate_xd88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd88)%Z)) : word) = Some 7213091. Proof. vm_refl. Qed.
Lemma RE_inflate_xd88 : is_ecall 7213091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd88 : decode_any 7213091 = Some (Store SZ2 28 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd8c *)
Lemma RF_inflate_xd8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd8c)%Z)) : word) = Some 1574939. Proof. vm_refl. Qed.
Lemma RE_inflate_xd8c : is_ecall 1574939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd8c : decode_any 1574939 = Some (OpImm32 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd90 *)
Lemma RF_inflate_xd90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd90)%Z)) : word) = Some 4228029155. Proof. vm_refl. Qed.
Lemma RE_inflate_xd90 : is_ecall 4228029155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd90 : decode_any 4228029155 = Some (Branch BC_NE 5 0 8148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd94 *)
Lemma RF_inflate_xd94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd94)%Z)) : word) = Some 151268899. Proof. vm_refl. Qed.
Lemma RE_inflate_xd94 : is_ecall 151268899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd94 : decode_any 151268899 = Some (Store SZ4 8 16 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd98 *)
Lemma RF_inflate_xd98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd98)%Z)) : word) = Some 757651. Proof. vm_refl. Qed.
Lemma RE_inflate_xd98 : is_ecall 757651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd98 : decode_any 757651 = Some (OpImm ALU_ADD 31 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xd9c *)
Lemma RF_inflate_xd9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xd9c)%Z)) : word) = Some 560403. Proof. vm_refl. Qed.
Lemma RE_inflate_xd9c : is_ecall 560403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xd9c : decode_any 560403 = Some (OpImm ALU_ADD 26 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xda0 *)
Lemma RF_inflate_xda0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xda0)%Z)) : word) = Some 3333973731. Proof. vm_refl. Qed.
Lemma RE_inflate_xda0 : is_ecall 3333973731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xda0 : decode_any 3333973731 = Some (Branch BC_LTU 16 11 7276, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xda4 *)
Lemma RF_inflate_xda4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xda4)%Z)) : word) = Some 3757049235. Proof. vm_refl. Qed.
Lemma RE_inflate_xda4 : is_ecall 3757049235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xda4 : decode_any 3757049235 = Some (OpImm ALU_ADD 11 0 3583, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xda8 *)
Lemma RF_inflate_xda8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xda8)%Z)) : word) = Some 134297219. Proof. vm_refl. Qed.
Lemma RE_inflate_xda8 : is_ecall 134297219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xda8 : decode_any 134297219 = Some (Load SZ8 true 13 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdac *)
Lemma RF_inflate_xdac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdac)%Z)) : word) = Some 14021731. Proof. vm_refl. Qed.
Lemma RE_inflate_xdac : is_ecall 14021731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdac : decode_any 14021731 = Some (Branch BC_GEU 11 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdb0 *)
Lemma RF_inflate_xdb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdb0)%Z)) : word) = Some 688918639. Proof. vm_refl. Qed.
Lemma RE_inflate_xdb0 : is_ecall 688918639 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdb0 : decode_any 688918639 = Some (Jal 0 6800, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdb4 *)
Lemma RF_inflate_xdb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdb4)%Z)) : word) = Some 713315715. Proof. vm_refl. Qed.
Lemma RE_inflate_xdb4 : is_ecall 713315715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdb4 : decode_any 713315715 = Some (Load SZ2 false 11 8 680, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdb8 *)
Lemma RF_inflate_xdb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdb8)%Z)) : word) = Some 637895267. Proof. vm_refl. Qed.
Lemma RE_inflate_xdb8 : is_ecall 637895267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdb8 : decode_any 637895267 = Some (Branch BC_EQ 11 0 612, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdbc *)
Lemma RF_inflate_xdbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdbc)%Z)) : word) = Some 9438483. Proof. vm_refl. Qed.
Lemma RE_inflate_xdbc : is_ecall 9438483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdbc : decode_any 9438483 = Some (OpImm ALU_ADD 10 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdc0 *)
Lemma RF_inflate_xdc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdc0)%Z)) : word) = Some 25245059. Proof. vm_refl. Qed.
Lemma RE_inflate_xdc0 : is_ecall 25245059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdc0 : decode_any 25245059 = Some (Load SZ8 true 11 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdc4 *)
Lemma RF_inflate_xdc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdc4)%Z)) : word) = Some 112475171. Proof. vm_refl. Qed.
Lemma RE_inflate_xdc4 : is_ecall 112475171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdc4 : decode_any 112475171 = Some (Store SZ8 8 11 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdc8 *)
Lemma RF_inflate_xdc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdc8)%Z)) : word) = Some 144974883. Proof. vm_refl. Qed.
Lemma RE_inflate_xdc8 : is_ecall 144974883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdc8 : decode_any 144974883 = Some (Store SZ4 8 10 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdcc *)
Lemma RF_inflate_xdcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdcc)%Z)) : word) = Some 179580963. Proof. vm_refl. Qed.
Lemma RE_inflate_xdcc : is_ecall 179580963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdcc : decode_any 179580963 = Some (Store SZ8 8 11 160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdd0 *)
Lemma RF_inflate_xdd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdd0)%Z)) : word) = Some 1049875. Proof. vm_refl. Qed.
Lemma RE_inflate_xdd0 : is_ecall 1049875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdd0 : decode_any 1049875 = Some (OpImm ALU_ADD 10 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdd4 *)
Lemma RF_inflate_xdd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdd4)%Z)) : word) = Some 134296963. Proof. vm_refl. Qed.
Lemma RE_inflate_xdd4 : is_ecall 134296963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdd4 : decode_any 134296963 = Some (Load SZ8 true 11 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdd8 *)
Lemma RF_inflate_xdd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdd8)%Z)) : word) = Some 42022531. Proof. vm_refl. Qed.
Lemma RE_inflate_xdd8 : is_ecall 42022531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdd8 : decode_any 42022531 = Some (Load SZ8 true 13 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xddc *)
Lemma RF_inflate_xddc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xddc)%Z)) : word) = Some 16856835. Proof. vm_refl. Qed.
Lemma RE_inflate_xddc : is_ecall 16856835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xddc : decode_any 16856835 = Some (Load SZ8 true 14 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xde0 *)
Lemma RF_inflate_xde0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xde0)%Z)) : word) = Some 33634179. Proof. vm_refl. Qed.
Lemma RE_inflate_xde0 : is_ecall 33634179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xde0 : decode_any 33634179 = Some (Load SZ8 true 15 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xde4 *)
Lemma RF_inflate_xde4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xde4)%Z)) : word) = Some 445657327. Proof. vm_refl. Qed.
Lemma RE_inflate_xde4 : is_ecall 445657327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xde4 : decode_any 445657327 = Some (Jal 1 14760, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xde8 *)
Lemma RF_inflate_xde8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xde8)%Z)) : word) = Some 738528867. Proof. vm_refl. Qed.
Lemma RE_inflate_xde8 : is_ecall 738528867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xde8 : decode_any 738528867 = Some (Branch BC_EQ 10 0 732, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdec *)
Lemma RF_inflate_xdec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdec)%Z)) : word) = Some 77672483. Proof. vm_refl. Qed.
Lemma RE_inflate_xdec : is_ecall 77672483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdec : decode_any 77672483 = Some (Store SZ8 2 10 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdf0 *)
Lemma RF_inflate_xdf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdf0)%Z)) : word) = Some 4294890775. Proof. vm_refl. Qed.
Lemma RE_inflate_xdf0 : is_ecall 4294890775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdf0 : decode_any 4294890775 = Some (Auipc 10 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdf4 *)
Lemma RF_inflate_xdf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdf4)%Z)) : word) = Some 661980435. Proof. vm_refl. Qed.
Lemma RE_inflate_xdf4 : is_ecall 661980435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdf4 : decode_any 661980435 = Some (OpImm ALU_ADD 10 10 631, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdf8 *)
Lemma RF_inflate_xdf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdf8)%Z)) : word) = Some 851443823. Proof. vm_refl. Qed.
Lemma RE_inflate_xdf8 : is_ecall 851443823 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdf8 : decode_any 851443823 = Some (Jal 0 812, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xdfc *)
Lemma RF_inflate_xdfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xdfc)%Z)) : word) = Some 4277175827. Proof. vm_refl. Qed.
Lemma RE_inflate_xdfc : is_ecall 4277175827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xdfc : decode_any 4277175827 = Some (OpImm ALU_ADD 12 1 4079, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe00 *)
Lemma RF_inflate_xe00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe00)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_xe00 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe00 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe04 *)
Lemma RF_inflate_xe04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe04)%Z)) : word) = Some 3067080815. Proof. vm_refl. Qed.
Lemma RE_inflate_xe04 : is_ecall 3067080815 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe04 : decode_any 3067080815 = Some (Jal 0 2093932, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe08 *)
Lemma RF_inflate_xe08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe08)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_xe08 : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe08 : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe0c *)
Lemma RF_inflate_xe0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe0c)%Z)) : word) = Some 757139. Proof. vm_refl. Qed.
Lemma RE_inflate_xe0c : is_ecall 757139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe0c : decode_any 757139 = Some (OpImm ALU_ADD 27 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe10 *)
Lemma RF_inflate_xe10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe10)%Z)) : word) = Some 2134900847. Proof. vm_refl. Qed.
Lemma RE_inflate_xe10 : is_ecall 2134900847 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe10 : decode_any 2134900847 = Some (Jal 0 2036, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe14 *)
Lemma RF_inflate_xe14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe14)%Z)) : word) = Some 4294891415. Proof. vm_refl. Qed.
Lemma RE_inflate_xe14 : is_ecall 4294891415 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe14 : decode_any 4294891415 = Some (Auipc 15 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe18 *)
Lemma RF_inflate_xe18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe18)%Z)) : word) = Some 336037779. Proof. vm_refl. Qed.
Lemma RE_inflate_xe18 : is_ecall 336037779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe18 : decode_any 336037779 = Some (OpImm ALU_ADD 15 15 320, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe1c *)
Lemma RF_inflate_xe1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe1c)%Z)) : word) = Some 46137455. Proof. vm_refl. Qed.
Lemma RE_inflate_xe1c : is_ecall 46137455 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe1c : decode_any 46137455 = Some (Jal 0 44, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe20 *)
Lemma RF_inflate_xe20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe20)%Z)) : word) = Some 4294895383. Proof. vm_refl. Qed.
Lemma RE_inflate_xe20 : is_ecall 4294895383 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe20 : decode_any 4294895383 = Some (Auipc 14 1048558, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe24 *)
Lemma RF_inflate_xe24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe24)%Z)) : word) = Some 2654406419. Proof. vm_refl. Qed.
Lemma RE_inflate_xe24 : is_ecall 2654406419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe24 : decode_any 2654406419 = Some (OpImm ALU_ADD 14 14 2531, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe28 *)
Lemma RF_inflate_xe28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe28)%Z)) : word) = Some 48674851. Proof. vm_refl. Qed.
Lemma RE_inflate_xe28 : is_ecall 48674851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe28 : decode_any 48674851 = Some (Store SZ8 13 14 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe2c *)
Lemma RF_inflate_xe2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe2c)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_xe2c : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe2c : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe30 *)
Lemma RF_inflate_xe30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe30)%Z)) : word) = Some 888083. Proof. vm_refl. Qed.
Lemma RE_inflate_xe30 : is_ecall 888083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe30 : decode_any 888083 = Some (OpImm ALU_ADD 26 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe34 *)
Lemma RF_inflate_xe34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe34)%Z)) : word) = Some 658323. Proof. vm_refl. Qed.
Lemma RE_inflate_xe34 : is_ecall 658323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe34 : decode_any 658323 = Some (OpImm ALU_ADD 23 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe38 *)
Lemma RF_inflate_xe38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe38)%Z)) : word) = Some 395667. Proof. vm_refl. Qed.
Lemma RE_inflate_xe38 : is_ecall 395667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe38 : decode_any 395667 = Some (OpImm ALU_ADD 19 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe3c *)
Lemma RF_inflate_xe3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe3c)%Z)) : word) = Some 3008360559. Proof. vm_refl. Qed.
Lemma RE_inflate_xe3c : is_ecall 3008360559 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe3c : decode_any 3008360559 = Some (Jal 0 2093876, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe40 *)
Lemma RF_inflate_xe40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe40)%Z)) : word) = Some 4294891415. Proof. vm_refl. Qed.
Lemma RE_inflate_xe40 : is_ecall 4294891415 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe40 : decode_any 4294891415 = Some (Auipc 15 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe44 *)
Lemma RF_inflate_xe44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe44)%Z)) : word) = Some 1295484819. Proof. vm_refl. Qed.
Lemma RE_inflate_xe44 : is_ecall 1295484819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe44 : decode_any 1295484819 = Some (OpImm ALU_ADD 15 15 1235, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe48 *)
Lemma RF_inflate_xe48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe48)%Z)) : word) = Some 49723427. Proof. vm_refl. Qed.
Lemma RE_inflate_xe48 : is_ecall 49723427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe48 : decode_any 49723427 = Some (Store SZ8 13 15 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe4c *)
Lemma RF_inflate_xe4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe4c)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_xe4c : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe4c : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe50 *)
Lemma RF_inflate_xe50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe50)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_xe50 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe50 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe54 *)
Lemma RF_inflate_xe54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe54)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_xe54 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe54 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe58 *)
Lemma RF_inflate_xe58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe58)%Z)) : word) = Some 2979000431. Proof. vm_refl. Qed.
Lemma RE_inflate_xe58 : is_ecall 2979000431 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe58 : decode_any 2979000431 = Some (Jal 0 2093848, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe5c *)
Lemma RF_inflate_xe5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe5c)%Z)) : word) = Some 263443. Proof. vm_refl. Qed.
Lemma RE_inflate_xe5c : is_ecall 263443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe5c : decode_any 263443 = Some (OpImm ALU_ADD 10 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe60 *)
Lemma RF_inflate_xe60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe60)%Z)) : word) = Some 578830575. Proof. vm_refl. Qed.
Lemma RE_inflate_xe60 : is_ecall 578830575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe60 : decode_any 578830575 = Some (Jal 1 16936, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe64 *)
Lemma RF_inflate_xe64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe64)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_xe64 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe64 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe68 *)
Lemma RF_inflate_xe68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe68)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_xe68 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe68 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe6c *)
Lemma RF_inflate_xe6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe6c)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_xe6c : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe6c : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe70 *)
Lemma RF_inflate_xe70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe70)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_xe70 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe70 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe74 *)
Lemma RF_inflate_xe74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe74)%Z)) : word) = Some 4284515859. Proof. vm_refl. Qed.
Lemma RE_inflate_xe74 : is_ecall 4284515859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe74 : decode_any 4284515859 = Some (OpImm ALU_ADD 12 1 4086, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe78 *)
Lemma RF_inflate_xe78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe78)%Z)) : word) = Some 6293267. Proof. vm_refl. Qed.
Lemma RE_inflate_xe78 : is_ecall 6293267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe78 : decode_any 6293267 = Some (OpImm ALU_ADD 14 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe7c *)
Lemma RF_inflate_xe7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe7c)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_xe7c : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe7c : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe80 *)
Lemma RF_inflate_xe80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe80)%Z)) : word) = Some 48599139. Proof. vm_refl. Qed.
Lemma RE_inflate_xe80 : is_ecall 48599139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe80 : decode_any 48599139 = Some (Branch BC_NE 11 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe84 *)
Lemma RF_inflate_xe84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe84)%Z)) : word) = Some 445649007. Proof. vm_refl. Qed.
Lemma RE_inflate_xe84 : is_ecall 445649007 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe84 : decode_any 445649007 = Some (Jal 0 6568, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe88 *)
Lemma RF_inflate_xe88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe88)%Z)) : word) = Some 4294891031. Proof. vm_refl. Qed.
Lemma RE_inflate_xe88 : is_ecall 4294891031 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe88 : decode_any 4294891031 = Some (Auipc 12 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe8c *)
Lemma RF_inflate_xe8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe8c)%Z)) : word) = Some 1794508307. Proof. vm_refl. Qed.
Lemma RE_inflate_xe8c : is_ecall 1794508307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe8c : decode_any 1794508307 = Some (OpImm ALU_ADD 12 12 1711, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe90 *)
Lemma RF_inflate_xe90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe90)%Z)) : word) = Some 46577699. Proof. vm_refl. Qed.
Lemma RE_inflate_xe90 : is_ecall 46577699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe90 : decode_any 46577699 = Some (Store SZ8 13 12 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe94 *)
Lemma RF_inflate_xe94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe94)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflate_xe94 : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe94 : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe98 *)
Lemma RF_inflate_xe98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe98)%Z)) : word) = Some 4111861267. Proof. vm_refl. Qed.
Lemma RE_inflate_xe98 : is_ecall 4111861267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe98 : decode_any 4111861267 = Some (OpImm ALU_ADD 12 12 3921, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xe9c *)
Lemma RF_inflate_xe9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xe9c)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_xe9c : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xe9c : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xea0 *)
Lemma RF_inflate_xea0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xea0)%Z)) : word) = Some 3988627. Proof. vm_refl. Qed.
Lemma RE_inflate_xea0 : is_ecall 3988627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xea0 : decode_any 3988627 = Some (ShiftImm ALU_SRL 25 25 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xea4 *)
Lemma RF_inflate_xea4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xea4)%Z)) : word) = Some 4292446619. Proof. vm_refl. Qed.
Lemma RE_inflate_xea4 : is_ecall 4292446619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xea4 : decode_any 4292446619 = Some (OpImm32 19 19 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xea8 *)
Lemma RF_inflate_xea8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xea8)%Z)) : word) = Some 2895114351. Proof. vm_refl. Qed.
Lemma RE_inflate_xea8 : is_ecall 2895114351 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xea8 : decode_any 2895114351 = Some (Jal 0 2093768, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xeac *)
Lemma RF_inflate_xeac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xeac)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_xeac : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xeac : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xeb0 *)
Lemma RF_inflate_xeb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xeb0)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_xeb0 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xeb0 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xeb4 *)
Lemma RF_inflate_xeb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xeb4)%Z)) : word) = Some 624275. Proof. vm_refl. Qed.
Lemma RE_inflate_xeb4 : is_ecall 624275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xeb4 : decode_any 624275 = Some (OpImm ALU_ADD 13 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xeb8 *)
Lemma RF_inflate_xeb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xeb8)%Z)) : word) = Some 32507411. Proof. vm_refl. Qed.
Lemma RE_inflate_xeb8 : is_ecall 32507411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xeb8 : decode_any 32507411 = Some (OpImm ALU_ADD 12 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xebc *)
Lemma RF_inflate_xebc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xebc)%Z)) : word) = Some 11957347. Proof. vm_refl. Qed.
Lemma RE_inflate_xebc : is_ecall 11957347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xebc : decode_any 11957347 = Some (Branch BC_GEU 12 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xec0 *)
Lemma RF_inflate_xec0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xec0)%Z)) : word) = Some 403705967. Proof. vm_refl. Qed.
Lemma RE_inflate_xec0 : is_ecall 403705967 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xec0 : decode_any 403705967 = Some (Jal 0 6528, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xec4 *)
Lemma RF_inflate_xec4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xec4)%Z)) : word) = Some 4293920275. Proof. vm_refl. Qed.
Lemma RE_inflate_xec4 : is_ecall 4293920275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xec4 : decode_any 4293920275 = Some (OpImm ALU_ADD 12 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xec8 *)
Lemma RF_inflate_xec8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xec8)%Z)) : word) = Some 113518339. Proof. vm_refl. Qed.
Lemma RE_inflate_xec8 : is_ecall 113518339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xec8 : decode_any 113518339 = Some (Load SZ4 true 14 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xecc *)
Lemma RF_inflate_xecc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xecc)%Z)) : word) = Some 58800131. Proof. vm_refl. Qed.
Lemma RE_inflate_xecc : is_ecall 58800131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xecc : decode_any 58800131 = Some (Load SZ8 true 16 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xed0 *)
Lemma RF_inflate_xed0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xed0)%Z)) : word) = Some 4728707. Proof. vm_refl. Qed.
Lemma RE_inflate_xed0 : is_ecall 4728707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xed0 : decode_any 4728707 = Some (Load SZ4 true 15 16 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xed4 *)
Lemma RF_inflate_xed4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xed4)%Z)) : word) = Some 11933243. Proof. vm_refl. Qed.
Lemma RE_inflate_xed4 : is_ecall 11933243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xed4 : decode_any 11933243 = Some (Op32 ALU_SLL 12 12 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xed8 *)
Lemma RF_inflate_xed8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xed8)%Z)) : word) = Some 4294329875. Proof. vm_refl. Qed.
Lemma RE_inflate_xed8 : is_ecall 4294329875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xed8 : decode_any 4294329875 = Some (OpImm ALU_XOR 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xedc *)
Lemma RF_inflate_xedc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xedc)%Z)) : word) = Some 13432371. Proof. vm_refl. Qed.
Lemma RE_inflate_xedc : is_ecall 13432371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xedc : decode_any 13432371 = Some (Op ALU_AND 12 25 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xee0 *)
Lemma RF_inflate_xee0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xee0)%Z)) : word) = Some 13043251. Proof. vm_refl. Qed.
Lemma RE_inflate_xee0 : is_ecall 13043251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xee0 : decode_any 13043251 = Some (Op ALU_ADD 12 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xee4 *)
Lemma RF_inflate_xee4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xee4)%Z)) : word) = Some 1085704635. Proof. vm_refl. Qed.
Lemma RE_inflate_xee4 : is_ecall 1085704635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xee4 : decode_any 1085704635 = Some (Op32 ALU_SUB 19 13 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xee8 *)
Lemma RF_inflate_xee8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xee8)%Z)) : word) = Some 525971. Proof. vm_refl. Qed.
Lemma RE_inflate_xee8 : is_ecall 525971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xee8 : decode_any 525971 = Some (OpImm ALU_ADD 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xeec *)
Lemma RF_inflate_xeec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xeec)%Z)) : word) = Some 12377267. Proof. vm_refl. Qed.
Lemma RE_inflate_xeec : is_ecall 12377267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xeec : decode_any 12377267 = Some (Op ALU_SRL 25 25 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xef0 *)
Lemma RF_inflate_xef0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xef0)%Z)) : word) = Some 12027315. Proof. vm_refl. Qed.
Lemma RE_inflate_xef0 : is_ecall 12027315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xef0 : decode_any 12027315 = Some (Op ALU_ADD 11 15 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xef4 *)
Lemma RF_inflate_xef4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xef4)%Z)) : word) = Some 113518115. Proof. vm_refl. Qed.
Lemma RE_inflate_xef4 : is_ecall 113518115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xef4 : decode_any 113518115 = Some (Store SZ4 8 12 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xef8 *)
Lemma RF_inflate_xef8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xef8)%Z)) : word) = Some 12067363. Proof. vm_refl. Qed.
Lemma RE_inflate_xef8 : is_ecall 12067363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xef8 : decode_any 12067363 = Some (Store SZ4 16 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xefc *)
Lemma RF_inflate_xefc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xefc)%Z)) : word) = Some 1880096879. Proof. vm_refl. Qed.
Lemma RE_inflate_xefc : is_ecall 1880096879 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xefc : decode_any 1880096879 = Some (Jal 0 3840, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf00 *)
Lemma RF_inflate_xf00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf00)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_xf00 : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf00 : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf04 *)
Lemma RF_inflate_xf04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf04)%Z)) : word) = Some 757139. Proof. vm_refl. Qed.
Lemma RE_inflate_xf04 : is_ecall 757139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf04 : decode_any 757139 = Some (OpImm ALU_ADD 27 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf08 *)
Lemma RF_inflate_xf08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf08)%Z)) : word) = Some 624147. Proof. vm_refl. Qed.
Lemma RE_inflate_xf08 : is_ecall 624147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf08 : decode_any 624147 = Some (OpImm ALU_ADD 12 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf0c *)
Lemma RF_inflate_xf0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf0c)%Z)) : word) = Some 2586003. Proof. vm_refl. Qed.
Lemma RE_inflate_xf0c : is_ecall 2586003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf0c : decode_any 2586003 = Some (OpImm ALU_AND 11 14 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf10 *)
Lemma RF_inflate_xf10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf10)%Z)) : word) = Some 302351459. Proof. vm_refl. Qed.
Lemma RE_inflate_xf10 : is_ecall 302351459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf10 : decode_any 302351459 = Some (Branch BC_EQ 11 0 296, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf14 *)
Lemma RF_inflate_xf14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf14)%Z)) : word) = Some 38327. Proof. vm_refl. Qed.
Lemma RE_inflate_xf14 : is_ecall 38327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf14 : decode_any 38327 = Some (Lui 11 9, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf18 *)
Lemma RF_inflate_xf18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf18)%Z)) : word) = Some 2985657755. Proof. vm_refl. Qed.
Lemma RE_inflate_xf18 : is_ecall 2985657755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf18 : decode_any 2985657755 = Some (OpImm32 11 11 2847, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf1c *)
Lemma RF_inflate_xf1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf1c)%Z)) : word) = Some 280796771. Proof. vm_refl. Qed.
Lemma RE_inflate_xf1c : is_ecall 280796771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf1c : decode_any 280796771 = Some (Branch BC_NE 25 11 284, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf20 *)
Lemma RF_inflate_xf20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf20)%Z)) : word) = Some 71574787. Proof. vm_refl. Qed.
Lemma RE_inflate_xf20 : is_ecall 71574787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf20 : decode_any 71574787 = Some (Load SZ4 true 10 8 68, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf24 *)
Lemma RF_inflate_xf24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf24)%Z)) : word) = Some 333411. Proof. vm_refl. Qed.
Lemma RE_inflate_xf24 : is_ecall 333411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf24 : decode_any 333411 = Some (Branch BC_NE 10 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf28 *)
Lemma RF_inflate_xf28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf28)%Z)) : word) = Some 15729939. Proof. vm_refl. Qed.
Lemma RE_inflate_xf28 : is_ecall 15729939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf28 : decode_any 15729939 = Some (OpImm ALU_ADD 10 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf2c *)
Lemma RF_inflate_xf2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf2c)%Z)) : word) = Some 77865507. Proof. vm_refl. Qed.
Lemma RE_inflate_xf2c : is_ecall 77865507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf2c : decode_any 77865507 = Some (Store SZ4 8 10 68, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf30 *)
Lemma RF_inflate_xf30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf30)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_xf30 : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf30 : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf34 *)
Lemma RF_inflate_xf34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf34)%Z)) : word) = Some 1427. Proof. vm_refl. Qed.
Lemma RE_inflate_xf34 : is_ecall 1427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf34 : decode_any 1427 = Some (OpImm ALU_ADD 11 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf38 *)
Lemma RF_inflate_xf38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf38)%Z)) : word) = Some 1555. Proof. vm_refl. Qed.
Lemma RE_inflate_xf38 : is_ecall 1555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf38 : decode_any 1555 = Some (OpImm ALU_ADD 12 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf3c *)
Lemma RF_inflate_xf3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf3c)%Z)) : word) = Some 2400162031. Proof. vm_refl. Qed.
Lemma RE_inflate_xf3c : is_ecall 2400162031 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf3c : decode_any 2400162031 = Some (Jal 1 2068720, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf40 *)
Lemma RF_inflate_xf40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf40)%Z)) : word) = Some 32507283. Proof. vm_refl. Qed.
Lemma RE_inflate_xf40 : is_ecall 32507283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf40 : decode_any 32507283 = Some (OpImm ALU_ADD 11 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf44 *)
Lemma RF_inflate_xf44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf44)%Z)) : word) = Some 4293920275. Proof. vm_refl. Qed.
Lemma RE_inflate_xf44 : is_ecall 4293920275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf44 : decode_any 4293920275 = Some (OpImm ALU_ADD 12 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf48 *)
Lemma RF_inflate_xf48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf48)%Z)) : word) = Some 145820195. Proof. vm_refl. Qed.
Lemma RE_inflate_xf48 : is_ecall 145820195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf48 : decode_any 145820195 = Some (Store SZ1 2 11 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf4c *)
Lemma RF_inflate_xf4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf4c)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_xf4c : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf4c : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf50 *)
Lemma RF_inflate_xf50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf50)%Z)) : word) = Some 44315683. Proof. vm_refl. Qed.
Lemma RE_inflate_xf50 : is_ecall 44315683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf50 : decode_any 44315683 = Some (Store SZ8 8 10 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf54 *)
Lemma RF_inflate_xf54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf54)%Z)) : word) = Some 12948579. Proof. vm_refl. Qed.
Lemma RE_inflate_xf54 : is_ecall 12948579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf54 : decode_any 12948579 = Some (Branch BC_NE 11 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf58 *)
Lemma RF_inflate_xf58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf58)%Z)) : word) = Some 244322415. Proof. vm_refl. Qed.
Lemma RE_inflate_xf58 : is_ecall 244322415 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf58 : decode_any 244322415 = Some (Jal 0 6376, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf5c *)
Lemma RF_inflate_xf5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf5c)%Z)) : word) = Some 145753491. Proof. vm_refl. Qed.
Lemma RE_inflate_xf5c : is_ecall 145753491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf5c : decode_any 145753491 = Some (OpImm ALU_ADD 11 0 139, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf60 *)
Lemma RF_inflate_xf60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf60)%Z)) : word) = Some 145820323. Proof. vm_refl. Qed.
Lemma RE_inflate_xf60 : is_ecall 145820323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf60 : decode_any 145820323 = Some (Store SZ1 2 11 149, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf64 *)
Lemma RF_inflate_xf64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf64)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_xf64 : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf64 : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf68 *)
Lemma RF_inflate_xf68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf68)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_xf68 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf68 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf6c *)
Lemma RF_inflate_xf6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf6c)%Z)) : word) = Some 2349830383. Proof. vm_refl. Qed.
Lemma RE_inflate_xf6c : is_ecall 2349830383 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf6c : decode_any 2349830383 = Some (Jal 1 2068672, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf70 *)
Lemma RF_inflate_xf70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf70)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_xf70 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf70 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf74 *)
Lemma RF_inflate_xf74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf74)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_xf74 : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf74 : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf78 *)
Lemma RF_inflate_xf78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf78)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_xf78 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf78 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf7c *)
Lemma RF_inflate_xf7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf7c)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_xf7c : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf7c : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf80 *)
Lemma RF_inflate_xf80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf80)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_xf80 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf80 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf84 *)
Lemma RF_inflate_xf84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf84)%Z)) : word) = Some 4265641491. Proof. vm_refl. Qed.
Lemma RE_inflate_xf84 : is_ecall 4265641491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf84 : decode_any 4265641491 = Some (OpImm ALU_ADD 12 1 4068, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf88 *)
Lemma RF_inflate_xf88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf88)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_xf88 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf88 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf8c *)
Lemma RF_inflate_xf8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf8c)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_xf8c : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf8c : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf90 *)
Lemma RF_inflate_xf90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf90)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_xf90 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf90 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf94 *)
Lemma RF_inflate_xf94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf94)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_xf94 : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf94 : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf98 *)
Lemma RF_inflate_xf98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf98)%Z)) : word) = Some 4287623279. Proof. vm_refl. Qed.
Lemma RE_inflate_xf98 : is_ecall 4287623279 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf98 : decode_any 4287623279 = Some (Jal 0 2095096, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xf9c *)
Lemma RF_inflate_xf9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xf9c)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_xf9c : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xf9c : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfa0 *)
Lemma RF_inflate_xfa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfa0)%Z)) : word) = Some 757139. Proof. vm_refl. Qed.
Lemma RE_inflate_xfa0 : is_ecall 757139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfa0 : decode_any 757139 = Some (OpImm ALU_ADD 27 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfa4 *)
Lemma RF_inflate_xfa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfa4)%Z)) : word) = Some 625299. Proof. vm_refl. Qed.
Lemma RE_inflate_xfa4 : is_ecall 625299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfa4 : decode_any 625299 = Some (OpImm ALU_ADD 21 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfa8 *)
Lemma RF_inflate_xfa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfa8)%Z)) : word) = Some 117520515. Proof. vm_refl. Qed.
Lemma RE_inflate_xfa8 : is_ecall 117520515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfa8 : decode_any 117520515 = Some (Load SZ8 true 17 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfac *)
Lemma RF_inflate_xfac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfac)%Z)) : word) = Some 92353155. Proof. vm_refl. Qed.
Lemma RE_inflate_xfac : is_ecall 92353155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfac : decode_any 92353155 = Some (Load SZ8 true 5 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfb0 *)
Lemma RF_inflate_xfb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfb0)%Z)) : word) = Some 1091733051. Proof. vm_refl. Qed.
Lemma RE_inflate_xfb0 : is_ecall 1091733051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfb0 : decode_any 1091733051 = Some (Op32 ALU_SUB 12 5 17, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfb4 *)
Lemma RF_inflate_xfb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfb4)%Z)) : word) = Some 42383235. Proof. vm_refl. Qed.
Lemma RE_inflate_xfb4 : is_ecall 42383235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfb4 : decode_any 42383235 = Some (Load SZ8 true 15 13 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfb8 *)
Lemma RF_inflate_xfb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfb8)%Z)) : word) = Some 50608131. Proof. vm_refl. Qed.
Lemma RE_inflate_xfb8 : is_ecall 50608131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfb8 : decode_any 50608131 = Some (Load SZ8 true 16 8 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfbc *)
Lemma RF_inflate_xfbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfbc)%Z)) : word) = Some 33953171. Proof. vm_refl. Qed.
Lemma RE_inflate_xfbc : is_ecall 33953171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfbc : decode_any 33953171 = Some (ShiftImm ALU_SLL 11 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfc0 *)
Lemma RF_inflate_xfc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfc0)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_xfc0 : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfc0 : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfc4 *)
Lemma RF_inflate_xfc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfc4)%Z)) : word) = Some 12027827. Proof. vm_refl. Qed.
Lemma RE_inflate_xfc4 : is_ecall 12027827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfc4 : decode_any 12027827 = Some (Op ALU_ADD 15 15 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfc8 *)
Lemma RF_inflate_xfc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfc8)%Z)) : word) = Some 49722403. Proof. vm_refl. Qed.
Lemma RE_inflate_xfc8 : is_ecall 49722403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfc8 : decode_any 49722403 = Some (Store SZ8 13 15 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfcc *)
Lemma RF_inflate_xfcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfcc)%Z)) : word) = Some 4683539. Proof. vm_refl. Qed.
Lemma RE_inflate_xfcc : is_ecall 4683539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfcc : decode_any 4683539 = Some (OpImm ALU_AND 14 14 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfd0 *)
Lemma RF_inflate_xfd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfd0)%Z)) : word) = Some 12060723. Proof. vm_refl. Qed.
Lemma RE_inflate_xfd0 : is_ecall 12060723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfd0 : decode_any 12060723 = Some (Op ALU_ADD 16 16 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfd4 *)
Lemma RF_inflate_xfd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfd4)%Z)) : word) = Some 50608163. Proof. vm_refl. Qed.
Lemma RE_inflate_xfd4 : is_ecall 50608163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfd4 : decode_any 50608163 = Some (Store SZ8 8 16 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfd8 *)
Lemma RF_inflate_xfd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfd8)%Z)) : word) = Some 235339875. Proof. vm_refl. Qed.
Lemma RE_inflate_xfd8 : is_ecall 235339875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfd8 : decode_any 235339875 = Some (Branch BC_EQ 14 0 224, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfdc *)
Lemma RF_inflate_xfdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfdc)%Z)) : word) = Some 219319907. Proof. vm_refl. Qed.
Lemma RE_inflate_xfdc : is_ecall 219319907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfdc : decode_any 219319907 = Some (Branch BC_EQ 5 17 220, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfe0 *)
Lemma RF_inflate_xfe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfe0)%Z)) : word) = Some 29632131. Proof. vm_refl. Qed.
Lemma RE_inflate_xfe0 : is_ecall 29632131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfe0 : decode_any 29632131 = Some (Load SZ4 true 13 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfe4 *)
Lemma RF_inflate_xfe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfe4)%Z)) : word) = Some 9450803. Proof. vm_refl. Qed.
Lemma RE_inflate_xfe4 : is_ecall 9450803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfe4 : decode_any 9450803 = Some (Op ALU_SLTU 10 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfe8 *)
Lemma RF_inflate_xfe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfe8)%Z)) : word) = Some 11847475. Proof. vm_refl. Qed.
Lemma RE_inflate_xfe8 : is_ecall 11847475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfe8 : decode_any 11847475 = Some (Op ALU_XOR 14 9 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xfec *)
Lemma RF_inflate_xfec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xfec)%Z)) : word) = Some 1521427. Proof. vm_refl. Qed.
Lemma RE_inflate_xfec : is_ecall 1521427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xfec : decode_any 1521427 = Some (OpImm ALU_SLTU 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xff0 *)
Lemma RF_inflate_xff0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xff0)%Z)) : word) = Some 15025459. Proof. vm_refl. Qed.
Lemma RE_inflate_xff0 : is_ecall 15025459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xff0 : decode_any 15025459 = Some (Op ALU_XOR 10 10 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xff4 *)
Lemma RF_inflate_xff4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xff4)%Z)) : word) = Some 11843379. Proof. vm_refl. Qed.
Lemma RE_inflate_xff4 : is_ecall 11843379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xff4 : decode_any 11843379 = Some (Op ALU_SLTU 14 9 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xff8 *)
Lemma RF_inflate_xff8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xff8)%Z)) : word) = Some 4294395667. Proof. vm_refl. Qed.
Lemma RE_inflate_xff8 : is_ecall 4294395667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xff8 : decode_any 4294395667 = Some (OpImm ALU_XOR 14 14 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0xffc *)
Lemma RF_inflate_xffc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0xffc)%Z)) : word) = Some 10974515. Proof. vm_refl. Qed.
Lemma RE_inflate_xffc : is_ecall 10974515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_xffc : decode_any 10974515 = Some (Op ALU_AND 10 14 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1000 *)
Lemma RF_inflate_x1000 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1000)%Z)) : word) = Some 1443269219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1000 : is_ecall 1443269219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1000 : decode_any 1443269219 = Some (Branch BC_EQ 13 0 1396, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1004 *)
Lemma RF_inflate_x1004 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1004)%Z)) : word) = Some 332899. Proof. vm_refl. Qed.
Lemma RE_inflate_x1004 : is_ecall 332899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1004 : decode_any 332899 = Some (Branch BC_NE 10 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1008 *)
Lemma RF_inflate_x1008 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1008)%Z)) : word) = Some 59773039. Proof. vm_refl. Qed.
Lemma RE_inflate_x1008 : is_ecall 59773039 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1008 : decode_any 59773039 = Some (Jal 0 6200, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x100c *)
Lemma RF_inflate_x100c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x100c)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x100c : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x100c : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1010 *)
Lemma RF_inflate_x1010 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1010)%Z)) : word) = Some 1085572531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1010 : is_ecall 1085572531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1010 : decode_any 1085572531 = Some (Op ALU_SUB 11 9 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1014 *)
Lemma RF_inflate_x1014 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1014)%Z)) : word) = Some 2173669615. Proof. vm_refl. Qed.
Lemma RE_inflate_x1014 : is_ecall 2173669615 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1014 : decode_any 2173669615 = Some (Jal 1 2068504, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1018 *)
Lemma RF_inflate_x1018 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1018)%Z)) : word) = Some 1459617903. Proof. vm_refl. Qed.
Lemma RE_inflate_x1018 : is_ecall 1459617903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1018 : decode_any 1459617903 = Some (Jal 0 1392, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x101c *)
Lemma RF_inflate_x101c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x101c)%Z)) : word) = Some 4294890903. Proof. vm_refl. Qed.
Lemma RE_inflate_x101c : is_ecall 4294890903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x101c : decode_any 4294890903 = Some (Auipc 11 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1020 *)
Lemma RF_inflate_x1020 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1020)%Z)) : word) = Some 1846904211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1020 : is_ecall 1846904211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1020 : decode_any 1846904211 = Some (OpImm ALU_ADD 11 11 1761, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1024 *)
Lemma RF_inflate_x1024 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1024)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1024 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1024 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1028 *)
Lemma RF_inflate_x1028 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1028)%Z)) : word) = Some 45692963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1028 : is_ecall 45692963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1028 : decode_any 45692963 = Some (Store SZ8 18 11 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x102c *)
Lemma RF_inflate_x102c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x102c)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x102c : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x102c : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1030 *)
Lemma RF_inflate_x1030 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1030)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1030 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1030 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1034 *)
Lemma RF_inflate_x1034 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1034)%Z)) : word) = Some 2479878255. Proof. vm_refl. Qed.
Lemma RE_inflate_x1034 : is_ecall 2479878255 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1034 : decode_any 2479878255 = Some (Jal 0 2093372, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1038 *)
Lemma RF_inflate_x1038 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1038)%Z)) : word) = Some 58996099. Proof. vm_refl. Qed.
Lemma RE_inflate_x1038 : is_ecall 58996099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1038 : decode_any 58996099 = Some (Load SZ8 true 11 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x103c *)
Lemma RF_inflate_x103c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x103c)%Z)) : word) = Some 363619. Proof. vm_refl. Qed.
Lemma RE_inflate_x103c : is_ecall 363619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x103c : decode_any 363619 = Some (Branch BC_EQ 11 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1040 *)
Lemma RF_inflate_x1040 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1040)%Z)) : word) = Some 7730835. Proof. vm_refl. Qed.
Lemma RE_inflate_x1040 : is_ecall 7730835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1040 : decode_any 7730835 = Some (OpImm ALU_AND 13 11 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1044 *)
Lemma RF_inflate_x1044 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1044)%Z)) : word) = Some 427107. Proof. vm_refl. Qed.
Lemma RE_inflate_x1044 : is_ecall 427107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1044 : decode_any 427107 = Some (Branch BC_EQ 13 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1048 *)
Lemma RF_inflate_x1048 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1048)%Z)) : word) = Some 2139099247. Proof. vm_refl. Qed.
Lemma RE_inflate_x1048 : is_ecall 2139099247 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1048 : decode_any 2139099247 = Some (Jal 0 6136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x104c *)
Lemma RF_inflate_x104c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x104c)%Z)) : word) = Some 4293920403. Proof. vm_refl. Qed.
Lemma RE_inflate_x104c : is_ecall 4293920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x104c : decode_any 4293920403 = Some (OpImm ALU_ADD 13 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1050 *)
Lemma RF_inflate_x1050 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1050)%Z)) : word) = Some 81110051. Proof. vm_refl. Qed.
Lemma RE_inflate_x1050 : is_ecall 81110051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1050 : decode_any 81110051 = Some (Store SZ4 11 13 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1054 *)
Lemma RF_inflate_x1054 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1054)%Z)) : word) = Some 1537811. Proof. vm_refl. Qed.
Lemma RE_inflate_x1054 : is_ecall 1537811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1054 : decode_any 1537811 = Some (OpImm ALU_AND 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1058 *)
Lemma RF_inflate_x1058 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1058)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1058 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1058 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x105c *)
Lemma RF_inflate_x105c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x105c)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x105c : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x105c : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1060 *)
Lemma RF_inflate_x1060 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1060)%Z)) : word) = Some 34016355. Proof. vm_refl. Qed.
Lemma RE_inflate_x1060 : is_ecall 34016355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1060 : decode_any 34016355 = Some (Branch BC_EQ 14 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1064 *)
Lemma RF_inflate_x1064 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1064)%Z)) : word) = Some 59545363. Proof. vm_refl. Qed.
Lemma RE_inflate_x1064 : is_ecall 59545363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1064 : decode_any 59545363 = Some (ShiftImm ALU_SLL 14 25 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1068 *)
Lemma RF_inflate_x1068 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1068)%Z)) : word) = Some 9230227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1068 : is_ecall 9230227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1068 : decode_any 9230227 = Some (ShiftImm ALU_SRL 15 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x106c *)
Lemma RF_inflate_x106c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x106c)%Z)) : word) = Some 3186591799. Proof. vm_refl. Qed.
Lemma RE_inflate_x106c : is_ecall 3186591799 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x106c : decode_any 3186591799 = Some (Lui 16 777976, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1070 *)
Lemma RF_inflate_x1070 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1070)%Z)) : word) = Some 4294895767. Proof. vm_refl. Qed.
Lemma RE_inflate_x1070 : is_ecall 4294895767 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1070 : decode_any 4294895767 = Some (Auipc 17 1048558, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1074 *)
Lemma RF_inflate_x1074 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1074)%Z)) : word) = Some 50812691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1074 : is_ecall 50812691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1074 : decode_any 50812691 = Some (ShiftImm ALU_SRL 14 14 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1078 *)
Lemma RF_inflate_x1078 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1078)%Z)) : word) = Some 3187148827. Proof. vm_refl. Qed.
Lemma RE_inflate_x1078 : is_ecall 3187148827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1078 : decode_any 3187148827 = Some (OpImm32 16 16 3039, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x107c *)
Lemma RF_inflate_x107c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x107c)%Z)) : word) = Some 2588457091. Proof. vm_refl. Qed.
Lemma RE_inflate_x107c : is_ecall 2588457091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x107c : decode_any 2588457091 = Some (Load SZ8 true 17 17 2468, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1080 *)
Lemma RF_inflate_x1080 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1080)%Z)) : word) = Some 16189235. Proof. vm_refl. Qed.
Lemma RE_inflate_x1080 : is_ecall 16189235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1080 : decode_any 16189235 = Some (Op ALU_ADD 14 14 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1084 *)
Lemma RF_inflate_x1084 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1084)%Z)) : word) = Some 37230483. Proof. vm_refl. Qed.
Lemma RE_inflate_x1084 : is_ecall 37230483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1084 : decode_any 37230483 = Some (ShiftImm ALU_SLL 15 16 35, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1088 *)
Lemma RF_inflate_x1088 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1088)%Z)) : word) = Some 16254899. Proof. vm_refl. Qed.
Lemma RE_inflate_x1088 : is_ecall 16254899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1088 : decode_any 16254899 = Some (Op ALU_ADD 15 16 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x108c *)
Lemma RF_inflate_x108c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x108c)%Z)) : word) = Some 49743667. Proof. vm_refl. Qed.
Lemma RE_inflate_x108c : is_ecall 49743667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x108c : decode_any 49743667 = Some (Mul M_MUL 14 14 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1090 *)
Lemma RF_inflate_x1090 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1090)%Z)) : word) = Some 18314339. Proof. vm_refl. Qed.
Lemma RE_inflate_x1090 : is_ecall 18314339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1090 : decode_any 18314339 = Some (Branch BC_GEU 14 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1094 *)
Lemma RF_inflate_x1094 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1094)%Z)) : word) = Some 603983983. Proof. vm_refl. Qed.
Lemma RE_inflate_x1094 : is_ecall 603983983 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1094 : decode_any 603983983 = Some (Jal 0 4672, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1098 *)
Lemma RF_inflate_x1098 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1098)%Z)) : word) = Some 4294891287. Proof. vm_refl. Qed.
Lemma RE_inflate_x1098 : is_ecall 4294891287 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1098 : decode_any 4294891287 = Some (Auipc 14 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x109c *)
Lemma RF_inflate_x109c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x109c)%Z)) : word) = Some 1692862227. Proof. vm_refl. Qed.
Lemma RE_inflate_x109c : is_ecall 1692862227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x109c : decode_any 1692862227 = Some (OpImm ALU_ADD 14 14 1614, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10a0 *)
Lemma RF_inflate_x10a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10a0)%Z)) : word) = Some 48674851. Proof. vm_refl. Qed.
Lemma RE_inflate_x10a0 : is_ecall 48674851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10a0 : decode_any 48674851 = Some (Store SZ8 13 14 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10a4 *)
Lemma RF_inflate_x10a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10a4)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x10a4 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10a4 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10a8 *)
Lemma RF_inflate_x10a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10a8)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x10a8 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10a8 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10ac *)
Lemma RF_inflate_x10ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10ac)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_x10ac : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10ac : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10b0 *)
Lemma RF_inflate_x10b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10b0)%Z)) : word) = Some 395667. Proof. vm_refl. Qed.
Lemma RE_inflate_x10b0 : is_ecall 395667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10b0 : decode_any 395667 = Some (OpImm ALU_ADD 19 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10b4 *)
Lemma RF_inflate_x10b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10b4)%Z)) : word) = Some 2345660527. Proof. vm_refl. Qed.
Lemma RE_inflate_x10b4 : is_ecall 2345660527 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10b4 : decode_any 2345660527 = Some (Jal 0 2093244, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10b8 *)
Lemma RF_inflate_x10b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10b8)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x10b8 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10b8 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10bc *)
Lemma RF_inflate_x10bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10bc)%Z)) : word) = Some 1309087843. Proof. vm_refl. Qed.
Lemma RE_inflate_x10bc : is_ecall 1309087843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10bc : decode_any 1309087843 = Some (Branch BC_NE 14 0 1264, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10c0 *)
Lemma RF_inflate_x10c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10c0)%Z)) : word) = Some 1396703343. Proof. vm_refl. Qed.
Lemma RE_inflate_x10c0 : is_ecall 1396703343 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10c0 : decode_any 1396703343 = Some (Jal 0 1332, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10c4 *)
Lemma RF_inflate_x10c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10c4)%Z)) : word) = Some 168048003. Proof. vm_refl. Qed.
Lemma RE_inflate_x10c4 : is_ecall 168048003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10c4 : decode_any 168048003 = Some (Load SZ8 true 11 8 160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10c8 *)
Lemma RF_inflate_x10c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10c8)%Z)) : word) = Some 155460867. Proof. vm_refl. Qed.
Lemma RE_inflate_x10c8 : is_ecall 155460867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10c8 : decode_any 155460867 = Some (Load SZ4 true 10 8 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10cc *)
Lemma RF_inflate_x10cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10cc)%Z)) : word) = Some 6293011. Proof. vm_refl. Qed.
Lemma RE_inflate_x10cc : is_ecall 6293011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10cc : decode_any 6293011 = Some (OpImm ALU_ADD 12 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10d0 *)
Lemma RF_inflate_x10d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10d0)%Z)) : word) = Some 335546003. Proof. vm_refl. Qed.
Lemma RE_inflate_x10d0 : is_ecall 335546003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10d0 : decode_any 335546003 = Some (OpImm ALU_ADD 13 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10d4 *)
Lemma RF_inflate_x10d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10d4)%Z)) : word) = Some 146026531. Proof. vm_refl. Qed.
Lemma RE_inflate_x10d4 : is_ecall 146026531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10d4 : decode_any 146026531 = Some (Store SZ8 8 11 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10d8 *)
Lemma RF_inflate_x10d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10d8)%Z)) : word) = Some 147072547. Proof. vm_refl. Qed.
Lemma RE_inflate_x10d8 : is_ecall 147072547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10d8 : decode_any 147072547 = Some (Store SZ4 8 12 140, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10dc *)
Lemma RF_inflate_x10dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10dc)%Z)) : word) = Some 10941539. Proof. vm_refl. Qed.
Lemma RE_inflate_x10dc : is_ecall 10941539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10dc : decode_any 10941539 = Some (Branch BC_GEU 13 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10e0 *)
Lemma RF_inflate_x10e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10e0)%Z)) : word) = Some 1979715695. Proof. vm_refl. Qed.
Lemma RE_inflate_x10e0 : is_ecall 1979715695 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10e0 : decode_any 1979715695 = Some (Jal 0 5984, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10e4 *)
Lemma RF_inflate_x10e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10e4)%Z)) : word) = Some 1381651. Proof. vm_refl. Qed.
Lemma RE_inflate_x10e4 : is_ecall 1381651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10e4 : decode_any 1381651 = Some (ShiftImm ALU_SLL 10 10 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10e8 *)
Lemma RF_inflate_x10e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10e8)%Z)) : word) = Some 125908355. Proof. vm_refl. Qed.
Lemma RE_inflate_x10e8 : is_ecall 125908355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10e8 : decode_any 125908355 = Some (Load SZ8 true 11 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10ec *)
Lemma RF_inflate_x10ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10ec)%Z)) : word) = Some 10876003. Proof. vm_refl. Qed.
Lemma RE_inflate_x10ec : is_ecall 10876003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10ec : decode_any 10876003 = Some (Branch BC_GEU 11 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10f0 *)
Lemma RF_inflate_x10f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10f0)%Z)) : word) = Some 1962938479. Proof. vm_refl. Qed.
Lemma RE_inflate_x10f0 : is_ecall 1962938479 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10f0 : decode_any 1962938479 = Some (Jal 0 5968, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10f4 *)
Lemma RF_inflate_x10f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10f4)%Z)) : word) = Some 159655427. Proof. vm_refl. Qed.
Lemma RE_inflate_x10f4 : is_ecall 159655427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10f4 : decode_any 159655427 = Some (Load SZ4 true 12 8 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10f8 *)
Lemma RF_inflate_x10f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10f8)%Z)) : word) = Some 134296963. Proof. vm_refl. Qed.
Lemma RE_inflate_x10f8 : is_ecall 134296963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10f8 : decode_any 134296963 = Some (Load SZ8 true 11 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x10fc *)
Lemma RF_inflate_x10fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x10fc)%Z)) : word) = Some 10847667. Proof. vm_refl. Qed.
Lemma RE_inflate_x10fc : is_ecall 10847667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x10fc : decode_any 10847667 = Some (Op ALU_ADD 11 11 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1100 *)
Lemma RF_inflate_x1100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1100)%Z)) : word) = Some 2098451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1100 : is_ecall 2098451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1100 : decode_any 2098451 = Some (OpImm ALU_ADD 10 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1104 *)
Lemma RF_inflate_x1104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1104)%Z)) : word) = Some 42022531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1104 : is_ecall 42022531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1104 : decode_any 42022531 = Some (Load SZ8 true 13 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1108 *)
Lemma RF_inflate_x1108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1108)%Z)) : word) = Some 8468227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1108 : is_ecall 8468227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1108 : decode_any 8468227 = Some (Load SZ8 true 14 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x110c *)
Lemma RF_inflate_x110c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x110c)%Z)) : word) = Some 33634179. Proof. vm_refl. Qed.
Lemma RE_inflate_x110c : is_ecall 33634179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x110c : decode_any 33634179 = Some (Load SZ8 true 15 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1110 *)
Lemma RF_inflate_x1110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1110)%Z)) : word) = Some 1740648687. Proof. vm_refl. Qed.
Lemma RE_inflate_x1110 : is_ecall 1740648687 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1110 : decode_any 1740648687 = Some (Jal 1 13948, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1114 *)
Lemma RF_inflate_x1114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1114)%Z)) : word) = Some 77672483. Proof. vm_refl. Qed.
Lemma RE_inflate_x1114 : is_ecall 77672483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1114 : decode_any 77672483 = Some (Store SZ8 2 10 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1118 *)
Lemma RF_inflate_x1118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1118)%Z)) : word) = Some 436537059. Proof. vm_refl. Qed.
Lemma RE_inflate_x1118 : is_ecall 436537059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1118 : decode_any 436537059 = Some (Branch BC_EQ 10 0 2476, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x111c *)
Lemma RF_inflate_x111c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x111c)%Z)) : word) = Some 4294890775. Proof. vm_refl. Qed.
Lemma RE_inflate_x111c : is_ecall 4294890775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x111c : decode_any 4294890775 = Some (Auipc 10 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1120 *)
Lemma RF_inflate_x1120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1120)%Z)) : word) = Some 1732576531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1120 : is_ecall 1732576531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1120 : decode_any 1732576531 = Some (OpImm ALU_ADD 10 10 1652, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1124 *)
Lemma RF_inflate_x1124 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1124)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1124 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1124 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1128 *)
Lemma RF_inflate_x1128 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1128)%Z)) : word) = Some 44644387. Proof. vm_refl. Qed.
Lemma RE_inflate_x1128 : is_ecall 44644387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1128 : decode_any 44644387 = Some (Store SZ8 18 10 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x112c *)
Lemma RF_inflate_x112c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x112c)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x112c : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x112c : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1130 *)
Lemma RF_inflate_x1130 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1130)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1130 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1130 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1134 *)
Lemma RF_inflate_x1134 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1134)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1134 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1134 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1138 *)
Lemma RF_inflate_x1138 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1138)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1138 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1138 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x113c *)
Lemma RF_inflate_x113c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x113c)%Z)) : word) = Some 2203054191. Proof. vm_refl. Qed.
Lemma RE_inflate_x113c : is_ecall 2203054191 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x113c : decode_any 2203054191 = Some (Jal 0 2093108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1140 *)
Lemma RF_inflate_x1140 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1140)%Z)) : word) = Some 58996227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1140 : is_ecall 58996227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1140 : decode_any 58996227 = Some (Load SZ8 true 12 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1144 *)
Lemma RF_inflate_x1144 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1144)%Z)) : word) = Some 33948259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1144 : is_ecall 33948259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1144 : decode_any 33948259 = Some (Branch BC_EQ 12 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1148 *)
Lemma RF_inflate_x1148 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1148)%Z)) : word) = Some 7763347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1148 : is_ecall 7763347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1148 : decode_any 7763347 = Some (OpImm ALU_AND 11 12 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x114c *)
Lemma RF_inflate_x114c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x114c)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x114c : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x114c : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1150 *)
Lemma RF_inflate_x1150 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1150)%Z)) : word) = Some 1862275183. Proof. vm_refl. Qed.
Lemma RE_inflate_x1150 : is_ecall 1862275183 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1150 : decode_any 1862275183 = Some (Jal 0 5872, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1154 *)
Lemma RF_inflate_x1154 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1154)%Z)) : word) = Some 58496403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1154 : is_ecall 58496403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1154 : decode_any 58496403 = Some (ShiftImm ALU_SLL 11 25 55, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1158 *)
Lemma RF_inflate_x1158 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1158)%Z)) : word) = Some 66442643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1158 : is_ecall 66442643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1158 : decode_any 66442643 = Some (ShiftImm ALU_SRL 11 11 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x115c *)
Lemma RF_inflate_x115c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x115c)%Z)) : word) = Some 11935779. Proof. vm_refl. Qed.
Lemma RE_inflate_x115c : is_ecall 11935779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x115c : decode_any 11935779 = Some (Store SZ4 12 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1160 *)
Lemma RF_inflate_x1160 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1160)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1160 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1160 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1164 *)
Lemma RF_inflate_x1164 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1164)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1164 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1164 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1168 *)
Lemma RF_inflate_x1168 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1168)%Z)) : word) = Some 537720339. Proof. vm_refl. Qed.
Lemma RE_inflate_x1168 : is_ecall 537720339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1168 : decode_any 537720339 = Some (OpImm ALU_AND 12 25 512, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x116c *)
Lemma RF_inflate_x116c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x116c)%Z)) : word) = Some 67504739. Proof. vm_refl. Qed.
Lemma RE_inflate_x116c : is_ecall 67504739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x116c : decode_any 67504739 = Some (Branch BC_EQ 12 0 84, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1170 *)
Lemma RF_inflate_x1170 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1170)%Z)) : word) = Some 17057283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1170 : is_ecall 17057283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1170 : decode_any 17057283 = Some (Load SZ1 false 12 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1174 *)
Lemma RF_inflate_x1174 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1174)%Z)) : word) = Some 4617747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1174 : is_ecall 4617747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1174 : decode_any 4617747 = Some (OpImm ALU_AND 12 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1178 *)
Lemma RF_inflate_x1178 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1178)%Z)) : word) = Some 67503203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1178 : is_ecall 67503203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1178 : decode_any 67503203 = Some (Branch BC_EQ 12 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x117c *)
Lemma RF_inflate_x117c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x117c)%Z)) : word) = Some 4293920019. Proof. vm_refl. Qed.
Lemma RE_inflate_x117c : is_ecall 4293920019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x117c : decode_any 4293920019 = Some (OpImm ALU_ADD 10 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1180 *)
Lemma RF_inflate_x1180 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1180)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1180 : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1180 : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1184 *)
Lemma RF_inflate_x1184 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1184)%Z)) : word) = Some 160500259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1184 : is_ecall 160500259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1184 : decode_any 160500259 = Some (Store SZ1 2 25 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1188 *)
Lemma RF_inflate_x1188 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1188)%Z)) : word) = Some 10851427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1188 : is_ecall 10851427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1188 : decode_any 10851427 = Some (Branch BC_NE 11 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x118c *)
Lemma RF_inflate_x118c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x118c)%Z)) : word) = Some 1799360623. Proof. vm_refl. Qed.
Lemma RE_inflate_x118c : is_ecall 1799360623 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x118c : decode_any 1799360623 = Some (Jal 0 5812, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1190 *)
Lemma RF_inflate_x1190 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1190)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1190 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1190 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1194 *)
Lemma RF_inflate_x1194 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1194)%Z)) : word) = Some 9229715. Proof. vm_refl. Qed.
Lemma RE_inflate_x1194 : is_ecall 9229715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1194 : decode_any 9229715 = Some (ShiftImm ALU_SRL 11 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1198 *)
Lemma RF_inflate_x1198 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1198)%Z)) : word) = Some 145820323. Proof. vm_refl. Qed.
Lemma RE_inflate_x1198 : is_ecall 145820323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1198 : decode_any 145820323 = Some (Store SZ1 2 11 149, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x119c *)
Lemma RF_inflate_x119c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x119c)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x119c : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x119c : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11a0 *)
Lemma RF_inflate_x11a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11a0)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x11a0 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11a0 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11a4 *)
Lemma RF_inflate_x11a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11a4)%Z)) : word) = Some 3902767343. Proof. vm_refl. Qed.
Lemma RE_inflate_x11a4 : is_ecall 3902767343 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11a4 : decode_any 3902767343 = Some (Jal 1 2068104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11a8 *)
Lemma RF_inflate_x11a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11a8)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x11a8 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11a8 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11ac *)
Lemma RF_inflate_x11ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11ac)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x11ac : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11ac : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11b0 *)
Lemma RF_inflate_x11b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11b0)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x11b0 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11b0 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11b4 *)
Lemma RF_inflate_x11b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11b4)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x11b4 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11b4 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11b8 *)
Lemma RF_inflate_x11b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11b8)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x11b8 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11b8 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11bc *)
Lemma RF_inflate_x11bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11bc)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x11bc : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11bc : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11c0 *)
Lemma RF_inflate_x11c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11c0)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x11c0 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11c0 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11c4 *)
Lemma RF_inflate_x11c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11c4)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x11c4 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11c4 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11c8 *)
Lemma RF_inflate_x11c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11c8)%Z)) : word) = Some 4266690067. Proof. vm_refl. Qed.
Lemma RE_inflate_x11c8 : is_ecall 4266690067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11c8 : decode_any 4266690067 = Some (OpImm ALU_ADD 12 1 4069, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11cc *)
Lemma RF_inflate_x11cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11cc)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x11cc : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11cc : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11d0 *)
Lemma RF_inflate_x11d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11d0)%Z)) : word) = Some 658323. Proof. vm_refl. Qed.
Lemma RE_inflate_x11d0 : is_ecall 658323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11d0 : decode_any 658323 = Some (OpImm ALU_ADD 23 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11d4 *)
Lemma RF_inflate_x11d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11d4)%Z)) : word) = Some 886291. Proof. vm_refl. Qed.
Lemma RE_inflate_x11d4 : is_ecall 886291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11d4 : decode_any 886291 = Some (OpImm ALU_ADD 12 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11d8 *)
Lemma RF_inflate_x11d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11d8)%Z)) : word) = Some 624659. Proof. vm_refl. Qed.
Lemma RE_inflate_x11d8 : is_ecall 624659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11d8 : decode_any 624659 = Some (OpImm ALU_ADD 16 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11dc *)
Lemma RF_inflate_x11dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11dc)%Z)) : word) = Some 886675. Proof. vm_refl. Qed.
Lemma RE_inflate_x11dc : is_ecall 886675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11dc : decode_any 886675 = Some (OpImm ALU_ADD 15 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11e0 *)
Lemma RF_inflate_x11e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11e0)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_x11e0 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11e0 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11e4 *)
Lemma RF_inflate_x11e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11e4)%Z)) : word) = Some 708841583. Proof. vm_refl. Qed.
Lemma RE_inflate_x11e4 : is_ecall 708841583 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11e4 : decode_any 708841583 = Some (Jal 0 4772, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11e8 *)
Lemma RF_inflate_x11e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11e8)%Z)) : word) = Some 1443347. Proof. vm_refl. Qed.
Lemma RE_inflate_x11e8 : is_ecall 1443347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11e8 : decode_any 1443347 = Some (OpImm ALU_ADD 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11ec *)
Lemma RF_inflate_x11ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11ec)%Z)) : word) = Some 2098579. Proof. vm_refl. Qed.
Lemma RE_inflate_x11ec : is_ecall 2098579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11ec : decode_any 2098579 = Some (OpImm ALU_ADD 11 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11f0 *)
Lemma RF_inflate_x11f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11f0)%Z)) : word) = Some 11957347. Proof. vm_refl. Qed.
Lemma RE_inflate_x11f0 : is_ecall 11957347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11f0 : decode_any 11957347 = Some (Branch BC_GEU 12 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11f4 *)
Lemma RF_inflate_x11f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11f4)%Z)) : word) = Some 1690308719. Proof. vm_refl. Qed.
Lemma RE_inflate_x11f4 : is_ecall 1690308719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11f4 : decode_any 1690308719 = Some (Jal 0 5708, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11f8 *)
Lemma RF_inflate_x11f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11f8)%Z)) : word) = Some 526099. Proof. vm_refl. Qed.
Lemma RE_inflate_x11f8 : is_ecall 526099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11f8 : decode_any 526099 = Some (OpImm ALU_ADD 14 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x11fc *)
Lemma RF_inflate_x11fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x11fc)%Z)) : word) = Some 509315. Proof. vm_refl. Qed.
Lemma RE_inflate_x11fc : is_ecall 509315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x11fc : decode_any 509315 = Some (Load SZ1 false 11 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1200 *)
Lemma RF_inflate_x1200 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1200)%Z)) : word) = Some 1543443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1200 : is_ecall 1543443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1200 : decode_any 1543443 = Some (OpImm ALU_ADD 26 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1204 *)
Lemma RF_inflate_x1204 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1204)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_x1204 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1204 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1208 *)
Lemma RF_inflate_x1208 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1208)%Z)) : word) = Some 25168019. Proof. vm_refl. Qed.
Lemma RE_inflate_x1208 : is_ecall 25168019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1208 : decode_any 25168019 = Some (OpImm ALU_ADD 17 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x120c *)
Lemma RF_inflate_x120c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x120c)%Z)) : word) = Some 17143219. Proof. vm_refl. Qed.
Lemma RE_inflate_x120c : is_ecall 17143219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x120c : decode_any 17143219 = Some (Op ALU_SLL 11 11 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1210 *)
Lemma RF_inflate_x1210 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1210)%Z)) : word) = Some 26578099. Proof. vm_refl. Qed.
Lemma RE_inflate_x1210 : is_ecall 26578099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1210 : decode_any 26578099 = Some (Op ALU_ADD 25 11 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1214 *)
Lemma RF_inflate_x1214 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1214)%Z)) : word) = Some 8914963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1214 : is_ecall 8914963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1214 : decode_any 8914963 = Some (OpImm ALU_ADD 16 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1218 *)
Lemma RF_inflate_x1218 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1218)%Z)) : word) = Some 853907. Proof. vm_refl. Qed.
Lemma RE_inflate_x1218 : is_ecall 853907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1218 : decode_any 853907 = Some (OpImm ALU_ADD 15 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x121c *)
Lemma RF_inflate_x121c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x121c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x121c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x121c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1220 *)
Lemma RF_inflate_x1220 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1220)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1220 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1220 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1224 *)
Lemma RF_inflate_x1224 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1224)%Z)) : word) = Some 4212616931. Proof. vm_refl. Qed.
Lemma RE_inflate_x1224 : is_ecall 4212616931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1224 : decode_any 4212616931 = Some (Branch BC_LTU 14 17 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1228 *)
Lemma RF_inflate_x1228 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1228)%Z)) : word) = Some 58996227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1228 : is_ecall 58996227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1228 : decode_any 58996227 = Some (Load SZ8 true 12 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x122c *)
Lemma RF_inflate_x122c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x122c)%Z)) : word) = Some 396899. Proof. vm_refl. Qed.
Lemma RE_inflate_x122c : is_ecall 396899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x122c : decode_any 396899 = Some (Branch BC_EQ 12 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1230 *)
Lemma RF_inflate_x1230 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1230)%Z)) : word) = Some 7763347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1230 : is_ecall 7763347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1230 : decode_any 7763347 = Some (OpImm ALU_AND 11 12 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1234 *)
Lemma RF_inflate_x1234 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1234)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1234 : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1234 : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1238 *)
Lemma RF_inflate_x1238 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1238)%Z)) : word) = Some 1619005551. Proof. vm_refl. Qed.
Lemma RE_inflate_x1238 : is_ecall 1619005551 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1238 : decode_any 1619005551 = Some (Jal 0 5640, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x123c *)
Lemma RF_inflate_x123c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x123c)%Z)) : word) = Some 26620963. Proof. vm_refl. Qed.
Lemma RE_inflate_x123c : is_ecall 26620963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x123c : decode_any 26620963 = Some (Store SZ8 12 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1240 *)
Lemma RF_inflate_x1240 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1240)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1240 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1240 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1244 *)
Lemma RF_inflate_x1244 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1244)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1244 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1244 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1248 *)
Lemma RF_inflate_x1248 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1248)%Z)) : word) = Some 30688771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1248 : is_ecall 30688771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1248 : decode_any 30688771 = Some (Load SZ1 false 12 8 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x124c *)
Lemma RF_inflate_x124c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x124c)%Z)) : word) = Some 2520595. Proof. vm_refl. Qed.
Lemma RE_inflate_x124c : is_ecall 2520595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x124c : decode_any 2520595 = Some (OpImm ALU_AND 12 12 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1250 *)
Lemma RF_inflate_x1250 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1250)%Z)) : word) = Some 134611043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1250 : is_ecall 134611043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1250 : decode_any 134611043 = Some (Branch BC_EQ 12 0 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1254 *)
Lemma RF_inflate_x1254 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1254)%Z)) : word) = Some 17057283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1254 : is_ecall 17057283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1254 : decode_any 17057283 = Some (Load SZ1 false 12 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1258 *)
Lemma RF_inflate_x1258 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1258)%Z)) : word) = Some 4617747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1258 : is_ecall 4617747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1258 : decode_any 4617747 = Some (OpImm ALU_AND 12 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x125c *)
Lemma RF_inflate_x125c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x125c)%Z)) : word) = Some 101059171. Proof. vm_refl. Qed.
Lemma RE_inflate_x125c : is_ecall 101059171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x125c : decode_any 101059171 = Some (Branch BC_EQ 12 0 116, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1260 *)
Lemma RF_inflate_x1260 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1260)%Z)) : word) = Some 4293920147. Proof. vm_refl. Qed.
Lemma RE_inflate_x1260 : is_ecall 4293920147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1260 : decode_any 4293920147 = Some (OpImm ALU_ADD 11 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1264 *)
Lemma RF_inflate_x1264 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1264)%Z)) : word) = Some 155256083. Proof. vm_refl. Qed.
Lemma RE_inflate_x1264 : is_ecall 155256083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1264 : decode_any 155256083 = Some (OpImm ALU_ADD 10 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1268 *)
Lemma RF_inflate_x1268 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1268)%Z)) : word) = Some 160500259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1268 : is_ecall 160500259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1268 : decode_any 160500259 = Some (Store SZ1 2 25 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x126c *)
Lemma RF_inflate_x126c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x126c)%Z)) : word) = Some 11867235. Proof. vm_refl. Qed.
Lemma RE_inflate_x126c : is_ecall 11867235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x126c : decode_any 11867235 = Some (Branch BC_NE 10 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1270 *)
Lemma RF_inflate_x1270 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1270)%Z)) : word) = Some 1560285295. Proof. vm_refl. Qed.
Lemma RE_inflate_x1270 : is_ecall 1560285295 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1270 : decode_any 1560285295 = Some (Jal 0 5584, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1274 *)
Lemma RF_inflate_x1274 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1274)%Z)) : word) = Some 9229715. Proof. vm_refl. Qed.
Lemma RE_inflate_x1274 : is_ecall 9229715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1274 : decode_any 9229715 = Some (ShiftImm ALU_SRL 11 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1278 *)
Lemma RF_inflate_x1278 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1278)%Z)) : word) = Some 4291823123. Proof. vm_refl. Qed.
Lemma RE_inflate_x1278 : is_ecall 4291823123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1278 : decode_any 4291823123 = Some (OpImm ALU_ADD 12 0 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x127c *)
Lemma RF_inflate_x127c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x127c)%Z)) : word) = Some 145820323. Proof. vm_refl. Qed.
Lemma RE_inflate_x127c : is_ecall 145820323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x127c : decode_any 145820323 = Some (Store SZ1 2 11 149, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1280 *)
Lemma RF_inflate_x1280 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1280)%Z)) : word) = Some 10908771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1280 : is_ecall 10908771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1280 : decode_any 10908771 = Some (Branch BC_GEU 12 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1284 *)
Lemma RF_inflate_x1284 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1284)%Z)) : word) = Some 1539313775. Proof. vm_refl. Qed.
Lemma RE_inflate_x1284 : is_ecall 1539313775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1284 : decode_any 1539313775 = Some (Jal 0 5564, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1288 *)
Lemma RF_inflate_x1288 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1288)%Z)) : word) = Some 17618195. Proof. vm_refl. Qed.
Lemma RE_inflate_x1288 : is_ecall 17618195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1288 : decode_any 17618195 = Some (ShiftImm ALU_SRL 10 25 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x128c *)
Lemma RF_inflate_x128c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x128c)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x128c : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x128c : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1290 *)
Lemma RF_inflate_x1290 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1290)%Z)) : word) = Some 4290774547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1290 : is_ecall 4290774547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1290 : decode_any 4290774547 = Some (OpImm ALU_ADD 12 0 4092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1294 *)
Lemma RF_inflate_x1294 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1294)%Z)) : word) = Some 144771875. Proof. vm_refl. Qed.
Lemma RE_inflate_x1294 : is_ecall 144771875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1294 : decode_any 144771875 = Some (Store SZ1 2 10 150, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1298 *)
Lemma RF_inflate_x1298 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1298)%Z)) : word) = Some 11957347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1298 : is_ecall 11957347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1298 : decode_any 11957347 = Some (Branch BC_GEU 12 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x129c *)
Lemma RF_inflate_x129c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x129c)%Z)) : word) = Some 1514147951. Proof. vm_refl. Qed.
Lemma RE_inflate_x129c : is_ecall 1514147951 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x129c : decode_any 1514147951 = Some (Jal 0 5540, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12a0 *)
Lemma RF_inflate_x12a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12a0)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x12a0 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12a0 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12a4 *)
Lemma RF_inflate_x12a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12a4)%Z)) : word) = Some 26006931. Proof. vm_refl. Qed.
Lemma RE_inflate_x12a4 : is_ecall 26006931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12a4 : decode_any 26006931 = Some (ShiftImm ALU_SRL 11 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12a8 *)
Lemma RF_inflate_x12a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12a8)%Z)) : word) = Some 145820579. Proof. vm_refl. Qed.
Lemma RE_inflate_x12a8 : is_ecall 145820579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12a8 : decode_any 145820579 = Some (Store SZ1 2 11 151, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12ac *)
Lemma RF_inflate_x12ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12ac)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x12ac : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12ac : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12b0 *)
Lemma RF_inflate_x12b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12b0)%Z)) : word) = Some 4195859. Proof. vm_refl. Qed.
Lemma RE_inflate_x12b0 : is_ecall 4195859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12b0 : decode_any 4195859 = Some (OpImm ALU_ADD 12 0 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12b4 *)
Lemma RF_inflate_x12b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12b4)%Z)) : word) = Some 3617554671. Proof. vm_refl. Qed.
Lemma RE_inflate_x12b4 : is_ecall 3617554671 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12b4 : decode_any 3617554671 = Some (Jal 1 2067832, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12b8 *)
Lemma RF_inflate_x12b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12b8)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x12b8 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12b8 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12bc *)
Lemma RF_inflate_x12bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12bc)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x12bc : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12bc : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12c0 *)
Lemma RF_inflate_x12c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12c0)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x12c0 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12c0 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12c4 *)
Lemma RF_inflate_x12c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12c4)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x12c4 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12c4 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12c8 *)
Lemma RF_inflate_x12c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12c8)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x12c8 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12c8 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12cc *)
Lemma RF_inflate_x12cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12cc)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x12cc : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12cc : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12d0 *)
Lemma RF_inflate_x12d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12d0)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x12d0 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12d0 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12d4 *)
Lemma RF_inflate_x12d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12d4)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x12d4 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12d4 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12d8 *)
Lemma RF_inflate_x12d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12d8)%Z)) : word) = Some 4267738643. Proof. vm_refl. Qed.
Lemma RE_inflate_x12d8 : is_ecall 4267738643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12d8 : decode_any 4267738643 = Some (OpImm ALU_ADD 12 1 4070, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12dc *)
Lemma RF_inflate_x12dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12dc)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x12dc : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12dc : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12e0 *)
Lemma RF_inflate_x12e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12e0)%Z)) : word) = Some 853523. Proof. vm_refl. Qed.
Lemma RE_inflate_x12e0 : is_ecall 853523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12e0 : decode_any 853523 = Some (OpImm ALU_ADD 12 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12e4 *)
Lemma RF_inflate_x12e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12e4)%Z)) : word) = Some 755475. Proof. vm_refl. Qed.
Lemma RE_inflate_x12e4 : is_ecall 755475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12e4 : decode_any 755475 = Some (OpImm ALU_ADD 14 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12e8 *)
Lemma RF_inflate_x12e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12e8)%Z)) : word) = Some 853907. Proof. vm_refl. Qed.
Lemma RE_inflate_x12e8 : is_ecall 853907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12e8 : decode_any 853907 = Some (OpImm ALU_ADD 15 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12ec *)
Lemma RF_inflate_x12ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12ec)%Z)) : word) = Some 623251. Proof. vm_refl. Qed.
Lemma RE_inflate_x12ec : is_ecall 623251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12ec : decode_any 623251 = Some (OpImm ALU_ADD 5 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12f0 *)
Lemma RF_inflate_x12f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12f0)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_x12f0 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12f0 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12f4 *)
Lemma RF_inflate_x12f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12f4)%Z)) : word) = Some 758883. Proof. vm_refl. Qed.
Lemma RE_inflate_x12f4 : is_ecall 758883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12f4 : decode_any 758883 = Some (Branch BC_NE 23 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12f8 *)
Lemma RF_inflate_x12f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12f8)%Z)) : word) = Some 306188399. Proof. vm_refl. Qed.
Lemma RE_inflate_x12f8 : is_ecall 306188399 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12f8 : decode_any 306188399 = Some (Jal 0 4388, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x12fc *)
Lemma RF_inflate_x12fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x12fc)%Z)) : word) = Some 1542035. Proof. vm_refl. Qed.
Lemma RE_inflate_x12fc : is_ecall 1542035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x12fc : decode_any 1542035 = Some (OpImm ALU_ADD 15 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1300 *)
Lemma RF_inflate_x1300 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1300)%Z)) : word) = Some 2098579. Proof. vm_refl. Qed.
Lemma RE_inflate_x1300 : is_ecall 2098579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1300 : decode_any 2098579 = Some (OpImm ALU_ADD 11 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1304 *)
Lemma RF_inflate_x1304 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1304)%Z)) : word) = Some 12055651. Proof. vm_refl. Qed.
Lemma RE_inflate_x1304 : is_ecall 12055651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1304 : decode_any 12055651 = Some (Branch BC_GEU 15 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1308 *)
Lemma RF_inflate_x1308 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1308)%Z)) : word) = Some 1400901743. Proof. vm_refl. Qed.
Lemma RE_inflate_x1308 : is_ecall 1400901743 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1308 : decode_any 1400901743 = Some (Jal 0 5432, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x130c *)
Lemma RF_inflate_x130c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x130c)%Z)) : word) = Some 165907. Proof. vm_refl. Qed.
Lemma RE_inflate_x130c : is_ecall 165907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x130c : decode_any 165907 = Some (OpImm ALU_ADD 16 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1310 *)
Lemma RF_inflate_x1310 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1310)%Z)) : word) = Some 574851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1310 : is_ecall 574851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1310 : decode_any 574851 = Some (Load SZ1 false 11 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1314 *)
Lemma RF_inflate_x1314 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1314)%Z)) : word) = Some 1608979. Proof. vm_refl. Qed.
Lemma RE_inflate_x1314 : is_ecall 1608979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1314 : decode_any 1608979 = Some (OpImm ALU_ADD 26 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1318 *)
Lemma RF_inflate_x1318 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1318)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_x1318 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1318 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x131c *)
Lemma RF_inflate_x131c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x131c)%Z)) : word) = Some 8389395. Proof. vm_refl. Qed.
Lemma RE_inflate_x131c : is_ecall 8389395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x131c : decode_any 8389395 = Some (OpImm ALU_ADD 6 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1320 *)
Lemma RF_inflate_x1320 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1320)%Z)) : word) = Some 5608883. Proof. vm_refl. Qed.
Lemma RE_inflate_x1320 : is_ecall 5608883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1320 : decode_any 5608883 = Some (Op ALU_SLL 11 11 5, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1324 *)
Lemma RF_inflate_x1324 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1324)%Z)) : word) = Some 26578099. Proof. vm_refl. Qed.
Lemma RE_inflate_x1324 : is_ecall 26578099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1324 : decode_any 26578099 = Some (Op ALU_ADD 25 11 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1328 *)
Lemma RF_inflate_x1328 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1328)%Z)) : word) = Some 8553107. Proof. vm_refl. Qed.
Lemma RE_inflate_x1328 : is_ecall 8553107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1328 : decode_any 8553107 = Some (OpImm ALU_ADD 5 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x132c *)
Lemma RF_inflate_x132c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x132c)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_x132c : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x132c : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1330 *)
Lemma RF_inflate_x1330 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1330)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1330 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1330 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1334 *)
Lemma RF_inflate_x1334 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1334)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1334 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1334 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1338 *)
Lemma RF_inflate_x1338 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1338)%Z)) : word) = Some 4201148131. Proof. vm_refl. Qed.
Lemma RE_inflate_x1338 : is_ecall 4201148131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1338 : decode_any 4201148131 = Some (Branch BC_LTU 16 6 8124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x133c *)
Lemma RF_inflate_x133c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x133c)%Z)) : word) = Some 58996227. Proof. vm_refl. Qed.
Lemma RE_inflate_x133c : is_ecall 58996227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x133c : decode_any 58996227 = Some (Load SZ8 true 12 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1340 *)
Lemma RF_inflate_x1340 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1340)%Z)) : word) = Some 33948771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1340 : is_ecall 33948771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1340 : decode_any 33948771 = Some (Branch BC_EQ 12 0 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1344 *)
Lemma RF_inflate_x1344 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1344)%Z)) : word) = Some 7763347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1344 : is_ecall 7763347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1344 : decode_any 7763347 = Some (OpImm ALU_AND 11 12 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1348 *)
Lemma RF_inflate_x1348 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1348)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1348 : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1348 : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x134c *)
Lemma RF_inflate_x134c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x134c)%Z)) : word) = Some 1329598575. Proof. vm_refl. Qed.
Lemma RE_inflate_x134c : is_ecall 1329598575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x134c : decode_any 1329598575 = Some (Jal 0 5364, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1350 *)
Lemma RF_inflate_x1350 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1350)%Z)) : word) = Some 268236179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1350 : is_ecall 268236179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1350 : decode_any 268236179 = Some (OpImm ALU_AND 11 25 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1354 *)
Lemma RF_inflate_x1354 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1354)%Z)) : word) = Some 9229971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1354 : is_ecall 9229971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1354 : decode_any 9229971 = Some (ShiftImm ALU_SRL 13 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1358 *)
Lemma RF_inflate_x1358 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1358)%Z)) : word) = Some 11937827. Proof. vm_refl. Qed.
Lemma RE_inflate_x1358 : is_ecall 11937827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1358 : decode_any 11937827 = Some (Store SZ4 12 11 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x135c *)
Lemma RF_inflate_x135c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x135c)%Z)) : word) = Some 14035491. Proof. vm_refl. Qed.
Lemma RE_inflate_x135c : is_ecall 14035491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x135c : decode_any 14035491 = Some (Store SZ4 12 13 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1360 *)
Lemma RF_inflate_x1360 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1360)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1360 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1360 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1364 *)
Lemma RF_inflate_x1364 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1364)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1364 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1364 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1368 *)
Lemma RF_inflate_x1368 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1368)%Z)) : word) = Some 30688771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1368 : is_ecall 30688771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1368 : decode_any 30688771 = Some (Load SZ1 false 12 8 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x136c *)
Lemma RF_inflate_x136c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x136c)%Z)) : word) = Some 2520595. Proof. vm_refl. Qed.
Lemma RE_inflate_x136c : is_ecall 2520595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x136c : decode_any 2520595 = Some (OpImm ALU_AND 12 12 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1370 *)
Lemma RF_inflate_x1370 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1370)%Z)) : word) = Some 67504739. Proof. vm_refl. Qed.
Lemma RE_inflate_x1370 : is_ecall 67504739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1370 : decode_any 67504739 = Some (Branch BC_EQ 12 0 84, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1374 *)
Lemma RF_inflate_x1374 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1374)%Z)) : word) = Some 17057283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1374 : is_ecall 17057283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1374 : decode_any 17057283 = Some (Load SZ1 false 12 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1378 *)
Lemma RF_inflate_x1378 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1378)%Z)) : word) = Some 4617747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1378 : is_ecall 4617747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1378 : decode_any 4617747 = Some (OpImm ALU_AND 12 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x137c *)
Lemma RF_inflate_x137c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x137c)%Z)) : word) = Some 67503203. Proof. vm_refl. Qed.
Lemma RE_inflate_x137c : is_ecall 67503203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x137c : decode_any 67503203 = Some (Branch BC_EQ 12 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1380 *)
Lemma RF_inflate_x1380 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1380)%Z)) : word) = Some 4293920019. Proof. vm_refl. Qed.
Lemma RE_inflate_x1380 : is_ecall 4293920019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1380 : decode_any 4293920019 = Some (OpImm ALU_ADD 10 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1384 *)
Lemma RF_inflate_x1384 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1384)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1384 : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1384 : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1388 *)
Lemma RF_inflate_x1388 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1388)%Z)) : word) = Some 160500259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1388 : is_ecall 160500259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1388 : decode_any 160500259 = Some (Store SZ1 2 25 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x138c *)
Lemma RF_inflate_x138c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x138c)%Z)) : word) = Some 10851427. Proof. vm_refl. Qed.
Lemma RE_inflate_x138c : is_ecall 10851427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x138c : decode_any 10851427 = Some (Branch BC_NE 11 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1390 *)
Lemma RF_inflate_x1390 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1390)%Z)) : word) = Some 1258295407. Proof. vm_refl. Qed.
Lemma RE_inflate_x1390 : is_ecall 1258295407 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1390 : decode_any 1258295407 = Some (Jal 0 5296, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1394 *)
Lemma RF_inflate_x1394 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1394)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1394 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1394 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1398 *)
Lemma RF_inflate_x1398 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1398)%Z)) : word) = Some 9229715. Proof. vm_refl. Qed.
Lemma RE_inflate_x1398 : is_ecall 9229715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1398 : decode_any 9229715 = Some (ShiftImm ALU_SRL 11 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x139c *)
Lemma RF_inflate_x139c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x139c)%Z)) : word) = Some 145820323. Proof. vm_refl. Qed.
Lemma RE_inflate_x139c : is_ecall 145820323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x139c : decode_any 145820323 = Some (Store SZ1 2 11 149, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13a0 *)
Lemma RF_inflate_x13a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13a0)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x13a0 : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13a0 : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13a4 *)
Lemma RF_inflate_x13a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13a4)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x13a4 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13a4 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13a8 *)
Lemma RF_inflate_x13a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13a8)%Z)) : word) = Some 3361702127. Proof. vm_refl. Qed.
Lemma RE_inflate_x13a8 : is_ecall 3361702127 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13a8 : decode_any 3361702127 = Some (Jal 1 2067588, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13ac *)
Lemma RF_inflate_x13ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13ac)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x13ac : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13ac : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13b0 *)
Lemma RF_inflate_x13b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13b0)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x13b0 : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13b0 : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13b4 *)
Lemma RF_inflate_x13b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13b4)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x13b4 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13b4 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13b8 *)
Lemma RF_inflate_x13b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13b8)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x13b8 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13b8 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13bc *)
Lemma RF_inflate_x13bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13bc)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x13bc : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13bc : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13c0 *)
Lemma RF_inflate_x13c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13c0)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x13c0 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13c0 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13c4 *)
Lemma RF_inflate_x13c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13c4)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x13c4 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13c4 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13c8 *)
Lemma RF_inflate_x13c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13c8)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x13c8 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13c8 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13cc *)
Lemma RF_inflate_x13cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13cc)%Z)) : word) = Some 29648387. Proof. vm_refl. Qed.
Lemma RE_inflate_x13cc : is_ecall 29648387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13cc : decode_any 29648387 = Some (Load SZ4 false 12 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13d0 *)
Lemma RF_inflate_x13d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13d0)%Z)) : word) = Some 4268787475. Proof. vm_refl. Qed.
Lemma RE_inflate_x13d0 : is_ecall 4268787475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13d0 : decode_any 4268787475 = Some (OpImm ALU_ADD 14 1 4071, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13d4 *)
Lemma RF_inflate_x13d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13d4)%Z)) : word) = Some 1074165651. Proof. vm_refl. Qed.
Lemma RE_inflate_x13d4 : is_ecall 1074165651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13d4 : decode_any 1074165651 = Some (OpImm ALU_AND 15 12 1024, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13d8 *)
Lemma RF_inflate_x13d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13d8)%Z)) : word) = Some 14951459. Proof. vm_refl. Qed.
Lemma RE_inflate_x13d8 : is_ecall 14951459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13d8 : decode_any 14951459 = Some (Store SZ4 8 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13dc *)
Lemma RF_inflate_x13dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13dc)%Z)) : word) = Some 34051171. Proof. vm_refl. Qed.
Lemma RE_inflate_x13dc : is_ecall 34051171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13dc : decode_any 34051171 = Some (Branch BC_NE 15 0 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13e0 *)
Lemma RF_inflate_x13e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13e0)%Z)) : word) = Some 58996227. Proof. vm_refl. Qed.
Lemma RE_inflate_x13e0 : is_ecall 58996227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13e0 : decode_any 58996227 = Some (Load SZ8 true 12 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13e4 *)
Lemma RF_inflate_x13e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13e4)%Z)) : word) = Some 201719907. Proof. vm_refl. Qed.
Lemma RE_inflate_x13e4 : is_ecall 201719907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13e4 : decode_any 201719907 = Some (Branch BC_EQ 12 0 192, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13e8 *)
Lemma RF_inflate_x13e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13e8)%Z)) : word) = Some 7763347. Proof. vm_refl. Qed.
Lemma RE_inflate_x13e8 : is_ecall 7763347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13e8 : decode_any 7763347 = Some (OpImm ALU_AND 11 12 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13ec *)
Lemma RF_inflate_x13ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13ec)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x13ec : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13ec : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13f0 *)
Lemma RF_inflate_x13f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13f0)%Z)) : word) = Some 1157632111. Proof. vm_refl. Qed.
Lemma RE_inflate_x13f0 : is_ecall 1157632111 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13f0 : decode_any 1157632111 = Some (Jal 0 5200, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13f4 *)
Lemma RF_inflate_x13f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13f4)%Z)) : word) = Some 408611. Proof. vm_refl. Qed.
Lemma RE_inflate_x13f4 : is_ecall 408611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13f4 : decode_any 408611 = Some (Store SZ8 12 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13f8 *)
Lemma RF_inflate_x13f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13f8)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x13f8 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13f8 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x13fc *)
Lemma RF_inflate_x13fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x13fc)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x13fc : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x13fc : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1400 *)
Lemma RF_inflate_x1400 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1400)%Z)) : word) = Some 171966575. Proof. vm_refl. Qed.
Lemma RE_inflate_x1400 : is_ecall 171966575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1400 : decode_any 171966575 = Some (Jal 0 164, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1404 *)
Lemma RF_inflate_x1404 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1404)%Z)) : word) = Some 853651. Proof. vm_refl. Qed.
Lemma RE_inflate_x1404 : is_ecall 853651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1404 : decode_any 853651 = Some (OpImm ALU_ADD 13 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1408 *)
Lemma RF_inflate_x1408 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1408)%Z)) : word) = Some 624787. Proof. vm_refl. Qed.
Lemma RE_inflate_x1408 : is_ecall 624787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1408 : decode_any 624787 = Some (OpImm ALU_ADD 17 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x140c *)
Lemma RF_inflate_x140c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x140c)%Z)) : word) = Some 755091. Proof. vm_refl. Qed.
Lemma RE_inflate_x140c : is_ecall 755091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x140c : decode_any 755091 = Some (OpImm ALU_ADD 11 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1410 *)
Lemma RF_inflate_x1410 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1410)%Z)) : word) = Some 853907. Proof. vm_refl. Qed.
Lemma RE_inflate_x1410 : is_ecall 853907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1410 : decode_any 853907 = Some (OpImm ALU_ADD 15 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1414 *)
Lemma RF_inflate_x1414 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1414)%Z)) : word) = Some 365667. Proof. vm_refl. Qed.
Lemma RE_inflate_x1414 : is_ecall 365667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1414 : decode_any 365667 = Some (Branch BC_NE 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1418 *)
Lemma RF_inflate_x1418 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1418)%Z)) : word) = Some 2119172207. Proof. vm_refl. Qed.
Lemma RE_inflate_x1418 : is_ecall 2119172207 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1418 : decode_any 2119172207 = Some (Jal 0 4068, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x141c *)
Lemma RF_inflate_x141c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x141c)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_inflate_x141c : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x141c : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1420 *)
Lemma RF_inflate_x1420 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1420)%Z)) : word) = Some 2099219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1420 : is_ecall 2099219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1420 : decode_any 2099219 = Some (OpImm ALU_ADD 16 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1424 *)
Lemma RF_inflate_x1424 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1424)%Z)) : word) = Some 17232995. Proof. vm_refl. Qed.
Lemma RE_inflate_x1424 : is_ecall 17232995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1424 : decode_any 17232995 = Some (Branch BC_GEU 13 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1428 *)
Lemma RF_inflate_x1428 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1428)%Z)) : word) = Some 1098911855. Proof. vm_refl. Qed.
Lemma RE_inflate_x1428 : is_ecall 1098911855 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1428 : decode_any 1098911855 = Some (Jal 0 5144, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x142c *)
Lemma RF_inflate_x142c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x142c)%Z)) : word) = Some 558867. Proof. vm_refl. Qed.
Lemma RE_inflate_x142c : is_ecall 558867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x142c : decode_any 558867 = Some (OpImm ALU_ADD 14 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1430 *)
Lemma RF_inflate_x1430 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1430)%Z)) : word) = Some 510083. Proof. vm_refl. Qed.
Lemma RE_inflate_x1430 : is_ecall 510083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1430 : decode_any 510083 = Some (Load SZ1 false 17 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1434 *)
Lemma RF_inflate_x1434 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1434)%Z)) : word) = Some 1542163. Proof. vm_refl. Qed.
Lemma RE_inflate_x1434 : is_ecall 1542163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1434 : decode_any 1542163 = Some (OpImm ALU_ADD 16 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1438 *)
Lemma RF_inflate_x1438 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1438)%Z)) : word) = Some 4294280603. Proof. vm_refl. Qed.
Lemma RE_inflate_x1438 : is_ecall 4294280603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1438 : decode_any 4294280603 = Some (OpImm32 11 11 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x143c *)
Lemma RF_inflate_x143c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x143c)%Z)) : word) = Some 8389267. Proof. vm_refl. Qed.
Lemma RE_inflate_x143c : is_ecall 8389267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x143c : decode_any 8389267 = Some (OpImm ALU_ADD 5 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1440 *)
Lemma RF_inflate_x1440 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1440)%Z)) : word) = Some 15243187. Proof. vm_refl. Qed.
Lemma RE_inflate_x1440 : is_ecall 15243187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1440 : decode_any 15243187 = Some (Op ALU_SLL 15 17 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1444 *)
Lemma RF_inflate_x1444 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1444)%Z)) : word) = Some 26709171. Proof. vm_refl. Qed.
Lemma RE_inflate_x1444 : is_ecall 26709171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1444 : decode_any 26709171 = Some (Op ALU_ADD 25 15 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1448 *)
Lemma RF_inflate_x1448 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1448)%Z)) : word) = Some 8849555. Proof. vm_refl. Qed.
Lemma RE_inflate_x1448 : is_ecall 8849555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1448 : decode_any 8849555 = Some (OpImm ALU_ADD 17 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x144c *)
Lemma RF_inflate_x144c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x144c)%Z)) : word) = Some 526227. Proof. vm_refl. Qed.
Lemma RE_inflate_x144c : is_ecall 526227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x144c : decode_any 526227 = Some (OpImm ALU_ADD 15 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1450 *)
Lemma RF_inflate_x1450 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1450)%Z)) : word) = Some 4233585379. Proof. vm_refl. Qed.
Lemma RE_inflate_x1450 : is_ecall 4233585379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1450 : decode_any 4233585379 = Some (Branch BC_LTU 14 5 8132, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1454 *)
Lemma RF_inflate_x1454 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1454)%Z)) : word) = Some 527635. Proof. vm_refl. Qed.
Lemma RE_inflate_x1454 : is_ecall 527635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1454 : decode_any 527635 = Some (OpImm ALU_ADD 26 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1458 *)
Lemma RF_inflate_x1458 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1458)%Z)) : word) = Some 363411. Proof. vm_refl. Qed.
Lemma RE_inflate_x1458 : is_ecall 363411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1458 : decode_any 363411 = Some (OpImm ALU_ADD 23 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x145c *)
Lemma RF_inflate_x145c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x145c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x145c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x145c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1460 *)
Lemma RF_inflate_x1460 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1460)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1460 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1460 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1464 *)
Lemma RF_inflate_x1464 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1464)%Z)) : word) = Some 58996483. Proof. vm_refl. Qed.
Lemma RE_inflate_x1464 : is_ecall 58996483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1464 : decode_any 58996483 = Some (Load SZ8 true 14 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1468 *)
Lemma RF_inflate_x1468 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1468)%Z)) : word) = Some 127149603. Proof. vm_refl. Qed.
Lemma RE_inflate_x1468 : is_ecall 127149603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1468 : decode_any 127149603 = Some (Store SZ4 8 25 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x146c *)
Lemma RF_inflate_x146c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x146c)%Z)) : word) = Some 462435. Proof. vm_refl. Qed.
Lemma RE_inflate_x146c : is_ecall 462435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x146c : decode_any 462435 = Some (Branch BC_EQ 14 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1470 *)
Lemma RF_inflate_x1470 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1470)%Z)) : word) = Some 7828883. Proof. vm_refl. Qed.
Lemma RE_inflate_x1470 : is_ecall 7828883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1470 : decode_any 7828883 = Some (OpImm ALU_AND 11 14 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1474 *)
Lemma RF_inflate_x1474 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1474)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1474 : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1474 : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1478 *)
Lemma RF_inflate_x1478 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1478)%Z)) : word) = Some 1015025775. Proof. vm_refl. Qed.
Lemma RE_inflate_x1478 : is_ecall 1015025775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1478 : decode_any 1015025775 = Some (Jal 0 5064, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x147c *)
Lemma RF_inflate_x147c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x147c)%Z)) : word) = Some 60235811. Proof. vm_refl. Qed.
Lemma RE_inflate_x147c : is_ecall 60235811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x147c : decode_any 60235811 = Some (Store SZ4 14 25 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1480 *)
Lemma RF_inflate_x1480 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1480)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1480 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1480 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1484 *)
Lemma RF_inflate_x1484 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1484)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1484 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1484 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1488 *)
Lemma RF_inflate_x1488 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1488)%Z)) : word) = Some 537294355. Proof. vm_refl. Qed.
Lemma RE_inflate_x1488 : is_ecall 537294355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1488 : decode_any 537294355 = Some (OpImm ALU_AND 12 12 512, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x148c *)
Lemma RF_inflate_x148c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x148c)%Z)) : word) = Some 395363. Proof. vm_refl. Qed.
Lemma RE_inflate_x148c : is_ecall 395363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x148c : decode_any 395363 = Some (Branch BC_EQ 12 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1490 *)
Lemma RF_inflate_x1490 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1490)%Z)) : word) = Some 17057283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1490 : is_ecall 17057283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1490 : decode_any 17057283 = Some (Load SZ1 false 12 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1494 *)
Lemma RF_inflate_x1494 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1494)%Z)) : word) = Some 4617747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1494 : is_ecall 4617747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1494 : decode_any 4617747 = Some (OpImm ALU_AND 12 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1498 *)
Lemma RF_inflate_x1498 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1498)%Z)) : word) = Some 134617699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1498 : is_ecall 134617699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1498 : decode_any 134617699 = Some (Branch BC_NE 12 0 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x149c *)
Lemma RF_inflate_x149c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x149c)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x149c : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x149c : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14a0 *)
Lemma RF_inflate_x14a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14a0)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x14a0 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14a0 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14a4 *)
Lemma RF_inflate_x14a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14a4)%Z)) : word) = Some 4269835795. Proof. vm_refl. Qed.
Lemma RE_inflate_x14a4 : is_ecall 4269835795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14a4 : decode_any 4269835795 = Some (OpImm ALU_ADD 12 1 4072, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14a8 *)
Lemma RF_inflate_x14a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14a8)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x14a8 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14a8 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14ac *)
Lemma RF_inflate_x14ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14ac)%Z)) : word) = Some 29648387. Proof. vm_refl. Qed.
Lemma RE_inflate_x14ac : is_ecall 29648387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14ac : decode_any 29648387 = Some (Load SZ4 false 12 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14b0 *)
Lemma RF_inflate_x14b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14b0)%Z)) : word) = Some 1074165523. Proof. vm_refl. Qed.
Lemma RE_inflate_x14b0 : is_ecall 1074165523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14b0 : decode_any 1074165523 = Some (OpImm ALU_AND 14 12 1024, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14b4 *)
Lemma RF_inflate_x14b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14b4)%Z)) : word) = Some 464483. Proof. vm_refl. Qed.
Lemma RE_inflate_x14b4 : is_ecall 464483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14b4 : decode_any 464483 = Some (Branch BC_NE 14 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14b8 *)
Lemma RF_inflate_x14b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14b8)%Z)) : word) = Some 853523. Proof. vm_refl. Qed.
Lemma RE_inflate_x14b8 : is_ecall 853523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14b8 : decode_any 853523 = Some (OpImm ALU_ADD 12 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14bc *)
Lemma RF_inflate_x14bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14bc)%Z)) : word) = Some 750780527. Proof. vm_refl. Qed.
Lemma RE_inflate_x14bc : is_ecall 750780527 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14bc : decode_any 750780527 = Some (Jal 0 716, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14c0 *)
Lemma RF_inflate_x14c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14c0)%Z)) : word) = Some 113518339. Proof. vm_refl. Qed.
Lemma RE_inflate_x14c0 : is_ecall 113518339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14c0 : decode_any 113518339 = Some (Load SZ4 true 14 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14c4 *)
Lemma RF_inflate_x14c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14c4)%Z)) : word) = Some 462227. Proof. vm_refl. Qed.
Lemma RE_inflate_x14c4 : is_ecall 462227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14c4 : decode_any 462227 = Some (OpImm ALU_ADD 27 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14c8 *)
Lemma RF_inflate_x14c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14c8)%Z)) : word) = Some 24601699. Proof. vm_refl. Qed.
Lemma RE_inflate_x14c8 : is_ecall 24601699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14c8 : decode_any 24601699 = Some (Branch BC_LTU 14 23 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14cc *)
Lemma RF_inflate_x14cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14cc)%Z)) : word) = Some 757139. Proof. vm_refl. Qed.
Lemma RE_inflate_x14cc : is_ecall 757139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14cc : decode_any 757139 = Some (OpImm ALU_ADD 27 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14d0 *)
Lemma RF_inflate_x14d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14d0)%Z)) : word) = Some 67996259. Proof. vm_refl. Qed.
Lemma RE_inflate_x14d0 : is_ecall 67996259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14d0 : decode_any 67996259 = Some (Branch BC_EQ 27 0 84, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14d4 *)
Lemma RF_inflate_x14d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14d4)%Z)) : word) = Some 58996355. Proof. vm_refl. Qed.
Lemma RE_inflate_x14d4 : is_ecall 58996355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14d4 : decode_any 58996355 = Some (Load SZ8 true 13 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14d8 *)
Lemma RF_inflate_x14d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14d8)%Z)) : word) = Some 570855011. Proof. vm_refl. Qed.
Lemma RE_inflate_x14d8 : is_ecall 570855011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14d8 : decode_any 570855011 = Some (Branch BC_EQ 13 0 572, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14dc *)
Lemma RF_inflate_x14dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14dc)%Z)) : word) = Some 7796115. Proof. vm_refl. Qed.
Lemma RE_inflate_x14dc : is_ecall 7796115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14dc : decode_any 7796115 = Some (OpImm ALU_AND 11 13 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14e0 *)
Lemma RF_inflate_x14e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14e0)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x14e0 : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14e0 : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14e4 *)
Lemma RF_inflate_x14e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14e4)%Z)) : word) = Some 901779567. Proof. vm_refl. Qed.
Lemma RE_inflate_x14e4 : is_ecall 901779567 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14e4 : decode_any 901779567 = Some (Jal 0 4956, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14e8 *)
Lemma RF_inflate_x14e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14e8)%Z)) : word) = Some 25605507. Proof. vm_refl. Qed.
Lemma RE_inflate_x14e8 : is_ecall 25605507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14e8 : decode_any 25605507 = Some (Load SZ8 true 11 13 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14ec *)
Lemma RF_inflate_x14ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14ec)%Z)) : word) = Some 570786915. Proof. vm_refl. Qed.
Lemma RE_inflate_x14ec : is_ecall 570786915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14ec : decode_any 570786915 = Some (Branch BC_EQ 11 0 552, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14f0 *)
Lemma RF_inflate_x14f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14f0)%Z)) : word) = Some 33990531. Proof. vm_refl. Qed.
Lemma RE_inflate_x14f0 : is_ecall 33990531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14f0 : decode_any 33990531 = Some (Load SZ4 true 15 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14f4 *)
Lemma RF_inflate_x14f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14f4)%Z)) : word) = Some 38184579. Proof. vm_refl. Qed.
Lemma RE_inflate_x14f4 : is_ecall 38184579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14f4 : decode_any 38184579 = Some (Load SZ4 true 13 13 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14f8 *)
Lemma RF_inflate_x14f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14f8)%Z)) : word) = Some 1088915259. Proof. vm_refl. Qed.
Lemma RE_inflate_x14f8 : is_ecall 1088915259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14f8 : decode_any 1088915259 = Some (Op32 ALU_SUB 14 15 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x14fc *)
Lemma RF_inflate_x14fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x14fc)%Z)) : word) = Some 550992995. Proof. vm_refl. Qed.
Lemma RE_inflate_x14fc : is_ecall 550992995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x14fc : decode_any 550992995 = Some (Branch BC_GEU 14 13 536, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1500 *)
Lemma RF_inflate_x1500 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1500)%Z)) : word) = Some 34018579. Proof. vm_refl. Qed.
Lemma RE_inflate_x1500 : is_ecall 34018579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1500 : decode_any 34018579 = Some (ShiftImm ALU_SLL 10 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1504 *)
Lemma RF_inflate_x1504 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1504)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x1504 : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1504 : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1508 *)
Lemma RF_inflate_x1508 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1508)%Z)) : word) = Some 4294297107. Proof. vm_refl. Qed.
Lemma RE_inflate_x1508 : is_ecall 4294297107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1508 : decode_any 4294297107 = Some (OpImm ALU_XOR 12 11 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x150c *)
Lemma RF_inflate_x150c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x150c)%Z)) : word) = Some 10908771. Proof. vm_refl. Qed.
Lemma RE_inflate_x150c : is_ecall 10908771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x150c : decode_any 10908771 = Some (Branch BC_GEU 12 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1510 *)
Lemma RF_inflate_x1510 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1510)%Z)) : word) = Some 855642223. Proof. vm_refl. Qed.
Lemma RE_inflate_x1510 : is_ecall 855642223 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1510 : decode_any 855642223 = Some (Jal 0 4912, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1514 *)
Lemma RF_inflate_x1514 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1514)%Z)) : word) = Some 28771899. Proof. vm_refl. Qed.
Lemma RE_inflate_x1514 : is_ecall 28771899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1514 : decode_any 28771899 = Some (Op32 ALU_ADD 12 14 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1518 *)
Lemma RF_inflate_x1518 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1518)%Z)) : word) = Some 482798691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1518 : is_ecall 482798691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1518 : decode_any 482798691 = Some (Branch BC_LTU 13 12 472, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x151c *)
Lemma RF_inflate_x151c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x151c)%Z)) : word) = Some 886419. Proof. vm_refl. Qed.
Lemma RE_inflate_x151c : is_ecall 886419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x151c : decode_any 886419 = Some (OpImm ALU_ADD 13 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1520 *)
Lemma RF_inflate_x1520 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1520)%Z)) : word) = Some 490733679. Proof. vm_refl. Qed.
Lemma RE_inflate_x1520 : is_ecall 490733679 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1520 : decode_any 490733679 = Some (Jal 0 468, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1524 *)
Lemma RF_inflate_x1524 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1524)%Z)) : word) = Some 853523. Proof. vm_refl. Qed.
Lemma RE_inflate_x1524 : is_ecall 853523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1524 : decode_any 853523 = Some (OpImm ALU_ADD 12 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1528 *)
Lemma RF_inflate_x1528 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1528)%Z)) : word) = Some 633340015. Proof. vm_refl. Qed.
Lemma RE_inflate_x1528 : is_ecall 633340015 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1528 : decode_any 633340015 = Some (Jal 0 604, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x152c *)
Lemma RF_inflate_x152c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x152c)%Z)) : word) = Some 4293920019. Proof. vm_refl. Qed.
Lemma RE_inflate_x152c : is_ecall 4293920019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x152c : decode_any 4293920019 = Some (OpImm ALU_ADD 10 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1530 *)
Lemma RF_inflate_x1530 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1530)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1530 : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1530 : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1534 *)
Lemma RF_inflate_x1534 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1534)%Z)) : word) = Some 160500259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1534 : is_ecall 160500259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1534 : decode_any 160500259 = Some (Store SZ1 2 25 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1538 *)
Lemma RF_inflate_x1538 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1538)%Z)) : word) = Some 10851427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1538 : is_ecall 10851427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1538 : decode_any 10851427 = Some (Branch BC_NE 11 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x153c *)
Lemma RF_inflate_x153c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x153c)%Z)) : word) = Some 809504879. Proof. vm_refl. Qed.
Lemma RE_inflate_x153c : is_ecall 809504879 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x153c : decode_any 809504879 = Some (Jal 0 4868, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1540 *)
Lemma RF_inflate_x1540 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1540)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1540 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1540 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1544 *)
Lemma RF_inflate_x1544 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1544)%Z)) : word) = Some 9229715. Proof. vm_refl. Qed.
Lemma RE_inflate_x1544 : is_ecall 9229715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1544 : decode_any 9229715 = Some (ShiftImm ALU_SRL 11 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1548 *)
Lemma RF_inflate_x1548 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1548)%Z)) : word) = Some 145820323. Proof. vm_refl. Qed.
Lemma RE_inflate_x1548 : is_ecall 145820323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1548 : decode_any 145820323 = Some (Store SZ1 2 11 149, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x154c *)
Lemma RF_inflate_x154c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x154c)%Z)) : word) = Some 155256211. Proof. vm_refl. Qed.
Lemma RE_inflate_x154c : is_ecall 155256211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x154c : decode_any 155256211 = Some (OpImm ALU_ADD 11 2 148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1550 *)
Lemma RF_inflate_x1550 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1550)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1550 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1550 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1554 *)
Lemma RF_inflate_x1554 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1554)%Z)) : word) = Some 2912911599. Proof. vm_refl. Qed.
Lemma RE_inflate_x1554 : is_ecall 2912911599 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1554 : decode_any 2912911599 = Some (Jal 1 2067160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1558 *)
Lemma RF_inflate_x1558 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1558)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1558 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1558 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x155c *)
Lemma RF_inflate_x155c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x155c)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x155c : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x155c : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1560 *)
Lemma RF_inflate_x1560 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1560)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1560 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1560 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1564 *)
Lemma RF_inflate_x1564 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1564)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1564 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1564 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1568 *)
Lemma RF_inflate_x1568 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1568)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1568 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1568 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x156c *)
Lemma RF_inflate_x156c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x156c)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x156c : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x156c : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1570 *)
Lemma RF_inflate_x1570 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1570)%Z)) : word) = Some 3902795887. Proof. vm_refl. Qed.
Lemma RE_inflate_x1570 : is_ecall 3902795887 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1570 : decode_any 3902795887 = Some (Jal 0 2096776, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1574 *)
Lemma RF_inflate_x1574 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1574)%Z)) : word) = Some 332899. Proof. vm_refl. Qed.
Lemma RE_inflate_x1574 : is_ecall 332899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1574 : decode_any 332899 = Some (Branch BC_NE 10 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1578 *)
Lemma RF_inflate_x1578 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1578)%Z)) : word) = Some 746590319. Proof. vm_refl. Qed.
Lemma RE_inflate_x1578 : is_ecall 746590319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1578 : decode_any 746590319 = Some (Jal 0 4808, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x157c *)
Lemma RF_inflate_x157c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x157c)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x157c : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x157c : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1580 *)
Lemma RF_inflate_x1580 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1580)%Z)) : word) = Some 1085572531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1580 : is_ecall 1085572531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1580 : decode_any 1085572531 = Some (Op ALU_SUB 11 9 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1584 *)
Lemma RF_inflate_x1584 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1584)%Z)) : word) = Some 4288639215. Proof. vm_refl. Qed.
Lemma RE_inflate_x1584 : is_ecall 4288639215 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1584 : decode_any 4288639215 = Some (Jal 1 2064376, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1588 *)
Lemma RF_inflate_x1588 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1588)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1588 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1588 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x158c *)
Lemma RF_inflate_x158c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x158c)%Z)) : word) = Some 111751203. Proof. vm_refl. Qed.
Lemma RE_inflate_x158c : is_ecall 111751203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x158c : decode_any 111751203 = Some (Store SZ8 18 10 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1590 *)
Lemma RF_inflate_x1590 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1590)%Z)) : word) = Some 17057155. Proof. vm_refl. Qed.
Lemma RE_inflate_x1590 : is_ecall 17057155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1590 : decode_any 17057155 = Some (Load SZ1 false 11 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1594 *)
Lemma RF_inflate_x1594 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1594)%Z)) : word) = Some 4584979. Proof. vm_refl. Qed.
Lemma RE_inflate_x1594 : is_ecall 4584979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1594 : decode_any 4584979 = Some (OpImm ALU_AND 12 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1598 *)
Lemma RF_inflate_x1598 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1598)%Z)) : word) = Some 44315683. Proof. vm_refl. Qed.
Lemma RE_inflate_x1598 : is_ecall 44315683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1598 : decode_any 44315683 = Some (Store SZ8 8 10 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x159c *)
Lemma RF_inflate_x159c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x159c)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x159c : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x159c : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15a0 *)
Lemma RF_inflate_x15a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15a0)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x15a0 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15a0 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15a4 *)
Lemma RF_inflate_x15a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15a4)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x15a4 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15a4 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15a8 *)
Lemma RF_inflate_x15a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15a8)%Z)) : word) = Some 67503715. Proof. vm_refl. Qed.
Lemma RE_inflate_x15a8 : is_ecall 67503715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15a8 : decode_any 67503715 = Some (Branch BC_EQ 12 0 76, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15ac *)
Lemma RF_inflate_x15ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15ac)%Z)) : word) = Some 29632259. Proof. vm_refl. Qed.
Lemma RE_inflate_x15ac : is_ecall 29632259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15ac : decode_any 29632259 = Some (Load SZ4 true 14 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15b0 *)
Lemma RF_inflate_x15b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15b0)%Z)) : word) = Some 820755. Proof. vm_refl. Qed.
Lemma RE_inflate_x15b0 : is_ecall 820755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15b0 : decode_any 820755 = Some (OpImm ALU_ADD 12 25 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15b4 *)
Lemma RF_inflate_x15b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15b4)%Z)) : word) = Some 34020451. Proof. vm_refl. Qed.
Lemma RE_inflate_x15b4 : is_ecall 34020451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15b4 : decode_any 34020451 = Some (Branch BC_NE 14 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15b8 *)
Lemma RF_inflate_x15b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15b8)%Z)) : word) = Some 9229843. Proof. vm_refl. Qed.
Lemma RE_inflate_x15b8 : is_ecall 9229843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15b8 : decode_any 9229843 = Some (ShiftImm ALU_SRL 12 25 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15bc *)
Lemma RF_inflate_x15bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15bc)%Z)) : word) = Some 67383. Proof. vm_refl. Qed.
Lemma RE_inflate_x15bc : is_ecall 67383 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15bc : decode_any 67383 = Some (Lui 14 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15c0 *)
Lemma RF_inflate_x15c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15c0)%Z)) : word) = Some 26007451. Proof. vm_refl. Qed.
Lemma RE_inflate_x15c0 : is_ecall 26007451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15c0 : decode_any 26007451 = Some (ShiftImm32 ALU_SRL 15 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15c4 *)
Lemma RF_inflate_x15c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15c4)%Z)) : word) = Some 4026992403. Proof. vm_refl. Qed.
Lemma RE_inflate_x15c4 : is_ecall 4026992403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15c4 : decode_any 4026992403 = Some (OpImm ALU_ADD 14 14 3840, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15c8 *)
Lemma RF_inflate_x15c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15c8)%Z)) : word) = Some 15103539. Proof. vm_refl. Qed.
Lemma RE_inflate_x15c8 : is_ecall 15103539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15c8 : decode_any 15103539 = Some (Op ALU_AND 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15cc *)
Lemma RF_inflate_x15cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15cc)%Z)) : word) = Some 15529779. Proof. vm_refl. Qed.
Lemma RE_inflate_x15cc : is_ecall 15529779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15cc : decode_any 15529779 = Some (Op ALU_AND 14 25 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15d0 *)
Lemma RF_inflate_x15d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15d0)%Z)) : word) = Some 16148019. Proof. vm_refl. Qed.
Lemma RE_inflate_x15d0 : is_ecall 16148019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15d0 : decode_any 16148019 = Some (Op ALU_OR 12 12 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15d4 *)
Lemma RF_inflate_x15d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15d4)%Z)) : word) = Some 8853267. Proof. vm_refl. Qed.
Lemma RE_inflate_x15d4 : is_ecall 8853267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15d4 : decode_any 8853267 = Some (ShiftImm ALU_SLL 14 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15d8 *)
Lemma RF_inflate_x15d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15d8)%Z)) : word) = Some 25991059. Proof. vm_refl. Qed.
Lemma RE_inflate_x15d8 : is_ecall 25991059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15d8 : decode_any 25991059 = Some (ShiftImm ALU_SLL 15 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15dc *)
Lemma RF_inflate_x15dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15dc)%Z)) : word) = Some 15198003. Proof. vm_refl. Qed.
Lemma RE_inflate_x15dc : is_ecall 15198003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15dc : decode_any 15198003 = Some (Op ALU_OR 14 15 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15e0 *)
Lemma RF_inflate_x15e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15e0)%Z)) : word) = Some 13067827. Proof. vm_refl. Qed.
Lemma RE_inflate_x15e0 : is_ecall 13067827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15e0 : decode_any 13067827 = Some (Op ALU_OR 12 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15e4 *)
Lemma RF_inflate_x15e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15e4)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflate_x15e4 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15e4 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15e8 *)
Lemma RF_inflate_x15e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15e8)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_x15e8 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15e8 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15ec *)
Lemma RF_inflate_x15ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15ec)%Z)) : word) = Some 42219267. Proof. vm_refl. Qed.
Lemma RE_inflate_x15ec : is_ecall 42219267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15ec : decode_any 42219267 = Some (Load SZ8 true 14 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15f0 *)
Lemma RF_inflate_x15f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15f0)%Z)) : word) = Some 216407139. Proof. vm_refl. Qed.
Lemma RE_inflate_x15f0 : is_ecall 216407139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15f0 : decode_any 216407139 = Some (Branch BC_NE 12 14 216, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15f4 *)
Lemma RF_inflate_x15f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15f4)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x15f4 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15f4 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15f8 *)
Lemma RF_inflate_x15f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15f8)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x15f8 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15f8 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x15fc *)
Lemma RF_inflate_x15fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x15fc)%Z)) : word) = Some 117519875. Proof. vm_refl. Qed.
Lemma RE_inflate_x15fc : is_ecall 117519875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x15fc : decode_any 117519875 = Some (Load SZ8 true 12 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1600 *)
Lemma RF_inflate_x1600 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1600)%Z)) : word) = Some 79772707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1600 : is_ecall 79772707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1600 : decode_any 79772707 = Some (Store SZ8 2 12 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1604 *)
Lemma RF_inflate_x1604 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1604)%Z)) : word) = Some 4292904467. Proof. vm_refl. Qed.
Lemma RE_inflate_x1604 : is_ecall 4292904467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1604 : decode_any 4292904467 = Some (OpImm ALU_ADD 12 1 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1608 *)
Lemma RF_inflate_x1608 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1608)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x1608 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1608 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x160c *)
Lemma RF_inflate_x160c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x160c)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x160c : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x160c : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1610 *)
Lemma RF_inflate_x1610 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1610)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1610 : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1610 : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1614 *)
Lemma RF_inflate_x1614 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1614)%Z)) : word) = Some 17049475. Proof. vm_refl. Qed.
Lemma RE_inflate_x1614 : is_ecall 17049475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1614 : decode_any 17049475 = Some (Load SZ4 true 15 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1618 *)
Lemma RF_inflate_x1618 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1618)%Z)) : word) = Some 1913095395. Proof. vm_refl. Qed.
Lemma RE_inflate_x1618 : is_ecall 1913095395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1618 : decode_any 1913095395 = Some (Branch BC_EQ 15 0 3880, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x161c *)
Lemma RF_inflate_x161c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x161c)%Z)) : word) = Some 29632003. Proof. vm_refl. Qed.
Lemma RE_inflate_x161c : is_ecall 29632003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x161c : decode_any 29632003 = Some (Load SZ4 true 12 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1620 *)
Lemma RF_inflate_x1620 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1620)%Z)) : word) = Some 1912996067. Proof. vm_refl. Qed.
Lemma RE_inflate_x1620 : is_ecall 1912996067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1620 : decode_any 1912996067 = Some (Branch BC_EQ 12 0 3872, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1624 *)
Lemma RF_inflate_x1624 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1624)%Z)) : word) = Some 32507283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1624 : is_ecall 32507283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1624 : decode_any 32507283 = Some (OpImm ALU_ADD 11 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1628 *)
Lemma RF_inflate_x1628 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1628)%Z)) : word) = Some 87420515. Proof. vm_refl. Qed.
Lemma RE_inflate_x1628 : is_ecall 87420515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1628 : decode_any 87420515 = Some (Branch BC_LTU 11 19 92, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x162c *)
Lemma RF_inflate_x162c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x162c)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x162c : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x162c : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1630 *)
Lemma RF_inflate_x1630 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1630)%Z)) : word) = Some 624659. Proof. vm_refl. Qed.
Lemma RE_inflate_x1630 : is_ecall 624659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1630 : decode_any 624659 = Some (OpImm ALU_ADD 16 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1634 *)
Lemma RF_inflate_x1634 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1634)%Z)) : word) = Some 624787. Proof. vm_refl. Qed.
Lemma RE_inflate_x1634 : is_ecall 624787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1634 : decode_any 624787 = Some (OpImm ALU_ADD 17 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1638 *)
Lemma RF_inflate_x1638 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1638)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1638 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1638 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x163c *)
Lemma RF_inflate_x163c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x163c)%Z)) : word) = Some 852627. Proof. vm_refl. Qed.
Lemma RE_inflate_x163c : is_ecall 852627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x163c : decode_any 852627 = Some (OpImm ALU_ADD 5 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1640 *)
Lemma RF_inflate_x1640 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1640)%Z)) : word) = Some 1510346467. Proof. vm_refl. Qed.
Lemma RE_inflate_x1640 : is_ecall 1510346467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1640 : decode_any 1510346467 = Some (Branch BC_EQ 12 0 3516, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1644 *)
Lemma RF_inflate_x1644 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1644)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1644 : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1644 : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1648 *)
Lemma RF_inflate_x1648 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1648)%Z)) : word) = Some 2098963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1648 : is_ecall 2098963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1648 : decode_any 2098963 = Some (OpImm ALU_ADD 14 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x164c *)
Lemma RF_inflate_x164c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x164c)%Z)) : word) = Some 15070307. Proof. vm_refl. Qed.
Lemma RE_inflate_x164c : is_ecall 15070307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x164c : decode_any 15070307 = Some (Branch BC_GEU 11 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1650 *)
Lemma RF_inflate_x1650 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1650)%Z)) : word) = Some 520097903. Proof. vm_refl. Qed.
Lemma RE_inflate_x1650 : is_ecall 520097903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1650 : decode_any 520097903 = Some (Jal 0 4592, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1654 *)
Lemma RF_inflate_x1654 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1654)%Z)) : word) = Some 558739. Proof. vm_refl. Qed.
Lemma RE_inflate_x1654 : is_ecall 558739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1654 : decode_any 558739 = Some (OpImm ALU_ADD 13 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1658 *)
Lemma RF_inflate_x1658 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1658)%Z)) : word) = Some 1214227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1658 : is_ecall 1214227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1658 : decode_any 1214227 = Some (OpImm ALU_ADD 14 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x165c *)
Lemma RF_inflate_x165c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x165c)%Z)) : word) = Some 180867. Proof. vm_refl. Qed.
Lemma RE_inflate_x165c : is_ecall 180867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x165c : decode_any 180867 = Some (Load SZ1 false 5 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1660 *)
Lemma RF_inflate_x1660 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1660)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1660 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1660 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1664 *)
Lemma RF_inflate_x1664 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1664)%Z)) : word) = Some 8947859. Proof. vm_refl. Qed.
Lemma RE_inflate_x1664 : is_ecall 8947859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1664 : decode_any 8947859 = Some (OpImm ALU_ADD 17 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1668 *)
Lemma RF_inflate_x1668 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1668)%Z)) : word) = Some 25166611. Proof. vm_refl. Qed.
Lemma RE_inflate_x1668 : is_ecall 25166611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1668 : decode_any 25166611 = Some (OpImm ALU_ADD 6 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x166c *)
Lemma RF_inflate_x166c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x166c)%Z)) : word) = Some 13800115. Proof. vm_refl. Qed.
Lemma RE_inflate_x166c : is_ecall 13800115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x166c : decode_any 13800115 = Some (Op ALU_SLL 5 5 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1670 *)
Lemma RF_inflate_x1670 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1670)%Z)) : word) = Some 26381491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1670 : is_ecall 26381491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1670 : decode_any 26381491 = Some (Op ALU_ADD 25 5 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1674 *)
Lemma RF_inflate_x1674 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1674)%Z)) : word) = Some 8914971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1674 : is_ecall 8914971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1674 : decode_any 8914971 = Some (OpImm32 16 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1678 *)
Lemma RF_inflate_x1678 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1678)%Z)) : word) = Some 459411. Proof. vm_refl. Qed.
Lemma RE_inflate_x1678 : is_ecall 459411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1678 : decode_any 459411 = Some (OpImm ALU_ADD 5 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x167c *)
Lemma RF_inflate_x167c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x167c)%Z)) : word) = Some 4234601187. Proof. vm_refl. Qed.
Lemma RE_inflate_x167c : is_ecall 4234601187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x167c : decode_any 4234601187 = Some (Branch BC_LTU 13 6 8132, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1680 *)
Lemma RF_inflate_x1680 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1680)%Z)) : word) = Some 16777327. Proof. vm_refl. Qed.
Lemma RE_inflate_x1680 : is_ecall 16777327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1680 : decode_any 16777327 = Some (Jal 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1684 *)
Lemma RF_inflate_x1684 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1684)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x1684 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1684 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1688 *)
Lemma RF_inflate_x1688 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1688)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1688 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1688 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x168c *)
Lemma RF_inflate_x168c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x168c)%Z)) : word) = Some 624659. Proof. vm_refl. Qed.
Lemma RE_inflate_x168c : is_ecall 624659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x168c : decode_any 624659 = Some (OpImm ALU_ADD 16 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1690 *)
Lemma RF_inflate_x1690 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1690)%Z)) : word) = Some 4716435. Proof. vm_refl. Qed.
Lemma RE_inflate_x1690 : is_ecall 4716435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1690 : decode_any 4716435 = Some (OpImm ALU_AND 15 15 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1694 *)
Lemma RF_inflate_x1694 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1694)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1694 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1694 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1698 *)
Lemma RF_inflate_x1698 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1698)%Z)) : word) = Some 1879543011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1698 : is_ecall 1879543011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1698 : decode_any 1879543011 = Some (Branch BC_EQ 15 0 3864, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x169c *)
Lemma RF_inflate_x169c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x169c)%Z)) : word) = Some 50620291. Proof. vm_refl. Qed.
Lemma RE_inflate_x169c : is_ecall 50620291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x169c : decode_any 50620291 = Some (Load SZ4 false 15 8 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16a0 *)
Lemma RF_inflate_x16a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16a0)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x16a0 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16a0 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16a4 *)
Lemma RF_inflate_x16a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16a4)%Z)) : word) = Some 1895599843. Proof. vm_refl. Qed.
Lemma RE_inflate_x16a4 : is_ecall 1895599843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16a4 : decode_any 1895599843 = Some (Branch BC_EQ 25 15 3868, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16a8 *)
Lemma RF_inflate_x16a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16a8)%Z)) : word) = Some 4294891415. Proof. vm_refl. Qed.
Lemma RE_inflate_x16a8 : is_ecall 4294891415 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16a8 : decode_any 4294891415 = Some (Auipc 15 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16ac *)
Lemma RF_inflate_x16ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16ac)%Z)) : word) = Some 4010248083. Proof. vm_refl. Qed.
Lemma RE_inflate_x16ac : is_ecall 4010248083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16ac : decode_any 4010248083 = Some (OpImm ALU_ADD 15 15 3824, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16b0 *)
Lemma RF_inflate_x16b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16b0)%Z)) : word) = Some 49723427. Proof. vm_refl. Qed.
Lemma RE_inflate_x16b0 : is_ecall 49723427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16b0 : decode_any 49723427 = Some (Store SZ8 13 15 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16b4 *)
Lemma RF_inflate_x16b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16b4)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x16b4 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16b4 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16b8 *)
Lemma RF_inflate_x16b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16b8)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x16b8 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16b8 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16bc *)
Lemma RF_inflate_x16bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16bc)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x16bc : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16bc : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16c0 *)
Lemma RF_inflate_x16c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16c0)%Z)) : word) = Some 526739. Proof. vm_refl. Qed.
Lemma RE_inflate_x16c0 : is_ecall 526739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16c0 : decode_any 526739 = Some (OpImm ALU_ADD 19 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16c4 *)
Lemma RF_inflate_x16c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16c4)%Z)) : word) = Some 2866798703. Proof. vm_refl. Qed.
Lemma RE_inflate_x16c4 : is_ecall 2866798703 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16c4 : decode_any 2866798703 = Some (Jal 0 2091692, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16c8 *)
Lemma RF_inflate_x16c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16c8)%Z)) : word) = Some 4294891031. Proof. vm_refl. Qed.
Lemma RE_inflate_x16c8 : is_ecall 4294891031 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16c8 : decode_any 4294891031 = Some (Auipc 12 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16cc *)
Lemma RF_inflate_x16cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16cc)%Z)) : word) = Some 359007763. Proof. vm_refl. Qed.
Lemma RE_inflate_x16cc : is_ecall 359007763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16cc : decode_any 359007763 = Some (OpImm ALU_ADD 12 12 342, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16d0 *)
Lemma RF_inflate_x16d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16d0)%Z)) : word) = Some 46577699. Proof. vm_refl. Qed.
Lemma RE_inflate_x16d0 : is_ecall 46577699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16d0 : decode_any 46577699 = Some (Store SZ8 13 12 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16d4 *)
Lemma RF_inflate_x16d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16d4)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x16d4 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16d4 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16d8 *)
Lemma RF_inflate_x16d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16d8)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x16d8 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16d8 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16dc *)
Lemma RF_inflate_x16dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16dc)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_x16dc : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16dc : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16e0 *)
Lemma RF_inflate_x16e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16e0)%Z)) : word) = Some 690579. Proof. vm_refl. Qed.
Lemma RE_inflate_x16e0 : is_ecall 690579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16e0 : decode_any 690579 = Some (OpImm ALU_ADD 19 21 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16e4 *)
Lemma RF_inflate_x16e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16e4)%Z)) : word) = Some 117519875. Proof. vm_refl. Qed.
Lemma RE_inflate_x16e4 : is_ecall 117519875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16e4 : decode_any 117519875 = Some (Load SZ8 true 12 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16e8 *)
Lemma RF_inflate_x16e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16e8)%Z)) : word) = Some 79772707. Proof. vm_refl. Qed.
Lemma RE_inflate_x16e8 : is_ecall 79772707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16e8 : decode_any 79772707 = Some (Store SZ8 2 12 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16ec *)
Lemma RF_inflate_x16ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16ec)%Z)) : word) = Some 2824855663. Proof. vm_refl. Qed.
Lemma RE_inflate_x16ec : is_ecall 2824855663 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16ec : decode_any 2824855663 = Some (Jal 0 2091652, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16f0 *)
Lemma RF_inflate_x16f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16f0)%Z)) : word) = Some 1088849587. Proof. vm_refl. Qed.
Lemma RE_inflate_x16f0 : is_ecall 1088849587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16f0 : decode_any 1088849587 = Some (Op ALU_SUB 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16f4 *)
Lemma RF_inflate_x16f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16f4)%Z)) : word) = Some 10847539. Proof. vm_refl. Qed.
Lemma RE_inflate_x16f4 : is_ecall 10847539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16f4 : decode_any 10847539 = Some (Op ALU_ADD 10 11 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16f8 *)
Lemma RF_inflate_x16f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16f8)%Z)) : word) = Some 33986067. Proof. vm_refl. Qed.
Lemma RE_inflate_x16f8 : is_ecall 33986067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16f8 : decode_any 33986067 = Some (ShiftImm ALU_SLL 12 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x16fc *)
Lemma RF_inflate_x16fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x16fc)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_x16fc : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x16fc : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1700 *)
Lemma RF_inflate_x1700 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1700)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x1700 : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1700 : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1704 *)
Lemma RF_inflate_x1704 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1704)%Z)) : word) = Some 2052120815. Proof. vm_refl. Qed.
Lemma RE_inflate_x1704 : is_ecall 2052120815 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1704 : decode_any 2052120815 = Some (Jal 1 61348, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1708 *)
Lemma RF_inflate_x1708 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1708)%Z)) : word) = Some 29632003. Proof. vm_refl. Qed.
Lemma RE_inflate_x1708 : is_ecall 29632003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1708 : decode_any 29632003 = Some (Load SZ4 true 12 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x170c *)
Lemma RF_inflate_x170c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x170c)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x170c : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x170c : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1710 *)
Lemma RF_inflate_x1710 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1710)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1710 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1710 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1714 *)
Lemma RF_inflate_x1714 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1714)%Z)) : word) = Some 537294227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1714 : is_ecall 537294227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1714 : decode_any 537294227 = Some (OpImm ALU_AND 11 12 512, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1718 *)
Lemma RF_inflate_x1718 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1718)%Z)) : word) = Some 33917027. Proof. vm_refl. Qed.
Lemma RE_inflate_x1718 : is_ecall 33917027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1718 : decode_any 33917027 = Some (Branch BC_EQ 11 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x171c *)
Lemma RF_inflate_x171c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x171c)%Z)) : word) = Some 17057155. Proof. vm_refl. Qed.
Lemma RE_inflate_x171c : is_ecall 17057155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x171c : decode_any 17057155 = Some (Load SZ1 false 11 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1720 *)
Lemma RF_inflate_x1720 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1720)%Z)) : word) = Some 4584851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1720 : is_ecall 4584851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1720 : decode_any 4584851 = Some (OpImm ALU_AND 11 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1724 *)
Lemma RF_inflate_x1724 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1724)%Z)) : word) = Some 33915491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1724 : is_ecall 33915491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1724 : decode_any 33915491 = Some (Branch BC_EQ 11 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1728 *)
Lemma RF_inflate_x1728 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1728)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1728 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1728 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x172c *)
Lemma RF_inflate_x172c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x172c)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x172c : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x172c : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1730 *)
Lemma RF_inflate_x1730 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1730)%Z)) : word) = Some 886291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1730 : is_ecall 886291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1730 : decode_any 886291 = Some (OpImm ALU_ADD 12 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1734 *)
Lemma RF_inflate_x1734 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1734)%Z)) : word) = Some 2409595119. Proof. vm_refl. Qed.
Lemma RE_inflate_x1734 : is_ecall 2409595119 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1734 : decode_any 2409595119 = Some (Jal 1 2066680, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1738 *)
Lemma RF_inflate_x1738 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1738)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1738 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1738 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x173c *)
Lemma RF_inflate_x173c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x173c)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x173c : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x173c : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1740 *)
Lemma RF_inflate_x1740 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1740)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1740 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1740 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1744 *)
Lemma RF_inflate_x1744 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1744)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1744 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1744 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1748 *)
Lemma RF_inflate_x1748 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1748)%Z)) : word) = Some 34444691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1748 : is_ecall 34444691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1748 : decode_any 34444691 = Some (ShiftImm ALU_SLL 11 27 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x174c *)
Lemma RF_inflate_x174c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x174c)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_x174c : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x174c : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1750 *)
Lemma RF_inflate_x1750 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1750)%Z)) : word) = Some 27625011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1750 : is_ecall 27625011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1750 : decode_any 27625011 = Some (Op ALU_ADD 12 11 26, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1754 *)
Lemma RF_inflate_x1754 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1754)%Z)) : word) = Some 27685987. Proof. vm_refl. Qed.
Lemma RE_inflate_x1754 : is_ecall 27685987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1754 : decode_any 27685987 = Some (Branch BC_GEU 12 26 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1758 *)
Lemma RF_inflate_x1758 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1758)%Z)) : word) = Some 243273839. Proof. vm_refl. Qed.
Lemma RE_inflate_x1758 : is_ecall 243273839 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1758 : decode_any 243273839 = Some (Jal 0 4328, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x175c *)
Lemma RF_inflate_x175c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x175c)%Z)) : word) = Some 857187. Proof. vm_refl. Qed.
Lemma RE_inflate_x175c : is_ecall 857187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x175c : decode_any 857187 = Some (Branch BC_NE 26 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1760 *)
Lemma RF_inflate_x1760 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1760)%Z)) : word) = Some 234885231. Proof. vm_refl. Qed.
Lemma RE_inflate_x1760 : is_ecall 234885231 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1760 : decode_any 234885231 = Some (Jal 0 4320, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1764 *)
Lemma RF_inflate_x1764 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1764)%Z)) : word) = Some 398435. Proof. vm_refl. Qed.
Lemma RE_inflate_x1764 : is_ecall 398435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1764 : decode_any 398435 = Some (Branch BC_NE 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1768 *)
Lemma RF_inflate_x1768 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1768)%Z)) : word) = Some 226496623. Proof. vm_refl. Qed.
Lemma RE_inflate_x1768 : is_ecall 226496623 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1768 : decode_any 226496623 = Some (Jal 0 4312, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x176c *)
Lemma RF_inflate_x176c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x176c)%Z)) : word) = Some 113517955. Proof. vm_refl. Qed.
Lemma RE_inflate_x176c : is_ecall 113517955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x176c : decode_any 113517955 = Some (Load SZ4 true 11 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1770 *)
Lemma RF_inflate_x1770 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1770)%Z)) : word) = Some 1102810043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1770 : is_ecall 1102810043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1770 : decode_any 1102810043 = Some (Op32 ALU_SUB 23 23 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1774 *)
Lemma RF_inflate_x1774 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1774)%Z)) : word) = Some 1102415675. Proof. vm_refl. Qed.
Lemma RE_inflate_x1774 : is_ecall 1102415675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1774 : decode_any 1102415675 = Some (Op32 ALU_SUB 14 11 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1778 *)
Lemma RF_inflate_x1778 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1778)%Z)) : word) = Some 115615267. Proof. vm_refl. Qed.
Lemma RE_inflate_x1778 : is_ecall 115615267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1778 : decode_any 115615267 = Some (Store SZ4 8 14 108, 4%Z). Proof. vm_refl. Qed.
End FXG.
