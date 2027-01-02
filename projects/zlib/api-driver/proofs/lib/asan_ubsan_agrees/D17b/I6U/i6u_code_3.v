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
   Style i6u (chunk 3 of 5): RF_<n> : fetch_word R_segs (w64 PC) = Some WORD; RE_<n> : is_ecall WORD = ..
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
(* inflate+0x271c *)
Lemma RF_inflate_x271c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x271c)%Z)) : word) = Some 12928563. Proof. vm_refl. Qed.
Lemma RE_inflate_x271c : is_ecall 12928563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x271c : decode_any 12928563 = Some (Op ALU_XOR 12 10 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2720 *)
Lemma RF_inflate_x2720 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2720)%Z)) : word) = Some 1554323. Proof. vm_refl. Qed.
Lemma RE_inflate_x2720 : is_ecall 1554323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2720 : decode_any 1554323 = Some (OpImm ALU_SLTU 15 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2724 *)
Lemma RF_inflate_x2724 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2724)%Z)) : word) = Some 1455635. Proof. vm_refl. Qed.
Lemma RE_inflate_x2724 : is_ecall 1455635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2724 : decode_any 1455635 = Some (OpImm ALU_SLTU 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2728 *)
Lemma RF_inflate_x2728 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2728)%Z)) : word) = Some 13100595. Proof. vm_refl. Qed.
Lemma RE_inflate_x2728 : is_ecall 13100595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2728 : decode_any 13100595 = Some (Op ALU_OR 12 15 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x272c *)
Lemma RF_inflate_x272c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x272c)%Z)) : word) = Some 8787859. Proof. vm_refl. Qed.
Lemma RE_inflate_x272c : is_ecall 8787859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x272c : decode_any 8787859 = Some (ShiftImm ALU_SLL 15 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2730 *)
Lemma RF_inflate_x2730 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2730)%Z)) : word) = Some 16188979. Proof. vm_refl. Qed.
Lemma RE_inflate_x2730 : is_ecall 16188979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2730 : decode_any 16188979 = Some (Op ALU_ADD 12 14 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2734 *)
Lemma RF_inflate_x2734 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2734)%Z)) : word) = Some 16189243. Proof. vm_refl. Qed.
Lemma RE_inflate_x2734 : is_ecall 16189243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2734 : decode_any 16189243 = Some (Op32 ALU_ADD 14 14 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2738 *)
Lemma RF_inflate_x2738 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2738)%Z)) : word) = Some 281482339. Proof. vm_refl. Qed.
Lemma RE_inflate_x2738 : is_ecall 281482339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2738 : decode_any 281482339 = Some (Branch BC_NE 14 12 264, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x273c *)
Lemma RF_inflate_x273c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x273c)%Z)) : word) = Some 75769603. Proof. vm_refl. Qed.
Lemma RE_inflate_x273c : is_ecall 75769603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x273c : decode_any 75769603 = Some (Load SZ4 true 14 8 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2740 *)
Lemma RF_inflate_x2740 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2740)%Z)) : word) = Some 80129059. Proof. vm_refl. Qed.
Lemma RE_inflate_x2740 : is_ecall 80129059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2740 : decode_any 80129059 = Some (Store SZ4 13 12 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2744 *)
Lemma RF_inflate_x2744 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2744)%Z)) : word) = Some 34015331. Proof. vm_refl. Qed.
Lemma RE_inflate_x2744 : is_ecall 34015331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2744 : decode_any 34015331 = Some (Branch BC_EQ 14 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2748 *)
Lemma RF_inflate_x2748 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2748)%Z)) : word) = Some 25605507. Proof. vm_refl. Qed.
Lemma RE_inflate_x2748 : is_ecall 25605507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2748 : decode_any 25605507 = Some (Load SZ8 true 11 13 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x274c *)
Lemma RF_inflate_x274c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x274c)%Z)) : word) = Some 427283. Proof. vm_refl. Qed.
Lemma RE_inflate_x274c : is_ecall 427283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x274c : decode_any 427283 = Some (OpImm ALU_ADD 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2750 *)
Lemma RF_inflate_x2750 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2750)%Z)) : word) = Some 656915. Proof. vm_refl. Qed.
Lemma RE_inflate_x2750 : is_ecall 656915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2750 : decode_any 656915 = Some (OpImm ALU_ADD 12 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2754 *)
Lemma RF_inflate_x2754 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2754)%Z)) : word) = Some 251658479. Proof. vm_refl. Qed.
Lemma RE_inflate_x2754 : is_ecall 251658479 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2754 : decode_any 251658479 = Some (Jal 1 240, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2758 *)
Lemma RF_inflate_x2758 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2758)%Z)) : word) = Some 83965443. Proof. vm_refl. Qed.
Lemma RE_inflate_x2758 : is_ecall 83965443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2758 : decode_any 83965443 = Some (Load SZ8 true 12 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x275c *)
Lemma RF_inflate_x275c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x275c)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x275c : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x275c : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2760 *)
Lemma RF_inflate_x2760 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2760)%Z)) : word) = Some 67436643. Proof. vm_refl. Qed.
Lemma RE_inflate_x2760 : is_ecall 67436643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2760 : decode_any 67436643 = Some (Branch BC_EQ 10 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2764 *)
Lemma RF_inflate_x2764 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2764)%Z)) : word) = Some 1443091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2764 : is_ecall 1443091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2764 : decode_any 1443091 = Some (OpImm ALU_ADD 10 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2768 *)
Lemma RF_inflate_x2768 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2768)%Z)) : word) = Some 10757155. Proof. vm_refl. Qed.
Lemma RE_inflate_x2768 : is_ecall 10757155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2768 : decode_any 10757155 = Some (Store SZ4 8 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x276c *)
Lemma RF_inflate_x276c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x276c)%Z)) : word) = Some 4290774291. Proof. vm_refl. Qed.
Lemma RE_inflate_x276c : is_ecall 4290774291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x276c : decode_any 4290774291 = Some (OpImm ALU_ADD 10 0 4092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2770 *)
Lemma RF_inflate_x2770 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2770)%Z)) : word) = Some 113246319. Proof. vm_refl. Qed.
Lemma RE_inflate_x2770 : is_ecall 113246319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2770 : decode_any 113246319 = Some (Jal 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2774 *)
Lemma RF_inflate_x2774 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2774)%Z)) : word) = Some 117519875. Proof. vm_refl. Qed.
Lemma RE_inflate_x2774 : is_ecall 117519875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2774 : decode_any 117519875 = Some (Load SZ8 true 12 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2778 *)
Lemma RF_inflate_x2778 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2778)%Z)) : word) = Some 92354307. Proof. vm_refl. Qed.
Lemma RE_inflate_x2778 : is_ecall 92354307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2778 : decode_any 92354307 = Some (Load SZ8 true 14 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x277c *)
Lemma RF_inflate_x277c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x277c)%Z)) : word) = Some 46596707. Proof. vm_refl. Qed.
Lemma RE_inflate_x277c : is_ecall 46596707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x277c : decode_any 46596707 = Some (Branch BC_EQ 14 12 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2780 *)
Lemma RF_inflate_x2780 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2780)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflate_x2780 : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2780 : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2784 *)
Lemma RF_inflate_x2784 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2784)%Z)) : word) = Some 4110812699. Proof. vm_refl. Qed.
Lemma RE_inflate_x2784 : is_ecall 4110812699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2784 : decode_any 4110812699 = Some (OpImm32 12 12 3920, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2788 *)
Lemma RF_inflate_x2788 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2788)%Z)) : word) = Some 10906723. Proof. vm_refl. Qed.
Lemma RE_inflate_x2788 : is_ecall 10906723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2788 : decode_any 10906723 = Some (Branch BC_LTU 12 10 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x278c *)
Lemma RF_inflate_x278c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x278c)%Z)) : word) = Some 4195859. Proof. vm_refl. Qed.
Lemma RE_inflate_x278c : is_ecall 4195859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x278c : decode_any 4195859 = Some (OpImm ALU_ADD 12 0 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2790 *)
Lemma RF_inflate_x2790 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2790)%Z)) : word) = Some 4207254755. Proof. vm_refl. Qed.
Lemma RE_inflate_x2790 : is_ecall 4207254755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2790 : decode_any 4207254755 = Some (Branch BC_NE 11 12 8120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2794 *)
Lemma RF_inflate_x2794 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2794)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflate_x2794 : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2794 : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2798 *)
Lemma RF_inflate_x2798 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2798)%Z)) : word) = Some 4107666971. Proof. vm_refl. Qed.
Lemma RE_inflate_x2798 : is_ecall 4107666971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2798 : decode_any 4107666971 = Some (OpImm32 12 12 3917, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x279c *)
Lemma RF_inflate_x279c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x279c)%Z)) : word) = Some 4205213411. Proof. vm_refl. Qed.
Lemma RE_inflate_x279c : is_ecall 4205213411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x279c : decode_any 4205213411 = Some (Branch BC_GEU 12 10 8108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27a0 *)
Lemma RF_inflate_x27a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27a0)%Z)) : word) = Some 75576579. Proof. vm_refl. Qed.
Lemma RE_inflate_x27a0 : is_ecall 75576579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27a0 : decode_any 75576579 = Some (Load SZ8 true 10 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27a4 *)
Lemma RF_inflate_x27a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27a4)%Z)) : word) = Some 24462643. Proof. vm_refl. Qed.
Lemma RE_inflate_x27a4 : is_ecall 24462643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27a4 : decode_any 24462643 = Some (Op ALU_XOR 10 10 23, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27a8 *)
Lemma RF_inflate_x27a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27a8)%Z)) : word) = Some 117519875. Proof. vm_refl. Qed.
Lemma RE_inflate_x27a8 : is_ecall 117519875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27a8 : decode_any 117519875 = Some (Load SZ8 true 12 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27ac *)
Lemma RF_inflate_x27ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27ac)%Z)) : word) = Some 92354179. Proof. vm_refl. Qed.
Lemma RE_inflate_x27ac : is_ecall 92354179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27ac : decode_any 92354179 = Some (Load SZ8 true 13 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27b0 *)
Lemma RF_inflate_x27b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27b0)%Z)) : word) = Some 13026867. Proof. vm_refl. Qed.
Lemma RE_inflate_x27b0 : is_ecall 13026867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27b0 : decode_any 13026867 = Some (Op ALU_XOR 12 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27b4 *)
Lemma RF_inflate_x27b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27b4)%Z)) : word) = Some 4291134867. Proof. vm_refl. Qed.
Lemma RE_inflate_x27b4 : is_ecall 4291134867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27b4 : decode_any 4291134867 = Some (OpImm ALU_ADD 11 11 4092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27b8 *)
Lemma RF_inflate_x27b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27b8)%Z)) : word) = Some 12936499. Proof. vm_refl. Qed.
Lemma RE_inflate_x27b8 : is_ecall 12936499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27b8 : decode_any 12936499 = Some (Op ALU_OR 10 10 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27bc *)
Lemma RF_inflate_x27bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27bc)%Z)) : word) = Some 1422739. Proof. vm_refl. Qed.
Lemma RE_inflate_x27bc : is_ecall 1422739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27bc : decode_any 1422739 = Some (OpImm ALU_SLTU 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27c0 *)
Lemma RF_inflate_x27c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27c0)%Z)) : word) = Some 1389843. Proof. vm_refl. Qed.
Lemma RE_inflate_x27c0 : is_ecall 1389843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27c0 : decode_any 1389843 = Some (OpImm ALU_SLTU 10 10 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27c4 *)
Lemma RF_inflate_x27c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27c4)%Z)) : word) = Some 10872115. Proof. vm_refl. Qed.
Lemma RE_inflate_x27c4 : is_ecall 10872115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27c4 : decode_any 10872115 = Some (Op ALU_OR 10 11 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27c8 *)
Lemma RF_inflate_x27c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27c8)%Z)) : word) = Some 1947027. Proof. vm_refl. Qed.
Lemma RE_inflate_x27c8 : is_ecall 1947027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27c8 : decode_any 1947027 = Some (OpImm ALU_SLTU 11 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27cc *)
Lemma RF_inflate_x27cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27cc)%Z)) : word) = Some 11892019. Proof. vm_refl. Qed.
Lemma RE_inflate_x27cc : is_ecall 11892019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27cc : decode_any 11892019 = Some (Op ALU_AND 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27d0 *)
Lemma RF_inflate_x27d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27d0)%Z)) : word) = Some 328803. Proof. vm_refl. Qed.
Lemma RE_inflate_x27d0 : is_ecall 328803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27d0 : decode_any 328803 = Some (Branch BC_EQ 10 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27d4 *)
Lemma RF_inflate_x27d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27d4)%Z)) : word) = Some 4289727891. Proof. vm_refl. Qed.
Lemma RE_inflate_x27d4 : is_ecall 4289727891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27d4 : decode_any 4289727891 = Some (OpImm ALU_ADD 27 0 4091, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27d8 *)
Lemma RF_inflate_x27d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27d8)%Z)) : word) = Some 886035. Proof. vm_refl. Qed.
Lemma RE_inflate_x27d8 : is_ecall 886035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27d8 : decode_any 886035 = Some (OpImm ALU_ADD 10 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27dc *)
Lemma RF_inflate_x27dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27dc)%Z)) : word) = Some 260124803. Proof. vm_refl. Qed.
Lemma RE_inflate_x27dc : is_ecall 260124803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27dc : decode_any 260124803 = Some (Load SZ8 true 1 2 248, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27e0 *)
Lemma RF_inflate_x27e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27e0)%Z)) : word) = Some 251737091. Proof. vm_refl. Qed.
Lemma RE_inflate_x27e0 : is_ecall 251737091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27e0 : decode_any 251737091 = Some (Load SZ8 true 8 2 240, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27e4 *)
Lemma RF_inflate_x27e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27e4)%Z)) : word) = Some 243348611. Proof. vm_refl. Qed.
Lemma RE_inflate_x27e4 : is_ecall 243348611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27e4 : decode_any 243348611 = Some (Load SZ8 true 9 2 232, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27e8 *)
Lemma RF_inflate_x27e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27e8)%Z)) : word) = Some 234961155. Proof. vm_refl. Qed.
Lemma RE_inflate_x27e8 : is_ecall 234961155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27e8 : decode_any 234961155 = Some (Load SZ8 true 18 2 224, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27ec *)
Lemma RF_inflate_x27ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27ec)%Z)) : word) = Some 226572675. Proof. vm_refl. Qed.
Lemma RE_inflate_x27ec : is_ecall 226572675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27ec : decode_any 226572675 = Some (Load SZ8 true 19 2 216, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27f0 *)
Lemma RF_inflate_x27f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27f0)%Z)) : word) = Some 218184195. Proof. vm_refl. Qed.
Lemma RE_inflate_x27f0 : is_ecall 218184195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27f0 : decode_any 218184195 = Some (Load SZ8 true 20 2 208, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27f4 *)
Lemma RF_inflate_x27f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27f4)%Z)) : word) = Some 209795715. Proof. vm_refl. Qed.
Lemma RE_inflate_x27f4 : is_ecall 209795715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27f4 : decode_any 209795715 = Some (Load SZ8 true 21 2 200, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27f8 *)
Lemma RF_inflate_x27f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27f8)%Z)) : word) = Some 201407235. Proof. vm_refl. Qed.
Lemma RE_inflate_x27f8 : is_ecall 201407235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27f8 : decode_any 201407235 = Some (Load SZ8 true 22 2 192, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x27fc *)
Lemma RF_inflate_x27fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x27fc)%Z)) : word) = Some 193018755. Proof. vm_refl. Qed.
Lemma RE_inflate_x27fc : is_ecall 193018755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x27fc : decode_any 193018755 = Some (Load SZ8 true 23 2 184, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2800 *)
Lemma RF_inflate_x2800 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2800)%Z)) : word) = Some 184630275. Proof. vm_refl. Qed.
Lemma RE_inflate_x2800 : is_ecall 184630275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2800 : decode_any 184630275 = Some (Load SZ8 true 24 2 176, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2804 *)
Lemma RF_inflate_x2804 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2804)%Z)) : word) = Some 176241795. Proof. vm_refl. Qed.
Lemma RE_inflate_x2804 : is_ecall 176241795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2804 : decode_any 176241795 = Some (Load SZ8 true 25 2 168, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2808 *)
Lemma RF_inflate_x2808 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2808)%Z)) : word) = Some 167853315. Proof. vm_refl. Qed.
Lemma RE_inflate_x2808 : is_ecall 167853315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2808 : decode_any 167853315 = Some (Load SZ8 true 26 2 160, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x280c *)
Lemma RF_inflate_x280c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x280c)%Z)) : word) = Some 159464835. Proof. vm_refl. Qed.
Lemma RE_inflate_x280c : is_ecall 159464835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x280c : decode_any 159464835 = Some (Load SZ8 true 27 2 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2810 *)
Lemma RF_inflate_x2810 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2810)%Z)) : word) = Some 268501267. Proof. vm_refl. Qed.
Lemma RE_inflate_x2810 : is_ecall 268501267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2810 : decode_any 268501267 = Some (OpImm ALU_ADD 2 2 256, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2814 *)
Lemma RF_inflate_x2814 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2814)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflate_x2814 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2814 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2818 *)
Lemma RF_inflate_x2818 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2818)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x2818 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2818 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x281c *)
Lemma RF_inflate_x281c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x281c)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x281c : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x281c : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2820 *)
Lemma RF_inflate_x2820 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2820)%Z)) : word) = Some 821651. Proof. vm_refl. Qed.
Lemma RE_inflate_x2820 : is_ecall 821651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2820 : decode_any 821651 = Some (OpImm ALU_ADD 19 25 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2824 *)
Lemma RF_inflate_x2824 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2824)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x2824 : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2824 : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2828 *)
Lemma RF_inflate_x2828 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2828)%Z)) : word) = Some 3709857903. Proof. vm_refl. Qed.
Lemma RE_inflate_x2828 : is_ecall 3709857903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2828 : decode_any 3709857903 = Some (Jal 0 2096592, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x282c *)
Lemma RF_inflate_x282c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x282c)%Z)) : word) = Some 3988627. Proof. vm_refl. Qed.
Lemma RE_inflate_x282c : is_ecall 3988627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x282c : decode_any 3988627 = Some (ShiftImm ALU_SRL 25 25 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2830 *)
Lemma RF_inflate_x2830 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2830)%Z)) : word) = Some 4292446611. Proof. vm_refl. Qed.
Lemma RE_inflate_x2830 : is_ecall 4292446611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2830 : decode_any 4292446611 = Some (OpImm ALU_ADD 19 19 4093, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2834 *)
Lemma RF_inflate_x2834 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2834)%Z)) : word) = Some 3533697135. Proof. vm_refl. Qed.
Lemma RE_inflate_x2834 : is_ecall 3533697135 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2834 : decode_any 3533697135 = Some (Jal 0 2096424, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2838 *)
Lemma RF_inflate_x2838 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2838)%Z)) : word) = Some 1574931. Proof. vm_refl. Qed.
Lemma RE_inflate_x2838 : is_ecall 1574931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2838 : decode_any 1574931 = Some (OpImm ALU_ADD 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x283c *)
Lemma RF_inflate_x283c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x283c)%Z)) : word) = Some 151268899. Proof. vm_refl. Qed.
Lemma RE_inflate_x283c : is_ecall 151268899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x283c : decode_any 151268899 = Some (Store SZ4 8 16 156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2840 *)
Lemma RF_inflate_x2840 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2840)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_inflate_x2840 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2840 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x0 *)
Lemma RF_updatewindow_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x0)%Z)) : word) = Some 4227924243. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x0 : is_ecall 4227924243 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x0 : decode_any 4227924243 = Some (OpImm ALU_ADD 2 2 4032, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x4 *)
Lemma RF_updatewindow_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x4)%Z)) : word) = Some 34683939. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x4 : is_ecall 34683939 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x4 : decode_any 34683939 = Some (Store SZ8 2 1 56, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x8 *)
Lemma RF_updatewindow_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x8)%Z)) : word) = Some 42022947. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x8 : is_ecall 42022947 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x8 : decode_any 42022947 = Some (Store SZ8 2 8 48, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xc *)
Lemma RF_updatewindow_xc : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xc)%Z)) : word) = Some 43070499. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xc : is_ecall 43070499 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xc : decode_any 43070499 = Some (Store SZ8 2 9 40, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x10 *)
Lemma RF_updatewindow_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x10)%Z)) : word) = Some 52506659. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x10 : is_ecall 52506659 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x10 : decode_any 52506659 = Some (Store SZ8 2 18 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x14 *)
Lemma RF_updatewindow_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x14)%Z)) : word) = Some 20003875. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x14 : is_ecall 20003875 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x14 : decode_any 20003875 = Some (Store SZ8 2 19 24, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x18 *)
Lemma RF_updatewindow_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x18)%Z)) : word) = Some 21051427. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x18 : is_ecall 21051427 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x18 : decode_any 21051427 = Some (Store SZ8 2 20 16, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1c *)
Lemma RF_updatewindow_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1c)%Z)) : word) = Some 22098979. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1c : is_ecall 22098979 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1c : decode_any 22098979 = Some (Store SZ8 2 21 8, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x20 *)
Lemma RF_updatewindow_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x20)%Z)) : word) = Some 394387. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x20 : is_ecall 394387 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x20 : decode_any 394387 = Some (OpImm ALU_ADD 9 12 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x24 *)
Lemma RF_updatewindow_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x24)%Z)) : word) = Some 329235. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x24 : is_ecall 329235 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x24 : decode_any 329235 = Some (OpImm ALU_ADD 12 10 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x28 *)
Lemma RF_updatewindow_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x28)%Z)) : word) = Some 7697683. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x28 : is_ecall 7697683 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x28 : decode_any 7697683 = Some (OpImm ALU_AND 10 10 7, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x2c *)
Lemma RF_updatewindow_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x2c)%Z)) : word) = Some 402987619. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x2c : is_ecall 402987619 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x2c : decode_any 402987619 = Some (Branch BC_NE 10 0 404, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x30 *)
Lemma RF_updatewindow_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x30)%Z)) : word) = Some 59128195. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x30 : is_ecall 59128195 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x30 : decode_any 59128195 = Some (Load SZ8 true 19 12 56, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x34 *)
Lemma RF_updatewindow_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x34)%Z)) : word) = Some 403277411. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x34 : is_ecall 403277411 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x34 : decode_any 403277411 = Some (Branch BC_EQ 19 0 396, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x38 *)
Lemma RF_updatewindow_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x38)%Z)) : word) = Some 7992595. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x38 : is_ecall 7992595 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x38 : decode_any 7992595 = Some (OpImm ALU_AND 10 19 7, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x3c *)
Lemma RF_updatewindow_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x3c)%Z)) : word) = Some 402985571. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x3c : is_ecall 402985571 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x3c : decode_any 402985571 = Some (Branch BC_NE 10 0 388, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x40 *)
Lemma RF_updatewindow_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x40)%Z)) : word) = Some 361491. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x40 : is_ecall 361491 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x40 : decode_any 361491 = Some (OpImm ALU_ADD 8 11 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x44 *)
Lemma RF_updatewindow_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x44)%Z)) : word) = Some 92910851. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x44 : is_ecall 92910851 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x44 : decode_any 92910851 = Some (Load SZ8 true 10 19 88, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x48 *)
Lemma RF_updatewindow_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x48)%Z)) : word) = Some 33888355. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x48 : is_ecall 33888355 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x48 : decode_any 33888355 = Some (Branch BC_NE 10 0 48, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x4c *)
Lemma RF_updatewindow_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x4c)%Z)) : word) = Some 71935363. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x4c : is_ecall 71935363 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x4c : decode_any 71935363 = Some (Load SZ4 true 11 19 68, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x50 *)
Lemma RF_updatewindow_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x50)%Z)) : word) = Some 33555731. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x50 : is_ecall 33555731 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x50 : decode_any 33555731 = Some (OpImm ALU_ADD 10 0 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x54 *)
Lemma RF_updatewindow_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x54)%Z)) : word) = Some 379975267. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x54 : is_ecall 379975267 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x54 : decode_any 379975267 = Some (Branch BC_GEU 11 10 364, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x58 *)
Lemma RF_updatewindow_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x58)%Z)) : word) = Some 67516035. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x58 : is_ecall 67516035 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x58 : decode_any 67516035 = Some (Load SZ8 true 13 12 64, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x5c *)
Lemma RF_updatewindow_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x5c)%Z)) : word) = Some 84292867. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x5c : is_ecall 84292867 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x5c : decode_any 84292867 = Some (Load SZ8 true 10 12 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x60 *)
Lemma RF_updatewindow_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x60)%Z)) : word) = Some 1050899. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x60 : is_ecall 1050899 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x60 : decode_any 1050899 = Some (OpImm ALU_ADD 18 0 1, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x64 *)
Lemma RF_updatewindow_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x64)%Z)) : word) = Some 12129723. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x64 : is_ecall 12129723 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x64 : decode_any 12129723 = Some (Op32 ALU_SLL 11 18 11, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x68 *)
Lemma RF_updatewindow_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x68)%Z)) : word) = Some 1050131. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x68 : is_ecall 1050131 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x68 : decode_any 1050131 = Some (OpImm ALU_ADD 12 0 1, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x6c *)
Lemma RF_updatewindow_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x6c)%Z)) : word) = Some 426215. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x6c : is_ecall 426215 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x6c : decode_any 426215 = Some (Jalr 1 13 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x70 *)
Lemma RF_updatewindow_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x70)%Z)) : word) = Some 78232611. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x70 : is_ecall 78232611 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x70 : decode_any 78232611 = Some (Store SZ8 19 10 88, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x74 *)
Lemma RF_updatewindow_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x74)%Z)) : word) = Some 235210339. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x74 : is_ecall 235210339 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x74 : decode_any 235210339 = Some (Branch BC_EQ 10 0 236, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x78 *)
Lemma RF_updatewindow_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x78)%Z)) : word) = Some 76129795. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x78 : is_ecall 76129795 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x78 : decode_any 76129795 = Some (Load SZ4 true 12 19 72, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x7c *)
Lemma RF_updatewindow_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x7c)%Z)) : word) = Some 134614627. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x7c : is_ecall 134614627 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x7c : decode_any 134614627 = Some (Branch BC_EQ 12 0 156, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x80 *)
Lemma RF_updatewindow_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x80)%Z)) : word) = Some 180682339. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x80 : is_ecall 180682339 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x80 : decode_any 180682339 = Some (Branch BC_GEU 9 12 188, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x84 *)
Lemma RF_updatewindow_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x84)%Z)) : word) = Some 84534659. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x84 : is_ecall 84534659 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x84 : decode_any 84534659 = Some (Load SZ4 false 11 19 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x88 *)
Lemma RF_updatewindow_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x88)%Z)) : word) = Some 1085671739. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x88 : is_ecall 1085671739 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x88 : decode_any 1085671739 = Some (Op32 ALU_SUB 18 12 11, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x8c *)
Lemma RF_updatewindow_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x8c)%Z)) : word) = Some 592403. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x8c : is_ecall 592403 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x8c : decode_any 592403 = Some (OpImm ALU_ADD 20 18 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x90 *)
Lemma RF_updatewindow_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x90)%Z)) : word) = Some 10052707. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x90 : is_ecall 10052707 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x90 : decode_any 10052707 = Some (Branch BC_LTU 18 9 8, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x94 *)
Lemma RF_updatewindow_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x94)%Z)) : word) = Some 297491. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x94 : is_ecall 297491 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x94 : decode_any 297491 = Some (OpImm ALU_ADD 20 9 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x98 *)
Lemma RF_updatewindow_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x98)%Z)) : word) = Some 4294264339. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x98 : is_ecall 4294264339 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x98 : decode_any 4294264339 = Some (OpImm ALU_XOR 12 10 4095, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x9c *)
Lemma RF_updatewindow_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x9c)%Z)) : word) = Some 313942627. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x9c : is_ecall 313942627 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x9c : decode_any 313942627 = Some (Branch BC_LTU 12 11 292, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xa0 *)
Lemma RF_updatewindow_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xa0)%Z)) : word) = Some 33854995. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xa0 : is_ecall 33854995 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xa0 : decode_any 33854995 = Some (ShiftImm ALU_SLL 12 9 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xa4 *)
Lemma RF_updatewindow_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xa4)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xa4 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xa4 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xa8 *)
Lemma RF_updatewindow_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xa8)%Z)) : word) = Some 281308259. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xa8 : is_ecall 281308259 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xa8 : decode_any 281308259 = Some (Branch BC_LTU 8 12 280, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xac *)
Lemma RF_updatewindow_xac : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xac)%Z)) : word) = Some 8403635. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xac : is_ecall 8403635 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xac : decode_any 8403635 = Some (Op ALU_SLTU 21 0 8, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xb0 *)
Lemma RF_updatewindow_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xb0)%Z)) : word) = Some 12863155. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xb0 : is_ecall 12863155 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xb0 : decode_any 12863155 = Some (Op ALU_XOR 13 8 12, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xb4 *)
Lemma RF_updatewindow_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xb4)%Z)) : word) = Some 1488531. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xb4 : is_ecall 1488531 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xb4 : decode_any 1488531 = Some (OpImm ALU_SLTU 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xb8 *)
Lemma RF_updatewindow_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xb8)%Z)) : word) = Some 14337715. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xb8 : is_ecall 14337715 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xb8 : decode_any 14337715 = Some (Op ALU_XOR 13 21 13, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xbc *)
Lemma RF_updatewindow_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xbc)%Z)) : word) = Some 268862051. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xbc : is_ecall 268862051 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xbc : decode_any 268862051 = Some (Branch BC_EQ 13 0 260, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xc0 *)
Lemma RF_updatewindow_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xc0)%Z)) : word) = Some 11863347. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xc0 : is_ecall 11863347 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xc0 : decode_any 11863347 = Some (Op ALU_ADD 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xc4 *)
Lemma RF_updatewindow_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xc4)%Z)) : word) = Some 1086588339. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xc4 : is_ecall 1086588339 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xc4 : decode_any 1086588339 = Some (Op ALU_SUB 11 8 12, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xc8 *)
Lemma RF_updatewindow_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xc8)%Z)) : word) = Some 34215443. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xc8 : is_ecall 34215443 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xc8 : decode_any 34215443 = Some (ShiftImm ALU_SLL 12 20 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xcc *)
Lemma RF_updatewindow_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xcc)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xcc : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xcc : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xd0 *)
Lemma RF_updatewindow_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xd0)%Z)) : word) = Some 1498468591. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xd0 : is_ecall 1498468591 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xd0 : decode_any 1498468591 = Some (Jal 1 56724, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xd4 *)
Lemma RF_updatewindow_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xd4)%Z)) : word) = Some 177830499. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xd4 : is_ecall 177830499 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xd4 : decode_any 177830499 = Some (Branch BC_GEU 18 9 180, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xd8 *)
Lemma RF_updatewindow_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xd8)%Z)) : word) = Some 1095009467. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xd8 : is_ecall 1095009467 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xd8 : decode_any 1095009467 = Some (Op32 ALU_SUB 9 9 20, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xdc *)
Lemma RF_updatewindow_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xdc)%Z)) : word) = Some 33854995. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xdc : is_ecall 33854995 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xdc : decode_any 33854995 = Some (ShiftImm ALU_SLL 12 9 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xe0 *)
Lemma RF_updatewindow_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xe0)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xe0 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xe0 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xe4 *)
Lemma RF_updatewindow_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xe4)%Z)) : word) = Some 214199907. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xe4 : is_ecall 214199907 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xe4 : decode_any 214199907 = Some (Branch BC_LTU 8 12 220, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xe8 *)
Lemma RF_updatewindow_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xe8)%Z)) : word) = Some 12862771. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xe8 : is_ecall 12862771 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xe8 : decode_any 12862771 = Some (Op ALU_XOR 10 8 12, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xec *)
Lemma RF_updatewindow_xec : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xec)%Z)) : word) = Some 1389843. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xec : is_ecall 1389843 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xec : decode_any 1389843 = Some (OpImm ALU_SLTU 10 10 1, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xf0 *)
Lemma RF_updatewindow_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xf0)%Z)) : word) = Some 11191603. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xf0 : is_ecall 11191603 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xf0 : decode_any 11191603 = Some (Op ALU_XOR 10 21 10, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xf4 *)
Lemma RF_updatewindow_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xf4)%Z)) : word) = Some 201655907. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xf4 : is_ecall 201655907 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xf4 : decode_any 201655907 = Some (Branch BC_EQ 10 0 204, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xf8 *)
Lemma RF_updatewindow_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xf8)%Z)) : word) = Some 92910851. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xf8 : is_ecall 92910851 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xf8 : decode_any 92910851 = Some (Load SZ8 true 10 19 88, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0xfc *)
Lemma RF_updatewindow_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0xfc)%Z)) : word) = Some 1086588339. Proof. vm_refl. Qed.
Lemma RE_updatewindow_xfc : is_ecall 1086588339 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_xfc : decode_any 1086588339 = Some (Op ALU_SUB 11 8 12, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x100 *)
Lemma RF_updatewindow_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x100)%Z)) : word) = Some 1448136943. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x100 : is_ecall 1448136943 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x100 : decode_any 1448136943 = Some (Jal 1 56676, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x104 *)
Lemma RF_updatewindow_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x104)%Z)) : word) = Some 2323. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x104 : is_ecall 2323 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x104 : decode_any 2323 = Some (OpImm ALU_ADD 18 0 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x108 *)
Lemma RF_updatewindow_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x108)%Z)) : word) = Some 76129539. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x108 : is_ecall 76129539 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x108 : decode_any 76129539 = Some (Load SZ4 true 10 19 72, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x10c *)
Lemma RF_updatewindow_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x10c)%Z)) : word) = Some 78226979. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x10c : is_ecall 78226979 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x10c : decode_any 78226979 = Some (Store SZ4 19 10 76, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x110 *)
Lemma RF_updatewindow_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x110)%Z)) : word) = Some 77178915. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x110 : is_ecall 77178915 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x110 : decode_any 77178915 = Some (Store SZ4 19 9 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x114 *)
Lemma RF_updatewindow_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x114)%Z)) : word) = Some 79691887. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x114 : is_ecall 79691887 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x114 : decode_any 79691887 = Some (Jal 0 76, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x118 *)
Lemma RF_updatewindow_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x118)%Z)) : word) = Some 71935363. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x118 : is_ecall 71935363 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x118 : decode_any 71935363 = Some (Load SZ4 true 11 19 68, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x11c *)
Lemma RF_updatewindow_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x11c)%Z)) : word) = Some 32507411. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x11c : is_ecall 32507411 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x11c : decode_any 32507411 = Some (OpImm ALU_ADD 12 0 31, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x120 *)
Lemma RF_updatewindow_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x120)%Z)) : word) = Some 179724387. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x120 : is_ecall 179724387 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x120 : decode_any 179724387 = Some (Branch BC_LTU 12 11 160, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x124 *)
Lemma RF_updatewindow_x124 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x124)%Z)) : word) = Some 1050131. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x124 : is_ecall 1050131 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x124 : decode_any 1050131 = Some (OpImm ALU_ADD 12 0 1, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x128 *)
Lemma RF_updatewindow_x128 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x128)%Z)) : word) = Some 11933243. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x128 : is_ecall 11933243 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x128 : decode_any 11933243 = Some (Op32 ALU_SLL 12 12 11, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x12c *)
Lemma RF_updatewindow_x12c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x12c)%Z)) : word) = Some 80323619. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x12c : is_ecall 80323619 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x12c : decode_any 80323619 = Some (Store SZ4 19 12 72, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x130 *)
Lemma RF_updatewindow_x130 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x130)%Z)) : word) = Some 67741219. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x130 : is_ecall 67741219 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x130 : decode_any 67741219 = Some (Store SZ4 19 0 76, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x134 *)
Lemma RF_updatewindow_x134 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x134)%Z)) : word) = Some 67741731. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x134 : is_ecall 67741731 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x134 : decode_any 67741731 = Some (Store SZ4 19 0 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x138 *)
Lemma RF_updatewindow_x138 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x138)%Z)) : word) = Some 4106544867. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x138 : is_ecall 4106544867 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x138 : decode_any 4106544867 = Some (Branch BC_LTU 9 12 8012, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x13c *)
Lemma RF_updatewindow_x13c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x13c)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x13c : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x13c : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x140 *)
Lemma RF_updatewindow_x140 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x140)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x140 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x140 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x144 *)
Lemma RF_updatewindow_x144 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x144)%Z)) : word) = Some 109477475. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x144 : is_ecall 109477475 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x144 : decode_any 109477475 = Some (Branch BC_GEU 12 8 124, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x148 *)
Lemma RF_updatewindow_x148 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x148)%Z)) : word) = Some 1086588339. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x148 : is_ecall 1086588339 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x148 : decode_any 1086588339 = Some (Op ALU_SUB 11 8 12, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x14c *)
Lemma RF_updatewindow_x14c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x14c)%Z)) : word) = Some 1368445167. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x14c : is_ecall 1368445167 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x14c : decode_any 1368445167 = Some (Jal 1 56600, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x150 *)
Lemma RF_updatewindow_x150 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x150)%Z)) : word) = Some 2323. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x150 : is_ecall 2323 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x150 : decode_any 2323 = Some (OpImm ALU_ADD 18 0 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x154 *)
Lemma RF_updatewindow_x154 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x154)%Z)) : word) = Some 76129539. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x154 : is_ecall 76129539 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x154 : decode_any 76129539 = Some (Load SZ4 true 10 19 72, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x158 *)
Lemma RF_updatewindow_x158 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x158)%Z)) : word) = Some 78226979. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x158 : is_ecall 78226979 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x158 : decode_any 78226979 = Some (Store SZ4 19 10 76, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x15c *)
Lemma RF_updatewindow_x15c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x15c)%Z)) : word) = Some 67741731. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x15c : is_ecall 67741731 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x15c : decode_any 67741731 = Some (Store SZ4 19 0 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x160 *)
Lemma RF_updatewindow_x160 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x160)%Z)) : word) = Some 591123. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x160 : is_ecall 591123 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x160 : decode_any 591123 = Some (OpImm ALU_ADD 10 18 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x164 *)
Lemma RF_updatewindow_x164 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x164)%Z)) : word) = Some 58798211. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x164 : is_ecall 58798211 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x164 : decode_any 58798211 = Some (Load SZ8 true 1 2 56, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x168 *)
Lemma RF_updatewindow_x168 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x168)%Z)) : word) = Some 50410499. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x168 : is_ecall 50410499 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x168 : decode_any 50410499 = Some (Load SZ8 true 8 2 48, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x16c *)
Lemma RF_updatewindow_x16c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x16c)%Z)) : word) = Some 42022019. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x16c : is_ecall 42022019 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x16c : decode_any 42022019 = Some (Load SZ8 true 9 2 40, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x170 *)
Lemma RF_updatewindow_x170 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x170)%Z)) : word) = Some 33634563. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x170 : is_ecall 33634563 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x170 : decode_any 33634563 = Some (Load SZ8 true 18 2 32, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x174 *)
Lemma RF_updatewindow_x174 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x174)%Z)) : word) = Some 25246083. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x174 : is_ecall 25246083 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x174 : decode_any 25246083 = Some (Load SZ8 true 19 2 24, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x178 *)
Lemma RF_updatewindow_x178 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x178)%Z)) : word) = Some 16857603. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x178 : is_ecall 16857603 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x178 : decode_any 16857603 = Some (Load SZ8 true 20 2 16, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x17c *)
Lemma RF_updatewindow_x17c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x17c)%Z)) : word) = Some 8469123. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x17c : is_ecall 8469123 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x17c : decode_any 8469123 = Some (Load SZ8 true 21 2 8, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x180 *)
Lemma RF_updatewindow_x180 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x180)%Z)) : word) = Some 67174675. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x180 : is_ecall 67174675 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x180 : decode_any 67174675 = Some (OpImm ALU_ADD 2 2 64, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x184 *)
Lemma RF_updatewindow_x184 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x184)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x184 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x184 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x188 *)
Lemma RF_updatewindow_x188 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x188)%Z)) : word) = Some 84518275. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x188 : is_ecall 84518275 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x188 : decode_any 84518275 = Some (Load SZ4 true 11 19 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x18c *)
Lemma RF_updatewindow_x18c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x18c)%Z)) : word) = Some 76129795. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x18c : is_ecall 76129795 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x18c : decode_any 76129795 = Some (Load SZ4 true 12 19 72, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x190 *)
Lemma RF_updatewindow_x190 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x190)%Z)) : word) = Some 80323843. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x190 : is_ecall 80323843 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x190 : decode_any 80323843 = Some (Load SZ4 true 10 19 76, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x194 *)
Lemma RF_updatewindow_x194 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x194)%Z)) : word) = Some 21333435. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x194 : is_ecall 21333435 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x194 : decode_any 21333435 = Some (Op32 ALU_ADD 11 11 20, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x198 *)
Lemma RF_updatewindow_x198 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x198)%Z)) : word) = Some 12961459. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x198 : is_ecall 12961459 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x198 : decode_any 12961459 = Some (Op ALU_XOR 13 11 12, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x19c *)
Lemma RF_updatewindow_x19c : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x19c)%Z)) : word) = Some 1488531. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x19c : is_ecall 1488531 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x19c : decode_any 1488531 = Some (OpImm ALU_SLTU 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1a0 *)
Lemma RF_updatewindow_x1a0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1a0)%Z)) : word) = Some 4294346387. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1a0 : is_ecall 4294346387 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1a0 : decode_any 4294346387 = Some (OpImm ALU_ADD 13 13 4095, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1a4 *)
Lemma RF_updatewindow_x1a4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1a4)%Z)) : word) = Some 11990451. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1a4 : is_ecall 11990451 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1a4 : decode_any 11990451 = Some (Op ALU_AND 11 13 11, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1a8 *)
Lemma RF_updatewindow_x1a8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1a8)%Z)) : word) = Some 79276067. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1a8 : is_ecall 79276067 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1a8 : decode_any 79276067 = Some (Store SZ4 19 11 80, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1ac *)
Lemma RF_updatewindow_x1ac : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1ac)%Z)) : word) = Some 2323. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1ac : is_ecall 2323 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1ac : decode_any 2323 = Some (OpImm ALU_ADD 18 0 0, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1b0 *)
Lemma RF_updatewindow_x1b0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1b0)%Z)) : word) = Some 4207245539. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1b0 : is_ecall 4207245539 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1b0 : decode_any 4207245539 = Some (Branch BC_GEU 10 12 8112, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1b4 *)
Lemma RF_updatewindow_x1b4 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1b4)%Z)) : word) = Some 21300531. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1b4 : is_ecall 21300531 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1b4 : decode_any 21300531 = Some (Op ALU_ADD 10 10 20, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1b8 *)
Lemma RF_updatewindow_x1b8 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1b8)%Z)) : word) = Some 78226979. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1b8 : is_ecall 78226979 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1b8 : decode_any 78226979 = Some (Store SZ4 19 10 76, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1bc *)
Lemma RF_updatewindow_x1bc : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1bc)%Z)) : word) = Some 4200591471. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1bc : is_ecall 4200591471 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1bc : decode_any 4200591471 = Some (Jal 0 2097060, 4%Z). Proof. vm_refl. Qed.
(* updatewindow+0x1c0 *)
Lemma RF_updatewindow_x1c0 : fetch_word R_segs ((symaddr ((SymR2U.s_updatewindow + 0x1c0)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_updatewindow_x1c0 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_updatewindow_x1c0 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x0 *)
Lemma RF_inflateEnd_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x0)%Z)) : word) = Some 329235. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x0 : is_ecall 329235 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x0 : decode_any 329235 = Some (OpImm ALU_ADD 12 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x4 *)
Lemma RF_inflateEnd_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x4)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x4 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x4 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x8 *)
Lemma RF_inflateEnd_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x8)%Z)) : word) = Some 33950307. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x8 : is_ecall 33950307 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x8 : decode_any 33950307 = Some (Branch BC_EQ 12 0 52, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0xc *)
Lemma RF_inflateEnd_xc : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0xc)%Z)) : word) = Some 7763347. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_xc : is_ecall 7763347 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_xc : decode_any 7763347 = Some (OpImm ALU_AND 11 12 7, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x10 *)
Lemma RF_inflateEnd_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x10)%Z)) : word) = Some 134585443. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x10 : is_ecall 134585443 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x10 : decode_any 134585443 = Some (Branch BC_NE 11 0 152, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x14 *)
Lemma RF_inflateEnd_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x14)%Z)) : word) = Some 67515779. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x14 : is_ecall 67515779 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x14 : decode_any 67515779 = Some (Load SZ8 true 11 12 64, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x18 *)
Lemma RF_inflateEnd_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x18)%Z)) : word) = Some 33915491. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x18 : is_ecall 33915491 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x18 : decode_any 33915491 = Some (Branch BC_EQ 11 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x1c *)
Lemma RF_inflateEnd_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x1c)%Z)) : word) = Some 75904643. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x1c : is_ecall 75904643 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x1c : decode_any 75904643 = Some (Load SZ8 true 13 12 72, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x20 *)
Lemma RF_inflateEnd_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x20)%Z)) : word) = Some 429667. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x20 : is_ecall 429667 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x20 : decode_any 429667 = Some (Branch BC_EQ 13 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x24 *)
Lemma RF_inflateEnd_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x24)%Z)) : word) = Some 59127171. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x24 : is_ecall 59127171 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x24 : decode_any 59127171 = Some (Load SZ8 true 11 12 56, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x28 *)
Lemma RF_inflateEnd_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x28)%Z)) : word) = Some 363107. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x28 : is_ecall 363107 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x28 : decode_any 363107 = Some (Branch BC_EQ 11 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x2c *)
Lemma RF_inflateEnd_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x2c)%Z)) : word) = Some 7730963. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x2c : is_ecall 7730963 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x2c : decode_any 7730963 = Some (OpImm ALU_AND 14 11 7, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x30 *)
Lemma RF_inflateEnd_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x30)%Z)) : word) = Some 101129315. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x30 : is_ecall 101129315 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x30 : decode_any 101129315 = Some (Branch BC_NE 14 0 120, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x34 *)
Lemma RF_inflateEnd_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x34)%Z)) : word) = Some 374531. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x34 : is_ecall 374531 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x34 : decode_any 374531 = Some (Load SZ8 true 14 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x38 *)
Lemma RF_inflateEnd_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x38)%Z)) : word) = Some 13042787. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x38 : is_ecall 13042787 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x38 : decode_any 13042787 = Some (Branch BC_EQ 14 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x3c *)
Lemma RF_inflateEnd_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x3c)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x3c : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x3c : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x40 *)
Lemma RF_inflateEnd_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x40)%Z)) : word) = Some 8759043. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x40 : is_ecall 8759043 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x40 : decode_any 8759043 = Some (Load SZ4 true 14 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x44 *)
Lemma RF_inflateEnd_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x44)%Z)) : word) = Some 4294952887. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x44 : is_ecall 4294952887 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x44 : decode_any 4294952887 = Some (Lui 15 1048572, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x48 *)
Lemma RF_inflateEnd_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x48)%Z)) : word) = Some 214402963. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x48 : is_ecall 214402963 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x48 : decode_any 214402963 = Some (OpImm ALU_ADD 15 15 204, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x4c *)
Lemma RF_inflateEnd_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x4c)%Z)) : word) = Some 16189243. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x4c : is_ecall 16189243 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x4c : decode_any 16189243 = Some (Op32 ALU_ADD 14 14 15, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x50 *)
Lemma RF_inflateEnd_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x50)%Z)) : word) = Some 32507795. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x50 : is_ecall 32507795 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x50 : decode_any 32507795 = Some (OpImm ALU_ADD 15 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x54 *)
Lemma RF_inflateEnd_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x54)%Z)) : word) = Some 4276610275. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x54 : is_ecall 4276610275 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x54 : decode_any 4276610275 = Some (Branch BC_LTU 15 14 8168, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x58 *)
Lemma RF_inflateEnd_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x58)%Z)) : word) = Some 4278255891. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x58 : is_ecall 4278255891 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x58 : decode_any 4278255891 = Some (OpImm ALU_ADD 2 2 4080, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x5c *)
Lemma RF_inflateEnd_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x5c)%Z)) : word) = Some 1127459. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x5c : is_ecall 1127459 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x5c : decode_any 1127459 = Some (Store SZ8 2 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x60 *)
Lemma RF_inflateEnd_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x60)%Z)) : word) = Some 8466467. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x60 : is_ecall 8466467 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x60 : decode_any 8466467 = Some (Store SZ8 2 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x64 *)
Lemma RF_inflateEnd_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x64)%Z)) : word) = Some 92648835. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x64 : is_ecall 92648835 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x64 : decode_any 92648835 = Some (Load SZ8 true 11 11 88, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x68 *)
Lemma RF_inflateEnd_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x68)%Z)) : word) = Some 363107. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x68 : is_ecall 363107 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x68 : decode_any 363107 = Some (Branch BC_EQ 11 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x6c *)
Lemma RF_inflateEnd_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x6c)%Z)) : word) = Some 84292867. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x6c : is_ecall 84292867 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x6c : decode_any 84292867 = Some (Load SZ8 true 10 12 80, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x70 *)
Lemma RF_inflateEnd_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x70)%Z)) : word) = Some 394259. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x70 : is_ecall 394259 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x70 : decode_any 394259 = Some (OpImm ALU_ADD 8 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x74 *)
Lemma RF_inflateEnd_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x74)%Z)) : word) = Some 426215. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x74 : is_ecall 426215 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x74 : decode_any 426215 = Some (Jalr 1 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x78 *)
Lemma RF_inflateEnd_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x78)%Z)) : word) = Some 263699. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x78 : is_ecall 263699 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x78 : decode_any 263699 = Some (OpImm ALU_ADD 12 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x7c *)
Lemma RF_inflateEnd_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x7c)%Z)) : word) = Some 59127171. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x7c : is_ecall 59127171 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x7c : decode_any 59127171 = Some (Load SZ8 true 11 12 56, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x80 *)
Lemma RF_inflateEnd_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x80)%Z)) : word) = Some 75904643. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x80 : is_ecall 75904643 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x80 : decode_any 75904643 = Some (Load SZ8 true 13 12 72, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x84 *)
Lemma RF_inflateEnd_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x84)%Z)) : word) = Some 84292867. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x84 : is_ecall 84292867 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x84 : decode_any 84292867 = Some (Load SZ8 true 10 12 80, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x88 *)
Lemma RF_inflateEnd_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x88)%Z)) : word) = Some 394259. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x88 : is_ecall 394259 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x88 : decode_any 394259 = Some (OpImm ALU_ADD 8 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x8c *)
Lemma RF_inflateEnd_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x8c)%Z)) : word) = Some 426215. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x8c : is_ecall 426215 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x8c : decode_any 426215 = Some (Jalr 1 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x90 *)
Lemma RF_inflateEnd_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x90)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x90 : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x90 : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x94 *)
Lemma RF_inflateEnd_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x94)%Z)) : word) = Some 33831971. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x94 : is_ecall 33831971 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x94 : decode_any 33831971 = Some (Store SZ8 8 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x98 *)
Lemma RF_inflateEnd_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x98)%Z)) : word) = Some 8466563. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x98 : is_ecall 8466563 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x98 : decode_any 8466563 = Some (Load SZ8 true 1 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0x9c *)
Lemma RF_inflateEnd_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0x9c)%Z)) : word) = Some 78851. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_x9c : is_ecall 78851 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_x9c : decode_any 78851 = Some (Load SZ8 true 8 2 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0xa0 *)
Lemma RF_inflateEnd_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0xa0)%Z)) : word) = Some 16843027. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_xa0 : is_ecall 16843027 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_xa0 : decode_any 16843027 = Some (OpImm ALU_ADD 2 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0xa4 *)
Lemma RF_inflateEnd_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0xa4)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_xa4 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_xa4 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflateEnd+0xa8 *)
Lemma RF_inflateEnd_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflateEnd + 0xa8)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_inflateEnd_xa8 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_inflateEnd_xa8 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x0 *)
Lemma RF_inflate_table_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x0)%Z)) : word) = Some 4076929299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x0 : is_ecall 4076929299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x0 : decode_any 4076929299 = Some (OpImm ALU_ADD 2 2 3888, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4 *)
Lemma RF_inflate_table_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4)%Z)) : word) = Some 202454051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4 : is_ecall 202454051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4 : decode_any 202454051 = Some (Store SZ8 2 1 200, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8 *)
Lemma RF_inflate_table_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8)%Z)) : word) = Some 209793059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8 : is_ecall 209793059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8 : decode_any 209793059 = Some (Store SZ8 2 8 192, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc *)
Lemma RF_inflate_table_xc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xc)%Z)) : word) = Some 177290275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc : is_ecall 177290275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc : decode_any 177290275 = Some (Store SZ8 2 9 184, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x10 *)
Lemma RF_inflate_table_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x10)%Z)) : word) = Some 186726435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x10 : is_ecall 186726435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x10 : decode_any 186726435 = Some (Store SZ8 2 18 176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x14 *)
Lemma RF_inflate_table_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x14)%Z)) : word) = Some 187773987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x14 : is_ecall 187773987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x14 : decode_any 187773987 = Some (Store SZ8 2 19 168, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x18 *)
Lemma RF_inflate_table_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x18)%Z)) : word) = Some 188821539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x18 : is_ecall 188821539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x18 : decode_any 188821539 = Some (Store SZ8 2 20 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c *)
Lemma RF_inflate_table_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1c)%Z)) : word) = Some 156318755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c : is_ecall 156318755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c : decode_any 156318755 = Some (Store SZ8 2 21 152, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x20 *)
Lemma RF_inflate_table_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x20)%Z)) : word) = Some 157366307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x20 : is_ecall 157366307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x20 : decode_any 157366307 = Some (Store SZ8 2 22 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x24 *)
Lemma RF_inflate_table_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x24)%Z)) : word) = Some 158413859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x24 : is_ecall 158413859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x24 : decode_any 158413859 = Some (Store SZ8 2 23 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x28 *)
Lemma RF_inflate_table_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x28)%Z)) : word) = Some 159461411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x28 : is_ecall 159461411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x28 : decode_any 159461411 = Some (Store SZ8 2 24 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c *)
Lemma RF_inflate_table_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2c)%Z)) : word) = Some 126958627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c : is_ecall 126958627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c : decode_any 126958627 = Some (Store SZ8 2 25 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x30 *)
Lemma RF_inflate_table_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x30)%Z)) : word) = Some 128006179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x30 : is_ecall 128006179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x30 : decode_any 128006179 = Some (Store SZ8 2 26 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x34 *)
Lemma RF_inflate_table_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x34)%Z)) : word) = Some 129053731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x34 : is_ecall 129053731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x34 : decode_any 129053731 = Some (Store SZ8 2 27 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x38 *)
Lemma RF_inflate_table_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x38)%Z)) : word) = Some 67187747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x38 : is_ecall 67187747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x38 : decode_any 67187747 = Some (Store SZ8 2 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c *)
Lemma RF_inflate_table_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3c)%Z)) : word) = Some 67188771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c : is_ecall 67188771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c : decode_any 67188771 = Some (Store SZ8 2 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x40 *)
Lemma RF_inflate_table_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x40)%Z)) : word) = Some 67189795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x40 : is_ecall 67189795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x40 : decode_any 67189795 = Some (Store SZ8 2 0 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x44 *)
Lemma RF_inflate_table_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x44)%Z)) : word) = Some 100741155. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x44 : is_ecall 100741155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x44 : decode_any 100741155 = Some (Store SZ8 2 0 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x48 *)
Lemma RF_inflate_table_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x48)%Z)) : word) = Some 101056611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x48 : is_ecall 101056611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x48 : decode_any 101056611 = Some (Branch BC_EQ 12 0 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c *)
Lemma RF_inflate_table_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4c)%Z)) : word) = Some 168134371. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c : is_ecall 168134371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c : decode_any 168134371 = Some (Branch BC_EQ 11 0 2220, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x50 *)
Lemma RF_inflate_table_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x50)%Z)) : word) = Some 2067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x50 : is_ecall 2067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x50 : decode_any 2067 = Some (OpImm ALU_ADD 16 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x54 *)
Lemma RF_inflate_table_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x54)%Z)) : word) = Some 75565203. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x54 : is_ecall 75565203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x54 : decode_any 75565203 = Some (OpImm ALU_ADD 17 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x58 *)
Lemma RF_inflate_table_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x58)%Z)) : word) = Some 1438355. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x58 : is_ecall 1438355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x58 : decode_any 1438355 = Some (OpImm ALU_AND 5 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c *)
Lemma RF_inflate_table_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5c)%Z)) : word) = Some 4294296339. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c : is_ecall 4294296339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c : decode_any 4294296339 = Some (OpImm ALU_XOR 6 11 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x60 *)
Lemma RF_inflate_table_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x60)%Z)) : word) = Some 33955347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x60 : is_ecall 33955347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x60 : decode_any 33955347 = Some (ShiftImm ALU_SLL 28 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x64 *)
Lemma RF_inflate_table_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x64)%Z)) : word) = Some 4294493075. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x64 : is_ecall 4294493075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x64 : decode_any 4294493075 = Some (OpImm ALU_XOR 7 17 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x68 *)
Lemma RF_inflate_table_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x68)%Z)) : word) = Some 33447443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x68 : is_ecall 33447443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x68 : decode_any 33447443 = Some (ShiftImm ALU_SRL 28 28 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c *)
Lemma RF_inflate_table_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6c)%Z)) : word) = Some 16780947. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c : is_ecall 16780947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c : decode_any 16780947 = Some (OpImm ALU_ADD 29 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x70 *)
Lemma RF_inflate_table_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x70)%Z)) : word) = Some 364307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x70 : is_ecall 364307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x70 : decode_any 364307 = Some (OpImm ALU_ADD 30 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x74 *)
Lemma RF_inflate_table_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x74)%Z)) : word) = Some 151216867. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x74 : is_ecall 151216867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x74 : decode_any 151216867 = Some (Branch BC_LTU 6 16 2180, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x78 *)
Lemma RF_inflate_table_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x78)%Z)) : word) = Some 134385891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x78 : is_ecall 134385891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x78 : decode_any 134385891 = Some (Branch BC_NE 5 0 2176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7c *)
Lemma RF_inflate_table_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7c)%Z)) : word) = Some 1007491. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7c : is_ecall 1007491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7c : decode_any 1007491 = Some (Load SZ2 false 31 30 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x80 *)
Lemma RF_inflate_table_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x80)%Z)) : word) = Some 134147299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x80 : is_ecall 134147299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x80 : decode_any 134147299 = Some (Branch BC_LTU 29 31 2168, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x84 *)
Lemma RF_inflate_table_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x84)%Z)) : word) = Some 2072467. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x84 : is_ecall 2072467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x84 : decode_any 2072467 = Some (ShiftImm ALU_SLL 31 31 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x88 *)
Lemma RF_inflate_table_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x88)%Z)) : word) = Some 133425379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x88 : is_ecall 133425379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x88 : decode_any 133425379 = Some (Branch BC_LTU 7 31 2160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8c *)
Lemma RF_inflate_table_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8c)%Z)) : word) = Some 33066931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8c : is_ecall 33066931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8c : decode_any 33066931 = Some (Op ALU_ADD 31 17 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x90 *)
Lemma RF_inflate_table_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x90)%Z)) : word) = Some 1020931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x90 : is_ecall 1020931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x90 : decode_any 1020931 = Some (Load SZ2 true 8 31 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x94 *)
Lemma RF_inflate_table_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x94)%Z)) : word) = Some 2623507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x94 : is_ecall 2623507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x94 : decode_any 2623507 = Some (OpImm ALU_ADD 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x98 *)
Lemma RF_inflate_table_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x98)%Z)) : word) = Some 1311763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x98 : is_ecall 1311763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x98 : decode_any 1311763 = Some (OpImm ALU_ADD 8 8 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x9c *)
Lemma RF_inflate_table_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x9c)%Z)) : word) = Some 9408547. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x9c : is_ecall 9408547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x9c : decode_any 9408547 = Some (Store SZ2 31 8 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xa0 *)
Lemma RF_inflate_table_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xa0)%Z)) : word) = Some 3084051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xa0 : is_ecall 3084051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xa0 : decode_any 3084051 = Some (OpImm ALU_ADD 30 30 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xa4 *)
Lemma RF_inflate_table_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xa4)%Z)) : word) = Some 4245559523. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xa4 : is_ecall 4245559523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xa4 : decode_any 4245559523 = Some (Branch BC_NE 28 16 8144, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xa8 *)
Lemma RF_inflate_table_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xa8)%Z)) : word) = Some 67569891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xa8 : is_ecall 67569891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xa8 : decode_any 67569891 = Some (Branch BC_EQ 14 0 2128, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xac *)
Lemma RF_inflate_table_xac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xac)%Z)) : word) = Some 3635219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xac : is_ecall 3635219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xac : decode_any 3635219 = Some (OpImm ALU_AND 16 14 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xb0 *)
Lemma RF_inflate_table_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xb0)%Z)) : word) = Some 67638499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xb0 : is_ecall 67638499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xb0 : decode_any 67638499 = Some (Branch BC_NE 16 0 2120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xb4 *)
Lemma RF_inflate_table_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xb4)%Z)) : word) = Some 107041667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xb4 : is_ecall 107041667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xb4 : decode_any 107041667 = Some (Load SZ2 false 7 2 102, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xb8 *)
Lemma RF_inflate_table_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xb8)%Z)) : word) = Some 469123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xb8 : is_ecall 469123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xb8 : decode_any 469123 = Some (Load SZ4 true 17 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xbc *)
Lemma RF_inflate_table_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xbc)%Z)) : word) = Some 231011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xbc : is_ecall 231011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xbc : decode_any 231011 = Some (Branch BC_EQ 7 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc0 *)
Lemma RF_inflate_table_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xc0)%Z)) : word) = Some 15729299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc0 : is_ecall 15729299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc0 : decode_any 15729299 = Some (OpImm ALU_ADD 5 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc4 *)
Lemma RF_inflate_table_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xc4)%Z)) : word) = Some 218103919. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc4 : is_ecall 218103919 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc4 : decode_any 218103919 = Some (Jal 0 208, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xc8 *)
Lemma RF_inflate_table_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xc8)%Z)) : word) = Some 104945667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xc8 : is_ecall 104945667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xc8 : decode_any 104945667 = Some (Load SZ2 false 16 2 100, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xcc *)
Lemma RF_inflate_table_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xcc)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xcc : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xcc : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xd0 *)
Lemma RF_inflate_table_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xd0)%Z)) : word) = Some 14680723. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xd0 : is_ecall 14680723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xd0 : decode_any 14680723 = Some (OpImm ALU_ADD 5 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xd4 *)
Lemma RF_inflate_table_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xd4)%Z)) : word) = Some 201326703. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xd4 : is_ecall 201326703 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xd4 : decode_any 201326703 = Some (Jal 0 192, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xd8 *)
Lemma RF_inflate_table_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xd8)%Z)) : word) = Some 102848515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xd8 : is_ecall 102848515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xd8 : decode_any 102848515 = Some (Load SZ2 false 16 2 98, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xdc *)
Lemma RF_inflate_table_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xdc)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xdc : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xdc : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xe0 *)
Lemma RF_inflate_table_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xe0)%Z)) : word) = Some 13632147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xe0 : is_ecall 13632147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xe0 : decode_any 13632147 = Some (OpImm ALU_ADD 5 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xe4 *)
Lemma RF_inflate_table_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xe4)%Z)) : word) = Some 184549487. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xe4 : is_ecall 184549487 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xe4 : decode_any 184549487 = Some (Jal 0 176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xe8 *)
Lemma RF_inflate_table_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xe8)%Z)) : word) = Some 100751363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xe8 : is_ecall 100751363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xe8 : decode_any 100751363 = Some (Load SZ2 false 16 2 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xec *)
Lemma RF_inflate_table_xec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xec)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xec : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xec : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xf0 *)
Lemma RF_inflate_table_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xf0)%Z)) : word) = Some 12583571. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xf0 : is_ecall 12583571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xf0 : decode_any 12583571 = Some (OpImm ALU_ADD 5 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xf4 *)
Lemma RF_inflate_table_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xf4)%Z)) : word) = Some 167772271. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xf4 : is_ecall 167772271 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xf4 : decode_any 167772271 = Some (Jal 0 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xf8 *)
Lemma RF_inflate_table_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xf8)%Z)) : word) = Some 98654211. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xf8 : is_ecall 98654211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xf8 : decode_any 98654211 = Some (Load SZ2 false 16 2 94, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0xfc *)
Lemma RF_inflate_table_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0xfc)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_xfc : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_xfc : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x100 *)
Lemma RF_inflate_table_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x100)%Z)) : word) = Some 11534995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x100 : is_ecall 11534995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x100 : decode_any 11534995 = Some (OpImm ALU_ADD 5 0 11, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x104 *)
Lemma RF_inflate_table_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x104)%Z)) : word) = Some 150995055. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x104 : is_ecall 150995055 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x104 : decode_any 150995055 = Some (Jal 0 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x108 *)
Lemma RF_inflate_table_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x108)%Z)) : word) = Some 96557059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x108 : is_ecall 96557059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x108 : decode_any 96557059 = Some (Load SZ2 false 16 2 92, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x10c *)
Lemma RF_inflate_table_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x10c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x10c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x10c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x110 *)
Lemma RF_inflate_table_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x110)%Z)) : word) = Some 10486419. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x110 : is_ecall 10486419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x110 : decode_any 10486419 = Some (OpImm ALU_ADD 5 0 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x114 *)
Lemma RF_inflate_table_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x114)%Z)) : word) = Some 134217839. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x114 : is_ecall 134217839 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x114 : decode_any 134217839 = Some (Jal 0 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x118 *)
Lemma RF_inflate_table_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x118)%Z)) : word) = Some 94459907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x118 : is_ecall 94459907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x118 : decode_any 94459907 = Some (Load SZ2 false 16 2 90, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x11c *)
Lemma RF_inflate_table_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x11c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x11c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x11c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x120 *)
Lemma RF_inflate_table_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x120)%Z)) : word) = Some 9437843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x120 : is_ecall 9437843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x120 : decode_any 9437843 = Some (OpImm ALU_ADD 5 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x124 *)
Lemma RF_inflate_table_x124 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x124)%Z)) : word) = Some 117440623. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x124 : is_ecall 117440623 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x124 : decode_any 117440623 = Some (Jal 0 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x128 *)
Lemma RF_inflate_table_x128 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x128)%Z)) : word) = Some 92362755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x128 : is_ecall 92362755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x128 : decode_any 92362755 = Some (Load SZ2 false 16 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x12c *)
Lemma RF_inflate_table_x12c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x12c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x12c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x12c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x130 *)
Lemma RF_inflate_table_x130 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x130)%Z)) : word) = Some 8389267. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x130 : is_ecall 8389267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x130 : decode_any 8389267 = Some (OpImm ALU_ADD 5 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x134 *)
Lemma RF_inflate_table_x134 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x134)%Z)) : word) = Some 100663407. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x134 : is_ecall 100663407 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x134 : decode_any 100663407 = Some (Jal 0 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x138 *)
Lemma RF_inflate_table_x138 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x138)%Z)) : word) = Some 90265603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x138 : is_ecall 90265603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x138 : decode_any 90265603 = Some (Load SZ2 false 16 2 86, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x13c *)
Lemma RF_inflate_table_x13c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x13c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x13c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x13c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x140 *)
Lemma RF_inflate_table_x140 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x140)%Z)) : word) = Some 7340691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x140 : is_ecall 7340691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x140 : decode_any 7340691 = Some (OpImm ALU_ADD 5 0 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x144 *)
Lemma RF_inflate_table_x144 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x144)%Z)) : word) = Some 83886191. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x144 : is_ecall 83886191 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x144 : decode_any 83886191 = Some (Jal 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x148 *)
Lemma RF_inflate_table_x148 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x148)%Z)) : word) = Some 88168451. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x148 : is_ecall 88168451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x148 : decode_any 88168451 = Some (Load SZ2 false 16 2 84, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x14c *)
Lemma RF_inflate_table_x14c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x14c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x14c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x14c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x150 *)
Lemma RF_inflate_table_x150 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x150)%Z)) : word) = Some 6292115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x150 : is_ecall 6292115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x150 : decode_any 6292115 = Some (OpImm ALU_ADD 5 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x154 *)
Lemma RF_inflate_table_x154 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x154)%Z)) : word) = Some 67108975. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x154 : is_ecall 67108975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x154 : decode_any 67108975 = Some (Jal 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x158 *)
Lemma RF_inflate_table_x158 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x158)%Z)) : word) = Some 86071299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x158 : is_ecall 86071299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x158 : decode_any 86071299 = Some (Load SZ2 false 16 2 82, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x15c *)
Lemma RF_inflate_table_x15c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x15c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x15c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x15c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x160 *)
Lemma RF_inflate_table_x160 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x160)%Z)) : word) = Some 5243539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x160 : is_ecall 5243539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x160 : decode_any 5243539 = Some (OpImm ALU_ADD 5 0 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x164 *)
Lemma RF_inflate_table_x164 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x164)%Z)) : word) = Some 50331759. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x164 : is_ecall 50331759 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x164 : decode_any 50331759 = Some (Jal 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x168 *)
Lemma RF_inflate_table_x168 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x168)%Z)) : word) = Some 83974147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x168 : is_ecall 83974147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x168 : decode_any 83974147 = Some (Load SZ2 false 16 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x16c *)
Lemma RF_inflate_table_x16c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x16c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x16c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x16c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x170 *)
Lemma RF_inflate_table_x170 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x170)%Z)) : word) = Some 4194963. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x170 : is_ecall 4194963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x170 : decode_any 4194963 = Some (OpImm ALU_ADD 5 0 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x174 *)
Lemma RF_inflate_table_x174 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x174)%Z)) : word) = Some 33554543. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x174 : is_ecall 33554543 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x174 : decode_any 33554543 = Some (Jal 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x178 *)
Lemma RF_inflate_table_x178 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x178)%Z)) : word) = Some 81876995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x178 : is_ecall 81876995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x178 : decode_any 81876995 = Some (Load SZ2 false 16 2 78, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x17c *)
Lemma RF_inflate_table_x17c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x17c)%Z)) : word) = Some 525923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x17c : is_ecall 525923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x17c : decode_any 525923 = Some (Branch BC_EQ 16 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x180 *)
Lemma RF_inflate_table_x180 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x180)%Z)) : word) = Some 3146387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x180 : is_ecall 3146387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x180 : decode_any 3146387 = Some (OpImm ALU_ADD 5 0 3, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x184 *)
Lemma RF_inflate_table_x184 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x184)%Z)) : word) = Some 16777327. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x184 : is_ecall 16777327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x184 : decode_any 16777327 = Some (Jal 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x188 *)
Lemma RF_inflate_table_x188 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x188)%Z)) : word) = Some 79779843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x188 : is_ecall 79779843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x188 : decode_any 79779843 = Some (Load SZ2 false 16 2 76, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x18c *)
Lemma RF_inflate_table_x18c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x18c)%Z)) : word) = Some 1879574115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x18c : is_ecall 1879574115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x18c : decode_any 1879574115 = Some (Branch BC_EQ 16 0 1804, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x190 *)
Lemma RF_inflate_table_x190 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x190)%Z)) : word) = Some 2097811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x190 : is_ecall 2097811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x190 : decode_any 2097811 = Some (OpImm ALU_ADD 5 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x194 *)
Lemma RF_inflate_table_x194 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x194)%Z)) : word) = Some 5825635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x194 : is_ecall 5825635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x194 : decode_any 5825635 = Some (Branch BC_LTU 17 5 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x198 *)
Lemma RF_inflate_table_x198 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x198)%Z)) : word) = Some 166035. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x198 : is_ecall 166035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x198 : decode_any 166035 = Some (OpImm ALU_ADD 17 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x19c *)
Lemma RF_inflate_table_x19c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x19c)%Z)) : word) = Some 77662227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x19c : is_ecall 77662227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x19c : decode_any 77662227 = Some (OpImm ALU_ADD 16 2 74, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1a0 *)
Lemma RF_inflate_table_x1a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1a0)%Z)) : word) = Some 4294086163. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1a0 : is_ecall 4294086163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1a0 : decode_any 4294086163 = Some (OpImm ALU_ADD 28 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1a4 *)
Lemma RF_inflate_table_x1a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1a4)%Z)) : word) = Some 1049363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1a4 : is_ecall 1049363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1a4 : decode_any 1049363 = Some (OpImm ALU_ADD 6 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1a8 *)
Lemma RF_inflate_table_x1a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1a8)%Z)) : word) = Some 548483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1a8 : is_ecall 548483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1a8 : decode_any 548483 = Some (Load SZ2 false 29 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1ac *)
Lemma RF_inflate_table_x1ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1ac)%Z)) : word) = Some 957539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1ac : is_ecall 957539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1ac : decode_any 957539 = Some (Branch BC_NE 29 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1b0 *)
Lemma RF_inflate_table_x1b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1b0)%Z)) : word) = Some 1245979. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1b0 : is_ecall 1245979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1b0 : decode_any 1245979 = Some (OpImm32 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1b4 *)
Lemma RF_inflate_table_x1b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1b4)%Z)) : word) = Some 4294839827. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1b4 : is_ecall 4294839827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1b4 : decode_any 4294839827 = Some (OpImm ALU_ADD 28 28 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1b8 *)
Lemma RF_inflate_table_x1b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1b8)%Z)) : word) = Some 2623507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1b8 : is_ecall 2623507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1b8 : decode_any 2623507 = Some (OpImm ALU_ADD 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1bc *)
Lemma RF_inflate_table_x1bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1bc)%Z)) : word) = Some 4262336227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1bc : is_ecall 4262336227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1bc : decode_any 4262336227 = Some (Branch BC_NE 28 0 8172, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c0 *)
Lemma RF_inflate_table_x1c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1c0)%Z)) : word) = Some 164627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c0 : is_ecall 164627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c0 : decode_any 164627 = Some (OpImm ALU_ADD 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c4 *)
Lemma RF_inflate_table_x1c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1c4)%Z)) : word) = Some 77684227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c4 : is_ecall 77684227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c4 : decode_any 77684227 = Some (Load SZ2 false 28 2 74, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1c8 *)
Lemma RF_inflate_table_x1c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1c8)%Z)) : word) = Some 1052307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1c8 : is_ecall 1052307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1c8 : decode_any 1052307 = Some (OpImm ALU_ADD 29 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1cc *)
Lemma RF_inflate_table_x1cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1cc)%Z)) : word) = Some 18048099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1cc : is_ecall 18048099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1cc : decode_any 18048099 = Some (Branch BC_LTU 6 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1d0 *)
Lemma RF_inflate_table_x1d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1d0)%Z)) : word) = Some 198803. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1d0 : is_ecall 198803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1d0 : decode_any 198803 = Some (OpImm ALU_ADD 17 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1d4 *)
Lemma RF_inflate_table_x1d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1d4)%Z)) : word) = Some 2101011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1d4 : is_ecall 2101011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1d4 : decode_any 2101011 = Some (OpImm ALU_ADD 30 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1d8 *)
Lemma RF_inflate_table_x1d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1d8)%Z)) : word) = Some 4293920787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1d8 : is_ecall 4293920787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1d8 : decode_any 4293920787 = Some (OpImm ALU_ADD 16 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1dc *)
Lemma RF_inflate_table_x1dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1dc)%Z)) : word) = Some 1741647459. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1dc : is_ecall 1741647459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1dc : decode_any 1741647459 = Some (Branch BC_LTU 30 28 1660, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1e0 *)
Lemma RF_inflate_table_x1e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1e0)%Z)) : word) = Some 1104089011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1e0 : is_ecall 1104089011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1e0 : decode_any 1104089011 = Some (Op ALU_SUB 31 30 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1e4 *)
Lemma RF_inflate_table_x1e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1e4)%Z)) : word) = Some 32497435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1e4 : is_ecall 32497435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1e4 : decode_any 32497435 = Some (ShiftImm32 ALU_SRL 30 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1e8 *)
Lemma RF_inflate_table_x1e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1e8)%Z)) : word) = Some 1880037475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1e8 : is_ecall 1880037475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1e8 : decode_any 1880037475 = Some (Branch BC_NE 30 0 1808, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1ec *)
Lemma RF_inflate_table_x1ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1ec)%Z)) : word) = Some 79781635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1ec : is_ecall 79781635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1ec : decode_any 79781635 = Some (Load SZ2 false 30 2 76, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1f0 *)
Lemma RF_inflate_table_x1f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1f0)%Z)) : word) = Some 2072467. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1f0 : is_ecall 2072467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1f0 : decode_any 2072467 = Some (ShiftImm ALU_SLL 31 31 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1f4 *)
Lemma RF_inflate_table_x1f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1f4)%Z)) : word) = Some 1106215987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1f4 : is_ecall 1106215987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1f4 : decode_any 1106215987 = Some (Op ALU_SUB 8 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1f8 *)
Lemma RF_inflate_table_x1f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1f8)%Z)) : word) = Some 1711554659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1f8 : is_ecall 1711554659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1f8 : decode_any 1711554659 = Some (Branch BC_LT 8 0 1632, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x1fc *)
Lemma RF_inflate_table_x1fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x1fc)%Z)) : word) = Some 81878915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x1fc : is_ecall 81878915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x1fc : decode_any 81878915 = Some (Load SZ2 false 31 2 78, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x200 *)
Lemma RF_inflate_table_x200 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x200)%Z)) : word) = Some 1315859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x200 : is_ecall 1315859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x200 : decode_any 1315859 = Some (ShiftImm ALU_SLL 8 8 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x204 *)
Lemma RF_inflate_table_x204 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x204)%Z)) : word) = Some 1106511027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x204 : is_ecall 1106511027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x204 : decode_any 1106511027 = Some (Op ALU_SUB 9 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x208 *)
Lemma RF_inflate_table_x208 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x208)%Z)) : word) = Some 1678035043. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x208 : is_ecall 1678035043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x208 : decode_any 1678035043 = Some (Branch BC_LT 9 0 1616, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x20c *)
Lemma RF_inflate_table_x20c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x20c)%Z)) : word) = Some 83973123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x20c : is_ecall 83973123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x20c : decode_any 83973123 = Some (Load SZ2 false 8 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x210 *)
Lemma RF_inflate_table_x210 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x210)%Z)) : word) = Some 1348755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x210 : is_ecall 1348755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x210 : decode_any 1348755 = Some (ShiftImm ALU_SLL 9 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x214 *)
Lemma RF_inflate_table_x214 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x214)%Z)) : word) = Some 1082427699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x214 : is_ecall 1082427699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x214 : decode_any 1082427699 = Some (Op ALU_SUB 18 9 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x218 *)
Lemma RF_inflate_table_x218 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x218)%Z)) : word) = Some 1678327907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x218 : is_ecall 1678327907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x218 : decode_any 1678327907 = Some (Branch BC_LT 18 0 1600, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x21c *)
Lemma RF_inflate_table_x21c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x21c)%Z)) : word) = Some 86070403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x21c : is_ecall 86070403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x21c : decode_any 86070403 = Some (Load SZ2 false 9 2 82, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x220 *)
Lemma RF_inflate_table_x220 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x220)%Z)) : word) = Some 1644819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x220 : is_ecall 1644819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x220 : decode_any 1644819 = Some (ShiftImm ALU_SLL 18 18 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x224 *)
Lemma RF_inflate_table_x224 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x224)%Z)) : word) = Some 1083771315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x224 : is_ecall 1083771315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x224 : decode_any 1083771315 = Some (Op ALU_SUB 19 18 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x228 *)
Lemma RF_inflate_table_x228 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x228)%Z)) : word) = Some 1644808291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x228 : is_ecall 1644808291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x228 : decode_any 1644808291 = Some (Branch BC_LT 19 0 1584, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x22c *)
Lemma RF_inflate_table_x22c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x22c)%Z)) : word) = Some 88168707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x22c : is_ecall 88168707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x22c : decode_any 88168707 = Some (Load SZ2 false 18 2 84, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x230 *)
Lemma RF_inflate_table_x230 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x230)%Z)) : word) = Some 1677715. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x230 : is_ecall 1677715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x230 : decode_any 1677715 = Some (ShiftImm ALU_SLL 19 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x234 *)
Lemma RF_inflate_table_x234 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x234)%Z)) : word) = Some 1093241395. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x234 : is_ecall 1093241395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x234 : decode_any 1093241395 = Some (Op ALU_SUB 20 19 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x238 *)
Lemma RF_inflate_table_x238 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x238)%Z)) : word) = Some 1644839011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x238 : is_ecall 1644839011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x238 : decode_any 1644839011 = Some (Branch BC_LT 20 0 1568, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x23c *)
Lemma RF_inflate_table_x23c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x23c)%Z)) : word) = Some 90265987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x23c : is_ecall 90265987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x23c : decode_any 90265987 = Some (Load SZ2 false 19 2 86, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x240 *)
Lemma RF_inflate_table_x240 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x240)%Z)) : word) = Some 1710611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x240 : is_ecall 1710611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x240 : decode_any 1710611 = Some (ShiftImm ALU_SLL 20 20 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x244 *)
Lemma RF_inflate_table_x244 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x244)%Z)) : word) = Some 1094322867. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x244 : is_ecall 1094322867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x244 : decode_any 1094322867 = Some (Op ALU_SUB 21 20 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x248 *)
Lemma RF_inflate_table_x248 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x248)%Z)) : word) = Some 1611319395. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x248 : is_ecall 1611319395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x248 : decode_any 1611319395 = Some (Branch BC_LT 21 0 1552, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x24c *)
Lemma RF_inflate_table_x24c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x24c)%Z)) : word) = Some 92363267. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x24c : is_ecall 92363267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x24c : decode_any 92363267 = Some (Load SZ2 false 20 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x250 *)
Lemma RF_inflate_table_x250 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x250)%Z)) : word) = Some 1743507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x250 : is_ecall 1743507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x250 : decode_any 1743507 = Some (ShiftImm ALU_SLL 21 21 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x254 *)
Lemma RF_inflate_table_x254 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x254)%Z)) : word) = Some 1095404339. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x254 : is_ecall 1095404339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x254 : decode_any 1095404339 = Some (Op ALU_SUB 22 21 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x258 *)
Lemma RF_inflate_table_x258 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x258)%Z)) : word) = Some 1611350115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x258 : is_ecall 1611350115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x258 : decode_any 1611350115 = Some (Branch BC_LT 22 0 1536, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x25c *)
Lemma RF_inflate_table_x25c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x25c)%Z)) : word) = Some 94460547. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x25c : is_ecall 94460547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x25c : decode_any 94460547 = Some (Load SZ2 false 21 2 90, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x260 *)
Lemma RF_inflate_table_x260 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x260)%Z)) : word) = Some 1776403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x260 : is_ecall 1776403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x260 : decode_any 1776403 = Some (ShiftImm ALU_SLL 22 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x264 *)
Lemma RF_inflate_table_x264 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x264)%Z)) : word) = Some 1096485819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x264 : is_ecall 1096485819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x264 : decode_any 1096485819 = Some (Op32 ALU_SUB 23 22 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x268 *)
Lemma RF_inflate_table_x268 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x268)%Z)) : word) = Some 1577830499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x268 : is_ecall 1577830499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x268 : decode_any 1577830499 = Some (Branch BC_LT 23 0 1520, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x26c *)
Lemma RF_inflate_table_x26c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x26c)%Z)) : word) = Some 96557827. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x26c : is_ecall 96557827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x26c : decode_any 96557827 = Some (Load SZ2 false 22 2 92, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x270 *)
Lemma RF_inflate_table_x270 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x270)%Z)) : word) = Some 1809299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x270 : is_ecall 1809299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x270 : decode_any 1809299 = Some (ShiftImm ALU_SLL 23 23 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x274 *)
Lemma RF_inflate_table_x274 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x274)%Z)) : word) = Some 1097567291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x274 : is_ecall 1097567291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x274 : decode_any 1097567291 = Some (Op32 ALU_SUB 24 23 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x278 *)
Lemma RF_inflate_table_x278 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x278)%Z)) : word) = Some 1577861219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x278 : is_ecall 1577861219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x278 : decode_any 1577861219 = Some (Branch BC_LT 24 0 1504, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x27c *)
Lemma RF_inflate_table_x27c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x27c)%Z)) : word) = Some 98655107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x27c : is_ecall 98655107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x27c : decode_any 98655107 = Some (Load SZ2 false 23 2 94, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x280 *)
Lemma RF_inflate_table_x280 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x280)%Z)) : word) = Some 1842195. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x280 : is_ecall 1842195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x280 : decode_any 1842195 = Some (ShiftImm ALU_SLL 24 24 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x284 *)
Lemma RF_inflate_table_x284 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x284)%Z)) : word) = Some 1098648763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x284 : is_ecall 1098648763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x284 : decode_any 1098648763 = Some (Op32 ALU_SUB 25 24 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x288 *)
Lemma RF_inflate_table_x288 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x288)%Z)) : word) = Some 1544341603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x288 : is_ecall 1544341603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x288 : decode_any 1544341603 = Some (Branch BC_LT 25 0 1488, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x28c *)
Lemma RF_inflate_table_x28c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x28c)%Z)) : word) = Some 100752387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x28c : is_ecall 100752387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x28c : decode_any 100752387 = Some (Load SZ2 false 24 2 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x290 *)
Lemma RF_inflate_table_x290 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x290)%Z)) : word) = Some 1875091. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x290 : is_ecall 1875091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x290 : decode_any 1875091 = Some (ShiftImm ALU_SLL 25 25 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x294 *)
Lemma RF_inflate_table_x294 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x294)%Z)) : word) = Some 1099730235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x294 : is_ecall 1099730235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x294 : decode_any 1099730235 = Some (Op32 ALU_SUB 26 25 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x298 *)
Lemma RF_inflate_table_x298 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x298)%Z)) : word) = Some 1544372323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x298 : is_ecall 1544372323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x298 : decode_any 1544372323 = Some (Branch BC_LT 26 0 1472, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x29c *)
Lemma RF_inflate_table_x29c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x29c)%Z)) : word) = Some 102849667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x29c : is_ecall 102849667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x29c : decode_any 102849667 = Some (Load SZ2 false 25 2 98, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2a0 *)
Lemma RF_inflate_table_x2a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2a0)%Z)) : word) = Some 1907987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2a0 : is_ecall 1907987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2a0 : decode_any 1907987 = Some (ShiftImm ALU_SLL 26 26 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2a4 *)
Lemma RF_inflate_table_x2a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2a4)%Z)) : word) = Some 1100811707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2a4 : is_ecall 1100811707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2a4 : decode_any 1100811707 = Some (Op32 ALU_SUB 27 26 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2a8 *)
Lemma RF_inflate_table_x2a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2a8)%Z)) : word) = Some 1510852707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2a8 : is_ecall 1510852707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2a8 : decode_any 1510852707 = Some (Branch BC_LT 27 0 1456, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2ac *)
Lemma RF_inflate_table_x2ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2ac)%Z)) : word) = Some 104946947. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2ac : is_ecall 104946947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2ac : decode_any 104946947 = Some (Load SZ2 false 26 2 100, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2b0 *)
Lemma RF_inflate_table_x2b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2b0)%Z)) : word) = Some 1940883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2b0 : is_ecall 1940883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2b0 : decode_any 1940883 = Some (ShiftImm ALU_SLL 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2b4 *)
Lemma RF_inflate_table_x2b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2b4)%Z)) : word) = Some 1101893051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2b4 : is_ecall 1101893051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2b4 : decode_any 1101893051 = Some (Op32 ALU_SUB 27 27 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2b8 *)
Lemma RF_inflate_table_x2b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2b8)%Z)) : word) = Some 1510850659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2b8 : is_ecall 1510850659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2b8 : decode_any 1510850659 = Some (Branch BC_LT 27 0 1440, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2bc *)
Lemma RF_inflate_table_x2bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2bc)%Z)) : word) = Some 1940891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2bc : is_ecall 1940891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2bc : decode_any 1940891 = Some (ShiftImm32 ALU_SLL 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c0 *)
Lemma RF_inflate_table_x2c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2c0)%Z)) : word) = Some 1484647523. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c0 : is_ecall 1484647523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c0 : decode_any 1484647523 = Some (Branch BC_LTU 27 7 1432, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c4 *)
Lemma RF_inflate_table_x2c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2c4)%Z)) : word) = Some 8226915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c4 : is_ecall 8226915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c4 : decode_any 8226915 = Some (Branch BC_EQ 27 7 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2c8 *)
Lemma RF_inflate_table_x2c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2c8)%Z)) : word) = Some 1389459. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2c8 : is_ecall 1389459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2c8 : decode_any 1389459 = Some (OpImm ALU_SLTU 7 10 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2cc *)
Lemma RF_inflate_table_x2cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2cc)%Z)) : word) = Some 30663603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2cc : is_ecall 30663603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2cc : decode_any 30663603 = Some (Op ALU_OR 7 7 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2d0 *)
Lemma RF_inflate_table_x2d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2d0)%Z)) : word) = Some 1476629603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2d0 : is_ecall 1476629603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2d0 : decode_any 1476629603 = Some (Branch BC_NE 7 0 1416, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2d4 *)
Lemma RF_inflate_table_x2d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2d4)%Z)) : word) = Some 4292872211. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2d4 : is_ecall 4292872211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2d4 : decode_any 4292872211 = Some (OpImm ALU_ADD 16 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2d8 *)
Lemma RF_inflate_table_x2d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2d8)%Z)) : word) = Some 42009491. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2d8 : is_ecall 42009491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2d8 : decode_any 42009491 = Some (OpImm ALU_ADD 7 2 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2dc *)
Lemma RF_inflate_table_x2dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2dc)%Z)) : word) = Some 1627623011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2dc : is_ecall 1627623011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2dc : decode_any 1627623011 = Some (Branch BC_EQ 7 16 1564, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2e0 *)
Lemma RF_inflate_table_x2e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2e0)%Z)) : word) = Some 30347059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2e0 : is_ecall 30347059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2e0 : decode_any 30347059 = Some (Op ALU_ADD 30 30 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2e4 *)
Lemma RF_inflate_table_x2e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2e4)%Z)) : word) = Some 32477107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2e4 : is_ecall 32477107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2e4 : decode_any 32477107 = Some (Op ALU_ADD 31 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2e8 *)
Lemma RF_inflate_table_x2e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2e8)%Z)) : word) = Some 33625379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2e8 : is_ecall 33625379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2e8 : decode_any 33625379 = Some (Store SZ2 2 0 42, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2ec *)
Lemma RF_inflate_table_x2ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2ec)%Z)) : word) = Some 62985763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2ec : is_ecall 62985763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2ec : decode_any 62985763 = Some (Store SZ2 2 28 44, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2f0 *)
Lemma RF_inflate_table_x2f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2f0)%Z)) : word) = Some 65083171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2f0 : is_ecall 65083171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2f0 : decode_any 65083171 = Some (Store SZ2 2 30 46, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2f4 *)
Lemma RF_inflate_table_x2f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2f4)%Z)) : word) = Some 66132003. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2f4 : is_ecall 66132003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2f4 : decode_any 66132003 = Some (Store SZ2 2 31 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2f8 *)
Lemma RF_inflate_table_x2f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2f8)%Z)) : word) = Some 32772019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2f8 : is_ecall 32772019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2f8 : decode_any 32772019 = Some (Op ALU_ADD 31 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x2fc *)
Lemma RF_inflate_table_x2fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x2fc)%Z)) : word) = Some 32801971. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x2fc : is_ecall 32801971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x2fc : decode_any 32801971 = Some (Op ALU_ADD 9 9 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x300 *)
Lemma RF_inflate_table_x300 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x300)%Z)) : word) = Some 10029363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x300 : is_ecall 10029363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x300 : decode_any 10029363 = Some (Op ALU_ADD 18 18 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x304 *)
Lemma RF_inflate_table_x304 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x304)%Z)) : word) = Some 19499443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x304 : is_ecall 19499443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x304 : decode_any 19499443 = Some (Op ALU_ADD 19 19 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x308 *)
Lemma RF_inflate_table_x308 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x308)%Z)) : word) = Some 66132259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x308 : is_ecall 66132259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x308 : decode_any 66132259 = Some (Store SZ2 2 31 50, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x30c *)
Lemma RF_inflate_table_x30c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x30c)%Z)) : word) = Some 43063843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x30c : is_ecall 43063843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x30c : decode_any 43063843 = Some (Store SZ2 2 9 52, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x310 *)
Lemma RF_inflate_table_x310 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x310)%Z)) : word) = Some 52501283. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x310 : is_ecall 52501283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x310 : decode_any 52501283 = Some (Store SZ2 2 18 54, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x314 *)
Lemma RF_inflate_table_x314 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x314)%Z)) : word) = Some 53550115. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x314 : is_ecall 53550115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x314 : decode_any 53550115 = Some (Store SZ2 2 19 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x318 *)
Lemma RF_inflate_table_x318 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x318)%Z)) : word) = Some 20580787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x318 : is_ecall 20580787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x318 : decode_any 20580787 = Some (Op ALU_ADD 19 20 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x31c *)
Lemma RF_inflate_table_x31c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x31c)%Z)) : word) = Some 20613811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x31c : is_ecall 20613811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x31c : decode_any 20613811 = Some (Op ALU_ADD 21 21 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x320 *)
Lemma RF_inflate_table_x320 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x320)%Z)) : word) = Some 22743859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x320 : is_ecall 22743859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x320 : decode_any 22743859 = Some (Op ALU_ADD 22 22 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x324 *)
Lemma RF_inflate_table_x324 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x324)%Z)) : word) = Some 23825331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x324 : is_ecall 23825331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x324 : decode_any 23825331 = Some (Op ALU_ADD 23 23 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x328 *)
Lemma RF_inflate_table_x328 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x328)%Z)) : word) = Some 53550371. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x328 : is_ecall 53550371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x328 : decode_any 53550371 = Some (Store SZ2 2 19 58, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x32c *)
Lemma RF_inflate_table_x32c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x32c)%Z)) : word) = Some 55647779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x32c : is_ecall 55647779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x32c : decode_any 55647779 = Some (Store SZ2 2 21 60, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x330 *)
Lemma RF_inflate_table_x330 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x330)%Z)) : word) = Some 56696611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x330 : is_ecall 56696611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x330 : decode_any 56696611 = Some (Store SZ2 2 22 62, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x334 *)
Lemma RF_inflate_table_x334 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x334)%Z)) : word) = Some 91295779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x334 : is_ecall 91295779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x334 : decode_any 91295779 = Some (Store SZ2 2 23 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x338 *)
Lemma RF_inflate_table_x338 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x338)%Z)) : word) = Some 24906675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x338 : is_ecall 24906675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x338 : decode_any 24906675 = Some (Op ALU_ADD 23 24 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x33c *)
Lemma RF_inflate_table_x33c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x33c)%Z)) : word) = Some 24939699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x33c : is_ecall 24939699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x33c : decode_any 24939699 = Some (Op ALU_ADD 25 25 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x340 *)
Lemma RF_inflate_table_x340 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x340)%Z)) : word) = Some 27069747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x340 : is_ecall 27069747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x340 : decode_any 27069747 = Some (Op ALU_ADD 26 26 25, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x344 *)
Lemma RF_inflate_table_x344 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x344)%Z)) : word) = Some 91296035. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x344 : is_ecall 91296035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x344 : decode_any 91296035 = Some (Store SZ2 2 23 66, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x348 *)
Lemma RF_inflate_table_x348 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x348)%Z)) : word) = Some 93393443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x348 : is_ecall 93393443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x348 : decode_any 93393443 = Some (Store SZ2 2 25 68, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x34c *)
Lemma RF_inflate_table_x34c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x34c)%Z)) : word) = Some 94442275. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x34c : is_ecall 94442275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x34c : decode_any 94442275 = Some (Store SZ2 2 26 70, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x350 *)
Lemma RF_inflate_table_x350 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x350)%Z)) : word) = Some 134613603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x350 : is_ecall 134613603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x350 : decode_any 134613603 = Some (Branch BC_EQ 12 0 148, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x354 *)
Lemma RF_inflate_table_x354 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x354)%Z)) : word) = Some 1510310499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x354 : is_ecall 1510310499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x354 : decode_any 1510310499 = Some (Branch BC_EQ 11 0 1444, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x358 *)
Lemma RF_inflate_table_x358 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x358)%Z)) : word) = Some 2067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x358 : is_ecall 2067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x358 : decode_any 2067 = Some (OpImm ALU_ADD 16 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x35c *)
Lemma RF_inflate_table_x35c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x35c)%Z)) : word) = Some 1441299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x35c : is_ecall 1441299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x35c : decode_any 1441299 = Some (OpImm ALU_AND 28 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x360 *)
Lemma RF_inflate_table_x360 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x360)%Z)) : word) = Some 33955731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x360 : is_ecall 33955731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x360 : decode_any 33955731 = Some (ShiftImm ALU_SLL 31 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x364 *)
Lemma RF_inflate_table_x364 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x364)%Z)) : word) = Some 4294297107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x364 : is_ecall 4294297107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x364 : decode_any 4294297107 = Some (OpImm ALU_XOR 12 11 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x368 *)
Lemma RF_inflate_table_x368 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x368)%Z)) : word) = Some 16780947. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x368 : is_ecall 16780947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x368 : decode_any 16780947 = Some (OpImm ALU_ADD 29 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x36c *)
Lemma RF_inflate_table_x36c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x36c)%Z)) : word) = Some 4294168339. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x36c : is_ecall 4294168339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x36c : decode_any 4294168339 = Some (OpImm ALU_XOR 30 7 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x370 *)
Lemma RF_inflate_table_x370 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x370)%Z)) : word) = Some 34594707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x370 : is_ecall 34594707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x370 : decode_any 34594707 = Some (ShiftImm ALU_SRL 31 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x374 *)
Lemma RF_inflate_table_x374 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x374)%Z)) : word) = Some 15742003. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x374 : is_ecall 15742003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x374 : decode_any 15742003 = Some (Op ALU_SLTU 8 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x378 *)
Lemma RF_inflate_table_x378 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x378)%Z)) : word) = Some 12583023. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x378 : is_ecall 12583023 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x378 : decode_any 12583023 = Some (Jal 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x37c *)
Lemma RF_inflate_table_x37c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x37c)%Z)) : word) = Some 1574931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x37c : is_ecall 1574931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x37c : decode_any 1574931 = Some (OpImm ALU_ADD 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x380 *)
Lemma RF_inflate_table_x380 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x380)%Z)) : word) = Some 133694051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x380 : is_ecall 133694051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x380 : decode_any 133694051 = Some (Branch BC_EQ 16 31 100, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x384 *)
Lemma RF_inflate_table_x384 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x384)%Z)) : word) = Some 1578131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x384 : is_ecall 1578131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x384 : decode_any 1578131 = Some (ShiftImm ALU_SLL 9 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x388 *)
Lemma RF_inflate_table_x388 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x388)%Z)) : word) = Some 1452697699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x388 : is_ecall 1452697699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x388 : decode_any 1452697699 = Some (Branch BC_LTU 12 9 1392, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x38c *)
Lemma RF_inflate_table_x38c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x38c)%Z)) : word) = Some 1443763811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x38c : is_ecall 1443763811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x38c : decode_any 1443763811 = Some (Branch BC_NE 28 0 1388, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x390 *)
Lemma RF_inflate_table_x390 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x390)%Z)) : word) = Some 9798835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x390 : is_ecall 9798835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x390 : decode_any 9798835 = Some (Op ALU_ADD 9 11 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x394 *)
Lemma RF_inflate_table_x394 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x394)%Z)) : word) = Some 316547. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x394 : is_ecall 316547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x394 : decode_any 316547 = Some (Load SZ2 false 9 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x398 *)
Lemma RF_inflate_table_x398 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x398)%Z)) : word) = Some 4261708515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x398 : is_ecall 4261708515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x398 : decode_any 4261708515 = Some (Branch BC_EQ 9 0 8164, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x39c *)
Lemma RF_inflate_table_x39c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x39c)%Z)) : word) = Some 1419701859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x39c : is_ecall 1419701859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x39c : decode_any 1419701859 = Some (Branch BC_LTU 29 9 1372, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3a0 *)
Lemma RF_inflate_table_x3a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3a0)%Z)) : word) = Some 1348755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3a0 : is_ecall 1348755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3a0 : decode_any 1348755 = Some (ShiftImm ALU_SLL 9 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3a4 *)
Lemma RF_inflate_table_x3a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3a4)%Z)) : word) = Some 1419733603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3a4 : is_ecall 1419733603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3a4 : decode_any 1419733603 = Some (Branch BC_LTU 30 9 1364, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3a8 *)
Lemma RF_inflate_table_x3a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3a8)%Z)) : word) = Some 9668915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3a8 : is_ecall 9668915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3a8 : decode_any 9668915 = Some (Op ALU_ADD 18 7 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3ac *)
Lemma RF_inflate_table_x3ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3ac)%Z)) : word) = Some 611459. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3ac : is_ecall 611459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3ac : decode_any 611459 = Some (Load SZ2 false 9 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3b0 *)
Lemma RF_inflate_table_x3b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3b0)%Z)) : word) = Some 1345939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3b0 : is_ecall 1345939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3b0 : decode_any 1345939 = Some (OpImm ALU_ADD 19 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3b4 *)
Lemma RF_inflate_table_x3b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3b4)%Z)) : word) = Some 1348755. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3b4 : is_ecall 1348755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3b4 : decode_any 1348755 = Some (ShiftImm ALU_SLL 9 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3b8 *)
Lemma RF_inflate_table_x3b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3b8)%Z)) : word) = Some 9929907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3b8 : is_ecall 9929907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3b8 : decode_any 9929907 = Some (Op ALU_ADD 9 15 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3bc *)
Lemma RF_inflate_table_x3bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3bc)%Z)) : word) = Some 20516899. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3bc : is_ecall 20516899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3bc : decode_any 20516899 = Some (Store SZ2 18 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c0 *)
Lemma RF_inflate_table_x3c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3c0)%Z)) : word) = Some 1391783011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c0 : is_ecall 1391783011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c0 : decode_any 1391783011 = Some (Branch BC_LTU 9 15 1336, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c4 *)
Lemma RF_inflate_table_x3c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3c4)%Z)) : word) = Some 1358099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c4 : is_ecall 1358099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c4 : decode_any 1358099 = Some (OpImm ALU_SLTU 18 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3c8 *)
Lemma RF_inflate_table_x3c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3c8)%Z)) : word) = Some 19155251. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3c8 : is_ecall 19155251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3c8 : decode_any 19155251 = Some (Op ALU_XOR 18 8 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3cc *)
Lemma RF_inflate_table_x3cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3cc)%Z)) : word) = Some 1376323171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3cc : is_ecall 1376323171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3cc : decode_any 1376323171 = Some (Branch BC_EQ 18 0 1324, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3d0 *)
Lemma RF_inflate_table_x3d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3d0)%Z)) : word) = Some 1376224355. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3d0 : is_ecall 1376224355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3d0 : decode_any 1376224355 = Some (Branch BC_EQ 15 0 1320, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3d4 *)
Lemma RF_inflate_table_x3d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3d4)%Z)) : word) = Some 1374483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3d4 : is_ecall 1374483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3d4 : decode_any 1374483 = Some (OpImm ALU_AND 18 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3d8 *)
Lemma RF_inflate_table_x3d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3d8)%Z)) : word) = Some 1376325731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3d8 : is_ecall 1376325731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3d8 : decode_any 1376325731 = Some (Branch BC_NE 18 0 1312, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3dc *)
Lemma RF_inflate_table_x3dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3dc)%Z)) : word) = Some 17076259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3dc : is_ecall 17076259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3dc : decode_any 17076259 = Some (Store SZ2 9 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3e0 *)
Lemma RF_inflate_table_x3e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3e0)%Z)) : word) = Some 4192202863. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3e0 : is_ecall 4192202863 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3e0 : decode_any 4192202863 = Some (Jal 0 2097052, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3e4 *)
Lemma RF_inflate_table_x3e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3e4)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3e4 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3e4 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3e8 *)
Lemma RF_inflate_table_x3e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3e8)%Z)) : word) = Some 80020579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3e8 : is_ecall 80020579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3e8 : decode_any 80020579 = Some (Branch BC_EQ 10 12 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3ec *)
Lemma RF_inflate_table_x3ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3ec)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3ec : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3ec : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3f0 *)
Lemma RF_inflate_table_x3f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3f0)%Z)) : word) = Some 1050131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3f0 : is_ecall 1050131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3f0 : decode_any 1050131 = Some (OpImm ALU_ADD 12 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3f4 *)
Lemma RF_inflate_table_x3f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3f4)%Z)) : word) = Some 12663843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3f4 : is_ecall 12663843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3f4 : decode_any 12663843 = Some (Store SZ8 2 12 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3f8 *)
Lemma RF_inflate_table_x3f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3f8)%Z)) : word) = Some 17108579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3f8 : is_ecall 17108579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3f8 : decode_any 17108579 = Some (Branch BC_EQ 10 16 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x3fc *)
Lemma RF_inflate_table_x3fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x3fc)%Z)) : word) = Some 67444323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x3fc : is_ecall 67444323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x3fc : decode_any 67444323 = Some (Branch BC_NE 10 0 92, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x400 *)
Lemma RF_inflate_table_x400 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x400)%Z)) : word) = Some 79907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x400 : is_ecall 79907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x400 : decode_any 79907 = Some (Store SZ8 2 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x404 *)
Lemma RF_inflate_table_x404 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x404)%Z)) : word) = Some 80931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x404 : is_ecall 80931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x404 : decode_any 80931 = Some (Store SZ8 2 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x408 *)
Lemma RF_inflate_table_x408 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x408)%Z)) : word) = Some 77859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x408 : is_ecall 77859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x408 : decode_any 77859 = Some (Store SZ8 2 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x40c *)
Lemma RF_inflate_table_x40c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x40c)%Z)) : word) = Some 20972435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x40c : is_ecall 20972435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x40c : decode_any 20972435 = Some (OpImm ALU_ADD 7 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x410 *)
Lemma RF_inflate_table_x410 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x410)%Z)) : word) = Some 92274799. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x410 : is_ecall 92274799 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x410 : decode_any 92274799 = Some (Jal 0 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x414 *)
Lemma RF_inflate_table_x414 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x414)%Z)) : word) = Some 269484947. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x414 : is_ecall 269484947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x414 : decode_any 269484947 = Some (OpImm ALU_ADD 7 0 257, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x418 *)
Lemma RF_inflate_table_x418 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x418)%Z)) : word) = Some 4294882839. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x418 : is_ecall 4294882839 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x418 : decode_any 4294882839 = Some (Auipc 12 1048555, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x41c *)
Lemma RF_inflate_table_x41c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x41c)%Z)) : word) = Some 4294883351. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x41c : is_ecall 4294883351 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x41c : decode_any 4294883351 = Some (Auipc 16 1048555, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x420 *)
Lemma RF_inflate_table_x420 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x420)%Z)) : word) = Some 1451623955. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x420 : is_ecall 1451623955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x420 : decode_any 1451623955 = Some (OpImm ALU_ADD 12 12 1384, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x424 *)
Lemma RF_inflate_table_x424 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x424)%Z)) : word) = Some 12660771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x424 : is_ecall 12660771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x424 : decode_any 12660771 = Some (Store SZ8 2 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x428 *)
Lemma RF_inflate_table_x428 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x428)%Z)) : word) = Some 1382549011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x428 : is_ecall 1382549011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x428 : decode_any 1382549011 = Some (OpImm ALU_ADD 12 16 1318, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x42c *)
Lemma RF_inflate_table_x42c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x42c)%Z)) : word) = Some 37748847. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x42c : is_ecall 37748847 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x42c : decode_any 37748847 = Some (Jal 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x430 *)
Lemma RF_inflate_table_x430 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x430)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x430 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x430 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x434 *)
Lemma RF_inflate_table_x434 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x434)%Z)) : word) = Some 4294882839. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x434 : is_ecall 4294882839 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x434 : decode_any 4294882839 = Some (Auipc 12 1048555, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x438 *)
Lemma RF_inflate_table_x438 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x438)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x438 : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x438 : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x43c *)
Lemma RF_inflate_table_x43c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x43c)%Z)) : word) = Some 16858147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x43c : is_ecall 16858147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x43c : decode_any 16858147 = Some (Store SZ8 2 16 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x440 *)
Lemma RF_inflate_table_x440 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x440)%Z)) : word) = Some 4294883351. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x440 : is_ecall 4294883351 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x440 : decode_any 4294883351 = Some (Auipc 16 1048555, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x444 *)
Lemma RF_inflate_table_x444 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x444)%Z)) : word) = Some 1554384403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x444 : is_ecall 1554384403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x444 : decode_any 1554384403 = Some (OpImm ALU_ADD 12 12 1482, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x448 *)
Lemma RF_inflate_table_x448 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x448)%Z)) : word) = Some 12660771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x448 : is_ecall 12660771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x448 : decode_any 12660771 = Some (Store SZ8 2 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x44c *)
Lemma RF_inflate_table_x44c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x44c)%Z)) : word) = Some 1474823699. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x44c : is_ecall 1474823699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x44c : decode_any 1474823699 = Some (OpImm ALU_ADD 12 16 1406, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x450 *)
Lemma RF_inflate_table_x450 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x450)%Z)) : word) = Some 12662819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x450 : is_ecall 12662819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x450 : decode_any 12662819 = Some (Store SZ8 2 12 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x454 *)
Lemma RF_inflate_table_x454 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x454)%Z)) : word) = Some 20971631. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x454 : is_ecall 20971631 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x454 : decode_any 20971631 = Some (Jal 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x458 *)
Lemma RF_inflate_table_x458 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x458)%Z)) : word) = Some 79907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x458 : is_ecall 79907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x458 : decode_any 79907 = Some (Store SZ8 2 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x45c *)
Lemma RF_inflate_table_x45c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x45c)%Z)) : word) = Some 80931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x45c : is_ecall 80931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x45c : decode_any 80931 = Some (Store SZ8 2 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x460 *)
Lemma RF_inflate_table_x460 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x460)%Z)) : word) = Some 77859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x460 : is_ecall 77859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x460 : decode_any 77859 = Some (Store SZ8 2 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x464 *)
Lemma RF_inflate_table_x464 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x464)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x464 : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x464 : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x468 *)
Lemma RF_inflate_table_x468 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x468)%Z)) : word) = Some 1208387683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x468 : is_ecall 1208387683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x468 : decode_any 1208387683 = Some (Branch BC_EQ 13 0 1168, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x46c *)
Lemma RF_inflate_table_x46c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x46c)%Z)) : word) = Some 7796243. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x46c : is_ecall 7796243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x46c : decode_any 7796243 = Some (OpImm ALU_AND 12 13 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x470 *)
Lemma RF_inflate_table_x470 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x470)%Z)) : word) = Some 1208357987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x470 : is_ecall 1208357987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x470 : decode_any 1208357987 = Some (Branch BC_NE 12 0 1160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x474 *)
Lemma RF_inflate_table_x474 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x474)%Z)) : word) = Some 32507411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x474 : is_ecall 32507411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x474 : decode_any 32507411 = Some (OpImm ALU_ADD 12 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x478 *)
Lemma RF_inflate_table_x478 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x478)%Z)) : word) = Some 1226203235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x478 : is_ecall 1226203235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x478 : decode_any 1226203235 = Some (Branch BC_LTU 12 17 1152, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x47c *)
Lemma RF_inflate_table_x47c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x47c)%Z)) : word) = Some 440579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x47c : is_ecall 440579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x47c : decode_any 440579 = Some (Load SZ8 true 18 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x480 *)
Lemma RF_inflate_table_x480 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x480)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x480 : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x480 : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x484 *)
Lemma RF_inflate_table_x484 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x484)%Z)) : word) = Some 17110627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x484 : is_ecall 17110627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x484 : decode_any 17110627 = Some (Branch BC_NE 10 16 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x488 *)
Lemma RF_inflate_table_x488 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x488)%Z)) : word) = Some 9438739. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x488 : is_ecall 9438739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x488 : decode_any 9438739 = Some (OpImm ALU_ADD 12 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x48c *)
Lemma RF_inflate_table_x48c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x48c)%Z)) : word) = Some 1024878179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x48c : is_ecall 1024878179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x48c : decode_any 1024878179 = Some (Branch BC_LTU 12 17 972, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x490 *)
Lemma RF_inflate_table_x490 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x490)%Z)) : word) = Some 2098707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x490 : is_ecall 2098707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x490 : decode_any 2098707 = Some (OpImm ALU_ADD 12 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x494 *)
Lemma RF_inflate_table_x494 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x494)%Z)) : word) = Some 12916323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x494 : is_ecall 12916323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x494 : decode_any 12916323 = Some (Branch BC_NE 10 12 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x498 *)
Lemma RF_inflate_table_x498 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x498)%Z)) : word) = Some 9438739. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x498 : is_ecall 9438739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x498 : decode_any 9438739 = Some (OpImm ALU_ADD 12 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x49c *)
Lemma RF_inflate_table_x49c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x49c)%Z)) : word) = Some 991325795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x49c : is_ecall 991325795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x49c : decode_any 991325795 = Some (Branch BC_LTU 12 17 956, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4a0 *)
Lemma RF_inflate_table_x4a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4a0)%Z)) : word) = Some 1141345379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4a0 : is_ecall 1141345379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4a0 : decode_any 1141345379 = Some (Branch BC_EQ 15 0 1112, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4a4 *)
Lemma RF_inflate_table_x4a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4a4)%Z)) : word) = Some 3987. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4a4 : is_ecall 3987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4a4 : decode_any 3987 = Some (OpImm ALU_ADD 31 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4a8 *)
Lemma RF_inflate_table_x4a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4a8)%Z)) : word) = Some 2835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4a8 : is_ecall 2835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4a8 : decode_any 2835 = Some (OpImm ALU_ADD 22 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4ac *)
Lemma RF_inflate_table_x4ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4ac)%Z)) : word) = Some 3731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4ac : is_ecall 3731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4ac : decode_any 3731 = Some (OpImm ALU_ADD 29 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4b0 *)
Lemma RF_inflate_table_x4b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4b0)%Z)) : word) = Some 18358075. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4b0 : is_ecall 18358075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4b0 : decode_any 18358075 = Some (Op32 ALU_SLL 30 16 17, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4b4 *)
Lemma RF_inflate_table_x4b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4b4)%Z)) : word) = Some 75564179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4b4 : is_ecall 75564179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4b4 : decode_any 75564179 = Some (OpImm ALU_ADD 9 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4b8 *)
Lemma RF_inflate_table_x4b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4b8)%Z)) : word) = Some 4294428179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4b8 : is_ecall 4294428179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4b8 : decode_any 4294428179 = Some (OpImm ALU_XOR 12 15 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4bc *)
Lemma RF_inflate_table_x4bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4bc)%Z)) : word) = Some 46215203. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4bc : is_ecall 46215203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4bc : decode_any 46215203 = Some (Store SZ8 2 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c0 *)
Lemma RF_inflate_table_x4c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4c0)%Z)) : word) = Some 493075. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c0 : is_ecall 493075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c0 : decode_any 493075 = Some (OpImm ALU_ADD 12 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c4 *)
Lemma RF_inflate_table_x4c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4c4)%Z)) : word) = Some 4294903835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c4 : is_ecall 4294903835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c4 : decode_any 4294903835 = Some (OpImm32 16 30 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4c8 *)
Lemma RF_inflate_table_x4c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4c8)%Z)) : word) = Some 16856099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4c8 : is_ecall 16856099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4c8 : decode_any 16856099 = Some (Store SZ8 2 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4cc *)
Lemma RF_inflate_table_x4cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4cc)%Z)) : word) = Some 4294233235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4cc : is_ecall 4294233235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4cc : decode_any 4294233235 = Some (OpImm ALU_XOR 25 9 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4d0 *)
Lemma RF_inflate_table_x4d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4d0)%Z)) : word) = Some 4293920787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4d0 : is_ecall 4293920787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4d0 : decode_any 4293920787 = Some (OpImm ALU_ADD 16 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4d4 *)
Lemma RF_inflate_table_x4d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4d4)%Z)) : word) = Some 560403. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4d4 : is_ecall 560403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4d4 : decode_any 560403 = Some (OpImm ALU_ADD 26 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4d8 *)
Lemma RF_inflate_table_x4d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4d8)%Z)) : word) = Some 200083. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4d8 : is_ecall 200083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4d8 : decode_any 200083 = Some (OpImm ALU_ADD 27 6 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4dc *)
Lemma RF_inflate_table_x4dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4dc)%Z)) : word) = Some 41943151. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4dc : is_ecall 41943151 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4dc : decode_any 41943151 = Some (Jal 0 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4e0 *)
Lemma RF_inflate_table_x4e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4e0)%Z)) : word) = Some 723859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4e0 : is_ecall 723859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4e0 : decode_any 723859 = Some (OpImm ALU_ADD 23 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4e4 *)
Lemma RF_inflate_table_x4e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4e4)%Z)) : word) = Some 527379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4e4 : is_ecall 527379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4e4 : decode_any 527379 = Some (OpImm ALU_ADD 24 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4e8 *)
Lemma RF_inflate_table_x4e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4e8)%Z)) : word) = Some 1098744635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4e8 : is_ecall 1098744635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4e8 : decode_any 1098744635 = Some (Op32 ALU_SUB 6 27 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4ec *)
Lemma RF_inflate_table_x4ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4ec)%Z)) : word) = Some 32789523. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4ec : is_ecall 32789523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4ec : decode_any 32789523 = Some (ShiftImm ALU_SRL 8 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4f0 *)
Lemma RF_inflate_table_x4f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4f0)%Z)) : word) = Some 8881715. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4f0 : is_ecall 8881715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4f0 : decode_any 8881715 = Some (Op ALU_ADD 12 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4f4 *)
Lemma RF_inflate_table_x4f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4f4)%Z)) : word) = Some 788499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4f4 : is_ecall 788499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4f4 : decode_any 788499 = Some (OpImm ALU_ADD 16 24 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4f8 *)
Lemma RF_inflate_table_x4f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4f8)%Z)) : word) = Some 756499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4f8 : is_ecall 756499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4f8 : decode_any 756499 = Some (OpImm ALU_ADD 22 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x4fc *)
Lemma RF_inflate_table_x4fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x4fc)%Z)) : word) = Some 33635843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x4fc : is_ecall 33635843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x4fc : decode_any 33635843 = Some (Load SZ8 true 28 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x500 *)
Lemma RF_inflate_table_x500 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x500)%Z)) : word) = Some 1049521251. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x500 : is_ecall 1049521251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x500 : decode_any 1049521251 = Some (Branch BC_LTU 28 8 1016, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x504 *)
Lemma RF_inflate_table_x504 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x504)%Z)) : word) = Some 1474067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x504 : is_ecall 1474067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x504 : decode_any 1474067 = Some (OpImm ALU_AND 28 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x508 *)
Lemma RF_inflate_table_x508 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x508)%Z)) : word) = Some 1041111139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x508 : is_ecall 1041111139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x508 : decode_any 1041111139 = Some (Branch BC_NE 28 0 1008, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x50c *)
Lemma RF_inflate_table_x50c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x50c)%Z)) : word) = Some 416643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x50c : is_ecall 416643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x50c : decode_any 416643 = Some (Load SZ2 false 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x510 *)
Lemma RF_inflate_table_x510 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x510)%Z)) : word) = Some 1803795. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x510 : is_ecall 1803795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x510 : decode_any 1803795 = Some (OpImm ALU_ADD 12 23 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x514 *)
Lemma RF_inflate_table_x514 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x514)%Z)) : word) = Some 7763555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x514 : is_ecall 7763555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x514 : decode_any 7763555 = Some (Branch BC_GEU 12 7 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x518 *)
Lemma RF_inflate_table_x518 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x518)%Z)) : word) = Some 1555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x518 : is_ecall 1555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x518 : decode_any 1555 = Some (OpImm ALU_ADD 12 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x51c *)
Lemma RF_inflate_table_x51c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x51c)%Z)) : word) = Some 113246319. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x51c : is_ecall 113246319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x51c : decode_any 113246319 = Some (Jal 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x520 *)
Lemma RF_inflate_table_x520 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x520)%Z)) : word) = Some 8124515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x520 : is_ecall 8124515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x520 : decode_any 8124515 = Some (Branch BC_GEU 23 7 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x524 *)
Lemma RF_inflate_table_x524 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x524)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x524 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x524 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x528 *)
Lemma RF_inflate_table_x528 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x528)%Z)) : word) = Some 100664851. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x528 : is_ecall 100664851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x528 : decode_any 100664851 = Some (OpImm ALU_ADD 12 0 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x52c *)
Lemma RF_inflate_table_x52c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x52c)%Z)) : word) = Some 96469103. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x52c : is_ecall 96469103 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x52c : decode_any 96469103 = Some (Jal 0 92, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x530 *)
Lemma RF_inflate_table_x530 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x530)%Z)) : word) = Some 1081839163. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x530 : is_ecall 1081839163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x530 : decode_any 1081839163 = Some (Op32 ALU_SUB 28 23 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x534 *)
Lemma RF_inflate_table_x534 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x534)%Z)) : word) = Some 34479635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x534 : is_ecall 34479635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x534 : decode_any 34479635 = Some (ShiftImm ALU_SLL 28 28 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x538 *)
Lemma RF_inflate_table_x538 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x538)%Z)) : word) = Some 33444883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x538 : is_ecall 33444883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x538 : decode_any 33444883 = Some (ShiftImm ALU_SRL 8 28 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x53c *)
Lemma RF_inflate_table_x53c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x53c)%Z)) : word) = Some 80259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x53c : is_ecall 80259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x53c : decode_any 80259 = Some (Load SZ8 true 19 2 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x540 *)
Lemma RF_inflate_table_x540 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x540)%Z)) : word) = Some 9012787. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x540 : is_ecall 9012787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x540 : decode_any 9012787 = Some (Op ALU_ADD 12 19 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x544 *)
Lemma RF_inflate_table_x544 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x544)%Z)) : word) = Some 993421923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x544 : is_ecall 993421923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x544 : decode_any 993421923 = Some (Branch BC_LTU 12 19 948, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x548 *)
Lemma RF_inflate_table_x548 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x548)%Z)) : word) = Some 1456531. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x548 : is_ecall 1456531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x548 : decode_any 1456531 = Some (OpImm ALU_SLTU 19 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x54c *)
Lemma RF_inflate_table_x54c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x54c)%Z)) : word) = Some 25246211. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x54c : is_ecall 25246211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x54c : decode_any 25246211 = Some (Load SZ8 true 20 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x550 *)
Lemma RF_inflate_table_x550 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x550)%Z)) : word) = Some 20597171. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x550 : is_ecall 20597171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x550 : decode_any 20597171 = Some (Op ALU_XOR 19 20 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x554 *)
Lemma RF_inflate_table_x554 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x554)%Z)) : word) = Some 973701731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x554 : is_ecall 973701731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x554 : decode_any 973701731 = Some (Branch BC_EQ 19 0 932, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x558 *)
Lemma RF_inflate_table_x558 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x558)%Z)) : word) = Some 25246083. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x558 : is_ecall 25246083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x558 : decode_any 25246083 = Some (Load SZ8 true 19 2 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x55c *)
Lemma RF_inflate_table_x55c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x55c)%Z)) : word) = Some 940150371. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x55c : is_ecall 940150371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x55c : decode_any 940150371 = Some (Branch BC_EQ 19 0 924, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x560 *)
Lemma RF_inflate_table_x560 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x560)%Z)) : word) = Some 16857475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x560 : is_ecall 16857475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x560 : decode_any 16857475 = Some (Load SZ8 true 19 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x564 *)
Lemma RF_inflate_table_x564 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x564)%Z)) : word) = Some 20186163. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x564 : is_ecall 20186163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x564 : decode_any 20186163 = Some (Op ALU_ADD 8 8 19, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x568 *)
Lemma RF_inflate_table_x568 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x568)%Z)) : word) = Some 959735907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x568 : is_ecall 959735907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x568 : decode_any 959735907 = Some (Branch BC_LTU 8 19 912, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x56c *)
Lemma RF_inflate_table_x56c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x56c)%Z)) : word) = Some 939787875. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x56c : is_ecall 939787875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x56c : decode_any 939787875 = Some (Branch BC_EQ 8 0 908, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x570 *)
Lemma RF_inflate_table_x570 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x570)%Z)) : word) = Some 34496019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x570 : is_ecall 34496019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x570 : decode_any 34496019 = Some (ShiftImm ALU_SRL 28 28 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x574 *)
Lemma RF_inflate_table_x574 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x574)%Z)) : word) = Some 1973779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x574 : is_ecall 1973779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x574 : decode_any 1973779 = Some (ShiftImm ALU_SLL 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x578 *)
Lemma RF_inflate_table_x578 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x578)%Z)) : word) = Some 16856067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x578 : is_ecall 16856067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x578 : decode_any 16856067 = Some (Load SZ8 true 8 2 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x57c *)
Lemma RF_inflate_table_x57c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x57c)%Z)) : word) = Some 29625907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x57c : is_ecall 29625907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x57c : decode_any 29625907 = Some (Op ALU_ADD 28 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x580 *)
Lemma RF_inflate_table_x580 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x580)%Z)) : word) = Some 411139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x580 : is_ecall 411139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x580 : decode_any 411139 = Some (Load SZ1 false 12 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x584 *)
Lemma RF_inflate_table_x584 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x584)%Z)) : word) = Some 940931. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x584 : is_ecall 940931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x584 : decode_any 940931 = Some (Load SZ2 false 23 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x588 *)
Lemma RF_inflate_table_x588 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x588)%Z)) : word) = Some 32509459. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x588 : is_ecall 32509459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x588 : decode_any 32509459 = Some (OpImm ALU_ADD 28 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x58c *)
Lemma RF_inflate_table_x58c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x58c)%Z)) : word) = Some 913204835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x58c : is_ecall 913204835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x58c : decode_any 913204835 = Some (Branch BC_LTU 28 6 876, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x590 *)
Lemma RF_inflate_table_x590 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x590)%Z)) : word) = Some 4293922323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x590 : is_ecall 4293922323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x590 : decode_any 4293922323 = Some (OpImm ALU_ADD 28 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x594 *)
Lemma RF_inflate_table_x594 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x594)%Z)) : word) = Some 7215803. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x594 : is_ecall 7215803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x594 : decode_any 7215803 = Some (Op32 ALU_SLL 21 28 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x598 *)
Lemma RF_inflate_table_x598 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x598)%Z)) : word) = Some 1052179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x598 : is_ecall 1052179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x598 : decode_any 1052179 = Some (OpImm ALU_ADD 28 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x59c *)
Lemma RF_inflate_table_x59c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x59c)%Z)) : word) = Some 28187195. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x59c : is_ecall 28187195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x59c : decode_any 28187195 = Some (Op32 ALU_SLL 20 28 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5a0 *)
Lemma RF_inflate_table_x5a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5a0)%Z)) : word) = Some 24108603. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5a0 : is_ecall 24108603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5a0 : decode_any 24108603 = Some (Op32 ALU_SRL 28 31 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5a4 *)
Lemma RF_inflate_table_x5a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5a4)%Z)) : word) = Some 17537939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5a4 : is_ecall 17537939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5a4 : decode_any 17537939 = Some (ShiftImm ALU_SLL 23 23 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5a8 *)
Lemma RF_inflate_table_x5a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5a8)%Z)) : word) = Some 8590099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5a8 : is_ecall 8590099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5a8 : decode_any 8590099 = Some (ShiftImm ALU_SLL 6 6 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5ac *)
Lemma RF_inflate_table_x5ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5ac)%Z)) : word) = Some 6710835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5ac : is_ecall 6710835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5ac : decode_any 6710835 = Some (Op ALU_OR 12 12 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5b0 *)
Lemma RF_inflate_table_x5b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5b0)%Z)) : word) = Some 21892659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5b0 : is_ecall 21892659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5b0 : decode_any 21892659 = Some (Op ALU_ADD 28 28 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5b4 *)
Lemma RF_inflate_table_x5b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5b4)%Z)) : word) = Some 13364147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5b4 : is_ecall 13364147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5b4 : decode_any 13364147 = Some (Op ALU_OR 23 23 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5b8 *)
Lemma RF_inflate_table_x5b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5b8)%Z)) : word) = Some 22938675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5b8 : is_ecall 22938675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5b8 : decode_any 22938675 = Some (Op ALU_ADD 8 28 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5bc *)
Lemma RF_inflate_table_x5bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5bc)%Z)) : word) = Some 18890291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5bc : is_ecall 18890291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5bc : decode_any 18890291 = Some (Op ALU_SLTU 28 0 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c0 *)
Lemma RF_inflate_table_x5c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5c0)%Z)) : word) = Some 17553811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c0 : is_ecall 17553811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c0 : decode_any 17553811 = Some (ShiftImm ALU_SRL 19 23 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c4 *)
Lemma RF_inflate_table_x5c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5c4)%Z)) : word) = Some 656915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c4 : is_ecall 656915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c4 : decode_any 656915 = Some (OpImm ALU_ADD 12 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5c8 *)
Lemma RF_inflate_table_x5c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5c8)%Z)) : word) = Some 33823763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5c8 : is_ecall 33823763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5c8 : decode_any 33823763 = Some (ShiftImm ALU_SLL 24 8 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5cc *)
Lemma RF_inflate_table_x5cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5cc)%Z)) : word) = Some 32264339. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5cc : is_ecall 32264339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5cc : decode_any 32264339 = Some (ShiftImm ALU_SRL 1 24 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5d0 *)
Lemma RF_inflate_table_x5d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5d0)%Z)) : word) = Some 18907315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5d0 : is_ecall 18907315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5d0 : decode_any 18907315 = Some (Op ALU_ADD 1 1 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5d4 *)
Lemma RF_inflate_table_x5d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5d4)%Z)) : word) = Some 857793123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5d4 : is_ecall 857793123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5d4 : decode_any 857793123 = Some (Branch BC_LTU 1 18 804, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5d8 *)
Lemma RF_inflate_table_x5d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5d8)%Z)) : word) = Some 1093779. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5d8 : is_ecall 1093779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5d8 : decode_any 1093779 = Some (OpImm ALU_SLTU 1 1 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5dc *)
Lemma RF_inflate_table_x5dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5dc)%Z)) : word) = Some 1982643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5dc : is_ecall 1982643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5dc : decode_any 1982643 = Some (Op ALU_XOR 1 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5e0 *)
Lemma RF_inflate_table_x5e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5e0)%Z)) : word) = Some 805342307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5e0 : is_ecall 805342307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5e0 : decode_any 805342307 = Some (Branch BC_EQ 1 0 792, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5e4 *)
Lemma RF_inflate_table_x5e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5e4)%Z)) : word) = Some 22414907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5e4 : is_ecall 22414907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5e4 : decode_any 22414907 = Some (Op32 ALU_ADD 12 12 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5e8 *)
Lemma RF_inflate_table_x5e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5e8)%Z)) : word) = Some 34364435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5e8 : is_ecall 34364435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5e8 : decode_any 34364435 = Some (ShiftImm ALU_SRL 24 24 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5ec *)
Lemma RF_inflate_table_x5ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5ec)%Z)) : word) = Some 2890771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5ec : is_ecall 2890771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5ec : decode_any 2890771 = Some (ShiftImm ALU_SLL 24 24 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5f0 *)
Lemma RF_inflate_table_x5f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5f0)%Z)) : word) = Some 25758771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5f0 : is_ecall 25758771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5f0 : decode_any 25758771 = Some (Op ALU_ADD 24 18 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5f4 *)
Lemma RF_inflate_table_x5f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5f4)%Z)) : word) = Some 24907811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5f4 : is_ecall 24907811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5f4 : decode_any 24907811 = Some (Store SZ2 24 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5f8 *)
Lemma RF_inflate_table_x5f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5f8)%Z)) : word) = Some 20713763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5f8 : is_ecall 20713763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5f8 : decode_any 20713763 = Some (Store SZ2 24 19 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x5fc *)
Lemma RF_inflate_table_x5fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x5fc)%Z)) : word) = Some 22283315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x5fc : is_ecall 22283315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x5fc : decode_any 22283315 = Some (Op ALU_ADD 8 8 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x600 *)
Lemma RF_inflate_table_x600 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x600)%Z)) : word) = Some 4228256995. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x600 : is_ecall 4228256995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x600 : decode_any 4228256995 = Some (Branch BC_NE 12 0 8136, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x604 *)
Lemma RF_inflate_table_x604 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x604)%Z)) : word) = Some 4294805019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x604 : is_ecall 4294805019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x604 : decode_any 4294805019 = Some (OpImm32 12 27 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x608 *)
Lemma RF_inflate_table_x608 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x608)%Z)) : word) = Some 32509459. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x608 : is_ecall 32509459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x608 : decode_any 32509459 = Some (OpImm ALU_ADD 28 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x60c *)
Lemma RF_inflate_table_x60c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x60c)%Z)) : word) = Some 785278563. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x60c : is_ecall 785278563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x60c : decode_any 785278563 = Some (Branch BC_LTU 28 12 748, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x610 *)
Lemma RF_inflate_table_x610 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x610)%Z)) : word) = Some 1052179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x610 : is_ecall 1052179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x610 : decode_any 1052179 = Some (OpImm ALU_ADD 28 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x614 *)
Lemma RF_inflate_table_x614 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x614)%Z)) : word) = Some 13508155. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x614 : is_ecall 13508155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x614 : decode_any 13508155 = Some (Op32 ALU_SLL 28 28 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x618 *)
Lemma RF_inflate_table_x618 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x618)%Z)) : word) = Some 919059. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x618 : is_ecall 919059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x618 : decode_any 919059 = Some (OpImm ALU_ADD 12 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x61c *)
Lemma RF_inflate_table_x61c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x61c)%Z)) : word) = Some 33455667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x61c : is_ecall 33455667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x61c : decode_any 33455667 = Some (Op ALU_AND 28 28 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x620 *)
Lemma RF_inflate_table_x620 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x620)%Z)) : word) = Some 918555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x620 : is_ecall 918555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x620 : decode_any 918555 = Some (OpImm32 8 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x624 *)
Lemma RF_inflate_table_x624 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x624)%Z)) : word) = Some 1465883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x624 : is_ecall 1465883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x624 : decode_any 1465883 = Some (ShiftImm32 ALU_SRL 28 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x628 *)
Lemma RF_inflate_table_x628 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x628)%Z)) : word) = Some 4261681379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x628 : is_ecall 4261681379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x628 : decode_any 4261681379 = Some (Branch BC_NE 8 0 8176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x62c *)
Lemma RF_inflate_table_x62c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x62c)%Z)) : word) = Some 16780819. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x62c : is_ecall 16780819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x62c : decode_any 16780819 = Some (OpImm ALU_ADD 28 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x630 *)
Lemma RF_inflate_table_x630 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x630)%Z)) : word) = Some 767452259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x630 : is_ecall 767452259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x630 : decode_any 767452259 = Some (Branch BC_LTU 28 27 712, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x634 *)
Lemma RF_inflate_table_x634 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x634)%Z)) : word) = Some 1941011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x634 : is_ecall 1941011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x634 : decode_any 1941011 = Some (ShiftImm ALU_SLL 28 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x638 *)
Lemma RF_inflate_table_x638 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x638)%Z)) : word) = Some 768401507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x638 : is_ecall 768401507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x638 : decode_any 768401507 = Some (Branch BC_LTU 25 28 704, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x63c *)
Lemma RF_inflate_table_x63c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x63c)%Z)) : word) = Some 1455123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x63c : is_ecall 1455123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x63c : decode_any 1455123 = Some (OpImm ALU_SLTU 8 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x640 *)
Lemma RF_inflate_table_x640 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x640)%Z)) : word) = Some 4294314387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x640 : is_ecall 4294314387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x640 : decode_any 4294314387 = Some (OpImm ALU_ADD 19 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x644 *)
Lemma RF_inflate_table_x644 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x644)%Z)) : word) = Some 2002579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x644 : is_ecall 2002579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x644 : decode_any 2002579 = Some (OpImm ALU_ADD 29 29 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x648 *)
Lemma RF_inflate_table_x648 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x648)%Z)) : word) = Some 29658675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x648 : is_ecall 29658675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x648 : decode_any 29658675 = Some (Op ALU_ADD 28 9 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x64c *)
Lemma RF_inflate_table_x64c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x64c)%Z)) : word) = Some 33161139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x64c : is_ecall 33161139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x64c : decode_any 33161139 = Some (Op ALU_AND 31 19 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x650 *)
Lemma RF_inflate_table_x650 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x650)%Z)) : word) = Some 924035. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x650 : is_ecall 924035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x650 : decode_any 924035 = Some (Load SZ2 true 19 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x654 *)
Lemma RF_inflate_table_x654 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x654)%Z)) : word) = Some 13600315. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x654 : is_ecall 13600315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x654 : decode_any 13600315 = Some (Op32 ALU_ADD 12 31 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x658 *)
Lemma RF_inflate_table_x658 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x658)%Z)) : word) = Some 4293921427. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x658 : is_ecall 4293921427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x658 : decode_any 4293921427 = Some (OpImm ALU_ADD 21 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x65c *)
Lemma RF_inflate_table_x65c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x65c)%Z)) : word) = Some 51026579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x65c : is_ecall 51026579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x65c : decode_any 51026579 = Some (ShiftImm ALU_SLL 21 21 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x660 *)
Lemma RF_inflate_table_x660 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x660)%Z)) : word) = Some 4294181907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x660 : is_ecall 4294181907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x660 : decode_any 4294181907 = Some (OpImm ALU_ADD 8 8 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x664 *)
Lemma RF_inflate_table_x664 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x664)%Z)) : word) = Some 12877747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x664 : is_ecall 12877747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x664 : decode_any 12877747 = Some (Op ALU_AND 31 8 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x668 *)
Lemma RF_inflate_table_x668 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x668)%Z)) : word) = Some 50959891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x668 : is_ecall 50959891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x668 : decode_any 50959891 = Some (ShiftImm ALU_SLL 12 19 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x66c *)
Lemma RF_inflate_table_x66c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x66c)%Z)) : word) = Some 4294543763. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x66c : is_ecall 4294543763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x66c : decode_any 4294543763 = Some (OpImm ALU_ADD 19 19 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x670 *)
Lemma RF_inflate_table_x670 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x670)%Z)) : word) = Some 20844579. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x670 : is_ecall 20844579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x670 : decode_any 20844579 = Some (Store SZ2 28 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x674 *)
Lemma RF_inflate_table_x674 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x674)%Z)) : word) = Some 22414899. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x674 : is_ecall 22414899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x674 : decode_any 22414899 = Some (Op ALU_ADD 12 12 21, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x678 *)
Lemma RF_inflate_table_x678 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x678)%Z)) : word) = Some 34509843. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x678 : is_ecall 34509843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x678 : decode_any 34509843 = Some (ShiftImm ALU_SLL 8 29 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x67c *)
Lemma RF_inflate_table_x67c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x67c)%Z)) : word) = Some 67508323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x67c : is_ecall 67508323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x67c : decode_any 67508323 = Some (Branch BC_NE 12 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x680 *)
Lemma RF_inflate_table_x680 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x680)%Z)) : word) = Some 375226979. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x680 : is_ecall 375226979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x680 : decode_any 375226979 = Some (Branch BC_EQ 27 5 356, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x684 *)
Lemma RF_inflate_table_x684 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x684)%Z)) : word) = Some 32790035. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x684 : is_ecall 32790035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x684 : decode_any 32790035 = Some (ShiftImm ALU_SRL 12 8 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x688 *)
Lemma RF_inflate_table_x688 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x688)%Z)) : word) = Some 33633027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x688 : is_ecall 33633027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x688 : decode_any 33633027 = Some (Load SZ8 true 6 2 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x68c *)
Lemma RF_inflate_table_x68c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x68c)%Z)) : word) = Some 650339939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x68c : is_ecall 650339939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x68c : decode_any 650339939 = Some (Branch BC_LTU 6 12 620, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x690 *)
Lemma RF_inflate_table_x690 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x690)%Z)) : word) = Some 13076019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x690 : is_ecall 13076019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x690 : decode_any 13076019 = Some (Op ALU_ADD 12 15 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x694 *)
Lemma RF_inflate_table_x694 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x694)%Z)) : word) = Some 1471251. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x694 : is_ecall 1471251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x694 : decode_any 1471251 = Some (OpImm ALU_AND 6 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x698 *)
Lemma RF_inflate_table_x698 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x698)%Z)) : word) = Some 637735011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x698 : is_ecall 637735011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x698 : decode_any 637735011 = Some (Branch BC_NE 6 0 608, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x69c *)
Lemma RF_inflate_table_x69c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x69c)%Z)) : word) = Some 415235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x69c : is_ecall 415235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x69c : decode_any 415235 = Some (Load SZ2 false 12 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6a0 *)
Lemma RF_inflate_table_x6a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6a0)%Z)) : word) = Some 1447443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6a0 : is_ecall 1447443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6a0 : decode_any 1447443 = Some (ShiftImm ALU_SLL 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6a4 *)
Lemma RF_inflate_table_x6a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6a4)%Z)) : word) = Some 12944947. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6a4 : is_ecall 12944947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6a4 : decode_any 12944947 = Some (Op ALU_ADD 12 11 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6a8 *)
Lemma RF_inflate_table_x6a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6a8)%Z)) : word) = Some 615934051. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6a8 : is_ecall 615934051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6a8 : decode_any 615934051 = Some (Branch BC_LTU 12 11 592, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6ac *)
Lemma RF_inflate_table_x6ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6ac)%Z)) : word) = Some 11547443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6ac : is_ecall 11547443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6ac : decode_any 11547443 = Some (Op ALU_SLTU 6 0 11, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6b0 *)
Lemma RF_inflate_table_x6b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6b0)%Z)) : word) = Some 1457683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6b0 : is_ecall 1457683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6b0 : decode_any 1457683 = Some (OpImm ALU_SLTU 28 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6b4 *)
Lemma RF_inflate_table_x6b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6b4)%Z)) : word) = Some 29573939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6b4 : is_ecall 29573939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6b4 : decode_any 29573939 = Some (Op ALU_XOR 6 6 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6b8 *)
Lemma RF_inflate_table_x6b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6b8)%Z)) : word) = Some 604176483. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6b8 : is_ecall 604176483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6b8 : decode_any 604176483 = Some (Branch BC_EQ 6 0 576, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6bc *)
Lemma RF_inflate_table_x6bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6bc)%Z)) : word) = Some 570789475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6bc : is_ecall 570789475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6bc : decode_any 570789475 = Some (Branch BC_EQ 11 0 572, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c0 *)
Lemma RF_inflate_table_x6c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6c0)%Z)) : word) = Some 1471251. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c0 : is_ecall 1471251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c0 : decode_any 1471251 = Some (OpImm ALU_AND 6 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c4 *)
Lemma RF_inflate_table_x6c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6c4)%Z)) : word) = Some 570628707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c4 : is_ecall 570628707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c4 : decode_any 570628707 = Some (Branch BC_NE 6 0 564, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6c8 *)
Lemma RF_inflate_table_x6c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6c8)%Z)) : word) = Some 417155. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6c8 : is_ecall 417155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6c8 : decode_any 417155 = Some (Load SZ2 false 27 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6cc *)
Lemma RF_inflate_table_x6cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6cc)%Z)) : word) = Some 3786996451. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6cc : is_ecall 3786996451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6cc : decode_any 3786996451 = Some (Branch BC_GEU 17 27 7700, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6d0 *)
Lemma RF_inflate_table_x6d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6d0)%Z)) : word) = Some 8467971. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6d0 : is_ecall 8467971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6d0 : decode_any 8467971 = Some (Load SZ8 true 12 2 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6d4 *)
Lemma RF_inflate_table_x6d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6d4)%Z)) : word) = Some 13630515. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6d4 : is_ecall 13630515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6d4 : decode_any 13630515 = Some (Op ALU_AND 24 31 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6d8 *)
Lemma RF_inflate_table_x6d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6d8)%Z)) : word) = Some 525851. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6d8 : is_ecall 525851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6d8 : decode_any 525851 = Some (OpImm32 12 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6dc *)
Lemma RF_inflate_table_x6dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6dc)%Z)) : word) = Some 3771466467. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6dc : is_ecall 3771466467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6dc : decode_any 3771466467 = Some (Branch BC_EQ 24 12 7684, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6e0 *)
Lemma RF_inflate_table_x6e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6e0)%Z)) : word) = Some 560019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6e0 : is_ecall 560019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6e0 : decode_any 560019 = Some (OpImm ALU_ADD 23 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6e4 *)
Lemma RF_inflate_table_x6e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6e4)%Z)) : word) = Some 722019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6e4 : is_ecall 722019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6e4 : decode_any 722019 = Some (Branch BC_EQ 22 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6e8 *)
Lemma RF_inflate_table_x6e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6e8)%Z)) : word) = Some 723859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6e8 : is_ecall 723859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6e8 : decode_any 723859 = Some (OpImm ALU_ADD 23 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6ec *)
Lemma RF_inflate_table_x6ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6ec)%Z)) : word) = Some 537462371. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6ec : is_ecall 537462371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6ec : decode_any 537462371 = Some (Branch BC_EQ 18 0 524, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6f0 *)
Lemma RF_inflate_table_x6f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6f0)%Z)) : word) = Some 34216467. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6f0 : is_ecall 34216467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6f0 : decode_any 34216467 = Some (ShiftImm ALU_SLL 20 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6f4 *)
Lemma RF_inflate_table_x6f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6f4)%Z)) : word) = Some 32134675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6f4 : is_ecall 32134675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6f4 : decode_any 32134675 = Some (ShiftImm ALU_SRL 12 20 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6f8 *)
Lemma RF_inflate_table_x6f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6f8)%Z)) : word) = Some 13174323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6f8 : is_ecall 13174323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6f8 : decode_any 13174323 = Some (Op ALU_ADD 12 18 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x6fc *)
Lemma RF_inflate_table_x6fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x6fc)%Z)) : word) = Some 503713379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x6fc : is_ecall 503713379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x6fc : decode_any 503713379 = Some (Branch BC_EQ 12 0 508, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x700 *)
Lemma RF_inflate_table_x700 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x700)%Z)) : word) = Some 522611811. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x700 : is_ecall 522611811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x700 : decode_any 522611811 = Some (Branch BC_LTU 12 18 504, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x704 *)
Lemma RF_inflate_table_x704 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x704)%Z)) : word) = Some 1098747195. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x704 : is_ecall 1098747195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x704 : decode_any 1098747195 = Some (Op32 ALU_SUB 26 27 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x708 *)
Lemma RF_inflate_table_x708 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x708)%Z)) : word) = Some 31459347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x708 : is_ecall 31459347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x708 : decode_any 31459347 = Some (OpImm ALU_ADD 16 0 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x70c *)
Lemma RF_inflate_table_x70c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x70c)%Z)) : word) = Some 531129955. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x70c : is_ecall 531129955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x70c : decode_any 531129955 = Some (Branch BC_LTU 16 26 492, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x710 *)
Lemma RF_inflate_table_x710 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x710)%Z)) : word) = Some 73267299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x710 : is_ecall 73267299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x710 : decode_any 73267299 = Some (Branch BC_GEU 27 5 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x714 *)
Lemma RF_inflate_table_x714 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x714)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x714 : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x714 : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x718 *)
Lemma RF_inflate_table_x718 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x718)%Z)) : word) = Some 27792187. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x718 : is_ecall 27792187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x718 : decode_any 27792187 = Some (Op32 ALU_SLL 6 16 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x71c *)
Lemma RF_inflate_table_x71c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x71c)%Z)) : word) = Some 1098026299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x71c : is_ecall 1098026299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x71c : decode_any 1098026299 = Some (Op32 ALU_SUB 26 5 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x720 *)
Lemma RF_inflate_table_x720 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x720)%Z)) : word) = Some 886803. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x720 : is_ecall 886803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x720 : decode_any 886803 = Some (OpImm ALU_ADD 16 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x724 *)
Lemma RF_inflate_table_x724 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x724)%Z)) : word) = Some 1580563. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x724 : is_ecall 1580563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x724 : decode_any 1580563 = Some (ShiftImm ALU_SLL 28 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x728 *)
Lemma RF_inflate_table_x728 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x728)%Z)) : word) = Some 499968099. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x728 : is_ecall 499968099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x728 : decode_any 499968099 = Some (Branch BC_LTU 25 28 464, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x72c *)
Lemma RF_inflate_table_x72c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x72c)%Z)) : word) = Some 29658675. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x72c : is_ecall 29658675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x72c : decode_any 29658675 = Some (Op ALU_ADD 28 9 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x730 *)
Lemma RF_inflate_table_x730 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x730)%Z)) : word) = Some 941571. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x730 : is_ecall 941571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x730 : decode_any 941571 = Some (Load SZ2 false 28 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x734 *)
Lemma RF_inflate_table_x734 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x734)%Z)) : word) = Some 1103299387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x734 : is_ecall 1103299387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x734 : decode_any 1103299387 = Some (Op32 ALU_SUB 6 6 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x738 *)
Lemma RF_inflate_table_x738 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x738)%Z)) : word) = Some 6315619. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x738 : is_ecall 6315619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x738 : decode_any 6315619 = Some (Branch BC_GE 0 6 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x73c *)
Lemma RF_inflate_table_x73c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x73c)%Z)) : word) = Some 31677979. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x73c : is_ecall 31677979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x73c : decode_any 31677979 = Some (ShiftImm32 ALU_SRL 28 6 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x740 *)
Lemma RF_inflate_table_x740 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x740)%Z)) : word) = Some 437132387. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x740 : is_ecall 437132387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x740 : decode_any 437132387 = Some (Branch BC_NE 28 0 440, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x744 *)
Lemma RF_inflate_table_x744 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x744)%Z)) : word) = Some 1574939. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x744 : is_ecall 1574939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x744 : decode_any 1574939 = Some (OpImm32 16 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x748 *)
Lemma RF_inflate_table_x748 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x748)%Z)) : word) = Some 1250067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x748 : is_ecall 1250067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x748 : decode_any 1250067 = Some (ShiftImm ALU_SLL 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x74c *)
Lemma RF_inflate_table_x74c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x74c)%Z)) : word) = Some 4233653475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x74c : is_ecall 4233653475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x74c : decode_any 4233653475 = Some (Branch BC_LTU 16 5 8152, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x750 *)
Lemma RF_inflate_table_x750 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x750)%Z)) : word) = Some 8388719. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x750 : is_ecall 8388719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x750 : decode_any 8388719 = Some (Jal 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x754 *)
Lemma RF_inflate_table_x754 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x754)%Z)) : word) = Some 1098386747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x754 : is_ecall 1098386747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x754 : decode_any 1098386747 = Some (Op32 ALU_SUB 26 16 23, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x758 *)
Lemma RF_inflate_table_x758 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x758)%Z)) : word) = Some 32507923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x758 : is_ecall 32507923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x758 : decode_any 32507923 = Some (OpImm ALU_ADD 16 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x75c *)
Lemma RF_inflate_table_x75c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x75c)%Z)) : word) = Some 430468707. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x75c : is_ecall 430468707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x75c : decode_any 430468707 = Some (Branch BC_LTU 16 26 412, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x760 *)
Lemma RF_inflate_table_x760 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x760)%Z)) : word) = Some 4294247187. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x760 : is_ecall 4294247187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x760 : decode_any 4294247187 = Some (OpImm ALU_ADD 6 10 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x764 *)
Lemma RF_inflate_table_x764 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x764)%Z)) : word) = Some 1050643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x764 : is_ecall 1050643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x764 : decode_any 1050643 = Some (OpImm ALU_ADD 16 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x768 *)
Lemma RF_inflate_table_x768 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x768)%Z)) : word) = Some 6304563. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x768 : is_ecall 6304563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x768 : decode_any 6304563 = Some (Op ALU_SLTU 6 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x76c *)
Lemma RF_inflate_table_x76c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x76c)%Z)) : word) = Some 27795003. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x76c : is_ecall 27795003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x76c : decode_any 27795003 = Some (Op32 ALU_SLL 28 16 26, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x770 *)
Lemma RF_inflate_table_x770 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x770)%Z)) : word) = Some 32378683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x770 : is_ecall 32378683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x770 : decode_any 32378683 = Some (Op32 ALU_ADD 30 28 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x774 *)
Lemma RF_inflate_table_x774 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x774)%Z)) : word) = Some 895434259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x774 : is_ecall 895434259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x774 : decode_any 895434259 = Some (OpImm ALU_SLTU 28 30 853, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x778 *)
Lemma RF_inflate_table_x778 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x778)%Z)) : word) = Some 29582131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x778 : is_ecall 29582131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x778 : decode_any 29582131 = Some (Op ALU_OR 6 6 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x77c *)
Lemma RF_inflate_table_x77c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x77c)%Z)) : word) = Some 201526883. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x77c : is_ecall 201526883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x77c : decode_any 201526883 = Some (Branch BC_EQ 6 0 220, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x780 *)
Lemma RF_inflate_table_x780 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x780)%Z)) : word) = Some 4293198611. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x780 : is_ecall 4293198611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x780 : decode_any 4293198611 = Some (OpImm ALU_ADD 6 10 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x784 *)
Lemma RF_inflate_table_x784 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x784)%Z)) : word) = Some 622804499. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x784 : is_ecall 622804499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x784 : decode_any 622804499 = Some (OpImm ALU_SLTU 28 30 593, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x788 *)
Lemma RF_inflate_table_x788 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x788)%Z)) : word) = Some 1258259. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x788 : is_ecall 1258259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x788 : decode_any 1258259 = Some (OpImm ALU_SLTU 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x78c *)
Lemma RF_inflate_table_x78c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x78c)%Z)) : word) = Some 1986067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x78c : is_ecall 1986067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x78c : decode_any 1986067 = Some (OpImm ALU_XOR 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x790 *)
Lemma RF_inflate_table_x790 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x790)%Z)) : word) = Some 29586227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x790 : is_ecall 29586227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x790 : decode_any 29586227 = Some (Op ALU_AND 6 6 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x794 *)
Lemma RF_inflate_table_x794 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x794)%Z)) : word) = Some 201527907. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x794 : is_ecall 201527907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x794 : decode_any 201527907 = Some (Branch BC_NE 6 0 196, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x798 *)
Lemma RF_inflate_table_x798 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x798)%Z)) : word) = Some 439043. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x798 : is_ecall 439043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x798 : decode_any 439043 = Some (Load SZ8 true 6 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x79c *)
Lemma RF_inflate_table_x79c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x79c)%Z)) : word) = Some 2889747. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x79c : is_ecall 2889747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x79c : decode_any 2889747 = Some (ShiftImm ALU_SLL 16 24 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7a0 *)
Lemma RF_inflate_table_x7a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7a0)%Z)) : word) = Some 16975923. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7a0 : is_ecall 16975923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7a0 : decode_any 16975923 = Some (Op ALU_ADD 16 6 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7a4 *)
Lemma RF_inflate_table_x7a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7a4)%Z)) : word) = Some 342387299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7a4 : is_ecall 342387299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7a4 : decode_any 342387299 = Some (Branch BC_LTU 16 6 340, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7a8 *)
Lemma RF_inflate_table_x7a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7a8)%Z)) : word) = Some 6307379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7a8 : is_ecall 6307379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7a8 : decode_any 6307379 = Some (Op ALU_SLTU 28 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7ac *)
Lemma RF_inflate_table_x7ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7ac)%Z)) : word) = Some 1587475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7ac : is_ecall 1587475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7ac : decode_any 1587475 = Some (OpImm ALU_SLTU 18 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7b0 *)
Lemma RF_inflate_table_x7b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7b0)%Z)) : word) = Some 19811891. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7b0 : is_ecall 19811891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7b0 : decode_any 19811891 = Some (Op ALU_XOR 28 28 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7b4 *)
Lemma RF_inflate_table_x7b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7b4)%Z)) : word) = Some 336462435. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7b4 : is_ecall 336462435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7b4 : decode_any 336462435 = Some (Branch BC_EQ 28 0 324, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7b8 *)
Lemma RF_inflate_table_x7b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7b8)%Z)) : word) = Some 335741027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7b8 : is_ecall 335741027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7b8 : decode_any 335741027 = Some (Branch BC_EQ 6 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7bc *)
Lemma RF_inflate_table_x7bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7bc)%Z)) : word) = Some 1605139. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7bc : is_ecall 1605139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7bc : decode_any 1605139 = Some (OpImm ALU_AND 28 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7c0 *)
Lemma RF_inflate_table_x7c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7c0)%Z)) : word) = Some 302914659. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7c0 : is_ecall 302914659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7c0 : decode_any 302914659 = Some (Branch BC_NE 28 0 312, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7c4 *)
Lemma RF_inflate_table_x7c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7c4)%Z)) : word) = Some 27787299. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7c4 : is_ecall 27787299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7c4 : decode_any 27787299 = Some (Store SZ1 16 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7c8 *)
Lemma RF_inflate_table_x7c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7c8)%Z)) : word) = Some 302516323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7c8 : is_ecall 302516323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7c8 : decode_any 302516323 = Some (Branch BC_EQ 16 0 304, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7cc *)
Lemma RF_inflate_table_x7cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7cc)%Z)) : word) = Some 1080427323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7cc : is_ecall 1080427323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7cc : decode_any 1080427323 = Some (Op32 ALU_SUB 6 12 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7d0 *)
Lemma RF_inflate_table_x7d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7d0)%Z)) : word) = Some 2315027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7d0 : is_ecall 2315027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7d0 : decode_any 2315027 = Some (ShiftImm ALU_SRL 6 6 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7d4 *)
Lemma RF_inflate_table_x7d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7d4)%Z)) : word) = Some 18350243. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7d4 : is_ecall 18350243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7d4 : decode_any 18350243 = Some (Store SZ1 16 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7d8 *)
Lemma RF_inflate_table_x7d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7d8)%Z)) : word) = Some 6820131. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7d8 : is_ecall 6820131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7d8 : decode_any 6820131 = Some (Store SZ2 16 6 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7dc *)
Lemma RF_inflate_table_x7dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7dc)%Z)) : word) = Some 395539. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7dc : is_ecall 395539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7dc : decode_any 395539 = Some (OpImm ALU_ADD 18 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7e0 *)
Lemma RF_inflate_table_x7e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7e0)%Z)) : word) = Some 3500142703. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7e0 : is_ecall 3500142703 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7e0 : decode_any 3500142703 = Some (Jal 0 2096392, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7e4 *)
Lemma RF_inflate_table_x7e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7e4)%Z)) : word) = Some 34573411. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7e4 : is_ecall 34573411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7e4 : decode_any 34573411 = Some (Branch BC_EQ 31 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7e8 *)
Lemma RF_inflate_table_x7e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7e8)%Z)) : word) = Some 269027427. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7e8 : is_ecall 269027427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7e8 : decode_any 269027427 = Some (Branch BC_EQ 18 0 272, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7ec *)
Lemma RF_inflate_table_x7ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7ec)%Z)) : word) = Some 34578323. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7ec : is_ecall 34578323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7ec : decode_any 34578323 = Some (ShiftImm ALU_SLL 31 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7f0 *)
Lemma RF_inflate_table_x7f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7f0)%Z)) : word) = Some 32494867. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7f0 : is_ecall 32494867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7f0 : decode_any 32494867 = Some (ShiftImm ALU_SRL 10 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7f4 *)
Lemma RF_inflate_table_x7f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7f4)%Z)) : word) = Some 19203379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7f4 : is_ecall 19203379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7f4 : decode_any 19203379 = Some (Op ALU_ADD 10 10 18, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7f8 *)
Lemma RF_inflate_table_x7f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7f8)%Z)) : word) = Some 268763235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7f8 : is_ecall 268763235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7f8 : decode_any 268763235 = Some (Branch BC_EQ 10 0 256, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x7fc *)
Lemma RF_inflate_table_x7fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x7fc)%Z)) : word) = Some 254111331. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x7fc : is_ecall 254111331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x7fc : decode_any 254111331 = Some (Branch BC_LTU 10 18 252, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x800 *)
Lemma RF_inflate_table_x800 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x800)%Z)) : word) = Some 34592019. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x800 : is_ecall 34592019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x800 : decode_any 34592019 = Some (ShiftImm ALU_SRL 10 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x804 *)
Lemma RF_inflate_table_x804 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x804)%Z)) : word) = Some 2430227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x804 : is_ecall 2430227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x804 : decode_any 2430227 = Some (ShiftImm ALU_SLL 10 10 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x808 *)
Lemma RF_inflate_table_x808 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x808)%Z)) : word) = Some 11076915. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x808 : is_ecall 11076915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x808 : decode_any 11076915 = Some (Op ALU_ADD 10 18 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x80c *)
Lemma RF_inflate_table_x80c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x80c)%Z)) : word) = Some 67331475. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x80c : is_ecall 67331475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x80c : decode_any 67331475 = Some (OpImm ALU_OR 11 6 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x810 *)
Lemma RF_inflate_table_x810 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x810)%Z)) : word) = Some 16995859. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x810 : is_ecall 16995859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x810 : decode_any 16995859 = Some (ShiftImm ALU_SRL 12 6 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x814 *)
Lemma RF_inflate_table_x814 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x814)%Z)) : word) = Some 11866147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x814 : is_ecall 11866147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x814 : decode_any 11866147 = Some (Store SZ2 10 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x818 *)
Lemma RF_inflate_table_x818 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x818)%Z)) : word) = Some 12914979. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x818 : is_ecall 12914979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x818 : decode_any 12914979 = Some (Store SZ2 10 12 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x81c *)
Lemma RF_inflate_table_x81c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x81c)%Z)) : word) = Some 439555. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x81c : is_ecall 439555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x81c : decode_any 439555 = Some (Load SZ8 true 10 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x820 *)
Lemma RF_inflate_table_x820 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x820)%Z)) : word) = Some 34545427. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x820 : is_ecall 34545427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x820 : decode_any 34545427 = Some (ShiftImm ALU_SLL 30 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x824 *)
Lemma RF_inflate_table_x824 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x824)%Z)) : word) = Some 32462227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x824 : is_ecall 32462227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x824 : decode_any 32462227 = Some (ShiftImm ALU_SRL 11 30 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x828 *)
Lemma RF_inflate_table_x828 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x828)%Z)) : word) = Some 10847667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x828 : is_ecall 10847667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x828 : decode_any 10847667 = Some (Op ALU_ADD 11 11 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x82c *)
Lemma RF_inflate_table_x82c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x82c)%Z)) : word) = Some 212199011. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x82c : is_ecall 212199011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x82c : decode_any 212199011 = Some (Branch BC_LTU 11 10 204, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x830 *)
Lemma RF_inflate_table_x830 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x830)%Z)) : word) = Some 10499635. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x830 : is_ecall 10499635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x830 : decode_any 10499635 = Some (Op ALU_SLTU 12 0 10, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x834 *)
Lemma RF_inflate_table_x834 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x834)%Z)) : word) = Some 1422739. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x834 : is_ecall 1422739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x834 : decode_any 1422739 = Some (OpImm ALU_SLTU 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x838 *)
Lemma RF_inflate_table_x838 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x838)%Z)) : word) = Some 11945395. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x838 : is_ecall 11945395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x838 : decode_any 11945395 = Some (Op ALU_XOR 11 12 11, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x83c *)
Lemma RF_inflate_table_x83c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x83c)%Z)) : word) = Some 168136291. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x83c : is_ecall 168136291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x83c : decode_any 168136291 = Some (Branch BC_EQ 11 0 188, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x840 *)
Lemma RF_inflate_table_x840 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x840)%Z)) : word) = Some 34559379. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x840 : is_ecall 34559379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x840 : decode_any 34559379 = Some (ShiftImm ALU_SRL 11 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x844 *)
Lemma RF_inflate_table_x844 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x844)%Z)) : word) = Some 2463123. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x844 : is_ecall 2463123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x844 : decode_any 2463123 = Some (ShiftImm ALU_SLL 11 11 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x848 *)
Lemma RF_inflate_table_x848 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x848)%Z)) : word) = Some 11863347. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x848 : is_ecall 11863347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x848 : decode_any 11863347 = Some (Op ALU_ADD 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x84c *)
Lemma RF_inflate_table_x84c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x84c)%Z)) : word) = Some 10924067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x84c : is_ecall 10924067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x84c : decode_any 10924067 = Some (Store SZ8 13 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x850 *)
Lemma RF_inflate_table_x850 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x850)%Z)) : word) = Some 2067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x850 : is_ecall 2067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x850 : decode_any 2067 = Some (OpImm ALU_ADD 16 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x854 *)
Lemma RF_inflate_table_x854 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x854)%Z)) : word) = Some 18292771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x854 : is_ecall 18292771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x854 : decode_any 18292771 = Some (Store SZ4 14 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x858 *)
Lemma RF_inflate_table_x858 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x858)%Z)) : word) = Some 525587. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x858 : is_ecall 525587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x858 : decode_any 525587 = Some (OpImm ALU_ADD 10 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x85c *)
Lemma RF_inflate_table_x85c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x85c)%Z)) : word) = Some 209793155. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x85c : is_ecall 209793155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x85c : decode_any 209793155 = Some (Load SZ8 true 1 2 200, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x860 *)
Lemma RF_inflate_table_x860 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x860)%Z)) : word) = Some 201405443. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x860 : is_ecall 201405443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x860 : decode_any 201405443 = Some (Load SZ8 true 8 2 192, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x864 *)
Lemma RF_inflate_table_x864 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x864)%Z)) : word) = Some 193016963. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x864 : is_ecall 193016963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x864 : decode_any 193016963 = Some (Load SZ8 true 9 2 184, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x868 *)
Lemma RF_inflate_table_x868 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x868)%Z)) : word) = Some 184629507. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x868 : is_ecall 184629507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x868 : decode_any 184629507 = Some (Load SZ8 true 18 2 176, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x86c *)
Lemma RF_inflate_table_x86c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x86c)%Z)) : word) = Some 176241027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x86c : is_ecall 176241027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x86c : decode_any 176241027 = Some (Load SZ8 true 19 2 168, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x870 *)
Lemma RF_inflate_table_x870 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x870)%Z)) : word) = Some 167852547. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x870 : is_ecall 167852547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x870 : decode_any 167852547 = Some (Load SZ8 true 20 2 160, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x874 *)
Lemma RF_inflate_table_x874 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x874)%Z)) : word) = Some 159464067. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x874 : is_ecall 159464067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x874 : decode_any 159464067 = Some (Load SZ8 true 21 2 152, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x878 *)
Lemma RF_inflate_table_x878 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x878)%Z)) : word) = Some 151075587. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x878 : is_ecall 151075587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x878 : decode_any 151075587 = Some (Load SZ8 true 22 2 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x87c *)
Lemma RF_inflate_table_x87c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x87c)%Z)) : word) = Some 142687107. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x87c : is_ecall 142687107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x87c : decode_any 142687107 = Some (Load SZ8 true 23 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x880 *)
Lemma RF_inflate_table_x880 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x880)%Z)) : word) = Some 134298627. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x880 : is_ecall 134298627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x880 : decode_any 134298627 = Some (Load SZ8 true 24 2 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x884 *)
Lemma RF_inflate_table_x884 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x884)%Z)) : word) = Some 125910147. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x884 : is_ecall 125910147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x884 : decode_any 125910147 = Some (Load SZ8 true 25 2 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x888 *)
Lemma RF_inflate_table_x888 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x888)%Z)) : word) = Some 117521667. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x888 : is_ecall 117521667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x888 : decode_any 117521667 = Some (Load SZ8 true 26 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x88c *)
Lemma RF_inflate_table_x88c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x88c)%Z)) : word) = Some 109133187. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x88c : is_ecall 109133187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x88c : decode_any 109133187 = Some (Load SZ8 true 27 2 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x890 *)
Lemma RF_inflate_table_x890 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x890)%Z)) : word) = Some 218169619. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x890 : is_ecall 218169619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x890 : decode_any 218169619 = Some (OpImm ALU_ADD 2 2 208, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x894 *)
Lemma RF_inflate_table_x894 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x894)%Z)) : word) = Some 32871. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x894 : is_ecall 32871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x894 : decode_any 32871 = Some (Jalr 0 1 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x898 *)
Lemma RF_inflate_table_x898 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x898)%Z)) : word) = Some 77684227. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x898 : is_ecall 77684227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x898 : decode_any 77684227 = Some (Load SZ2 false 28 2 74, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x89c *)
Lemma RF_inflate_table_x89c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x89c)%Z)) : word) = Some 921187. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x89c : is_ecall 921187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x89c : decode_any 921187 = Some (Branch BC_EQ 28 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8a0 *)
Lemma RF_inflate_table_x8a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8a0)%Z)) : word) = Some 3731. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8a0 : is_ecall 3731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8a0 : decode_any 3731 = Some (OpImm ALU_ADD 29 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8a4 *)
Lemma RF_inflate_table_x8a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8a4)%Z)) : word) = Some 17840307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8a4 : is_ecall 17840307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8a4 : decode_any 17840307 = Some (Op ALU_SLTU 17 0 17, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8a8 *)
Lemma RF_inflate_table_x8a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8a8)%Z)) : word) = Some 1049235. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8a8 : is_ecall 1049235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8a8 : decode_any 1049235 = Some (OpImm ALU_ADD 5 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8ac *)
Lemma RF_inflate_table_x8ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8ac)%Z)) : word) = Some 1049363. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8ac : is_ecall 1049363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8ac : decode_any 1049363 = Some (OpImm ALU_ADD 6 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8b0 *)
Lemma RF_inflate_table_x8b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8b0)%Z)) : word) = Some 2467524835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8b0 : is_ecall 2467524835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8b0 : decode_any 2467524835 = Some (Branch BC_GEU 6 17 6432, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8b4 *)
Lemma RF_inflate_table_x8b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8b4)%Z)) : word) = Some 2451566703. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8b4 : is_ecall 2451566703 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8b4 : decode_any 2451566703 = Some (Jal 0 2095392, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8b8 *)
Lemma RF_inflate_table_x8b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8b8)%Z)) : word) = Some 439683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8b8 : is_ecall 439683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8b8 : decode_any 439683 = Some (Load SZ8 true 11 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8bc *)
Lemma RF_inflate_table_x8bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8bc)%Z)) : word) = Some 4556307. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8bc : is_ecall 4556307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8bc : decode_any 4556307 = Some (OpImm ALU_ADD 12 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8c0 *)
Lemma RF_inflate_table_x8c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8c0)%Z)) : word) = Some 5244179. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8c0 : is_ecall 5244179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8c0 : decode_any 5244179 = Some (OpImm ALU_ADD 10 0 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8c4 *)
Lemma RF_inflate_table_x8c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8c4)%Z)) : word) = Some 44460643. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8c4 : is_ecall 44460643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8c4 : decode_any 44460643 = Some (Branch BC_LTU 12 10 52, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8c8 *)
Lemma RF_inflate_table_x8c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8c8)%Z)) : word) = Some 13021219. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8c8 : is_ecall 13021219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8c8 : decode_any 13021219 = Some (Store SZ8 13 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8cc *)
Lemma RF_inflate_table_x8cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8cc)%Z)) : word) = Some 335545875. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8cc : is_ecall 335545875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8cc : decode_any 335545875 = Some (OpImm ALU_ADD 12 0 320, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8d0 *)
Lemma RF_inflate_table_x8d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8d0)%Z)) : word) = Some 12947491. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8d0 : is_ecall 12947491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8d0 : decode_any 12947491 = Some (Store SZ2 11 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8d4 *)
Lemma RF_inflate_table_x8d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8d4)%Z)) : word) = Some 364835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8d4 : is_ecall 364835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8d4 : decode_any 364835 = Some (Store SZ2 11 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8d8 *)
Lemma RF_inflate_table_x8d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8d8)%Z)) : word) = Some 439683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8d8 : is_ecall 439683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8d8 : decode_any 439683 = Some (Load SZ8 true 11 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8dc *)
Lemma RF_inflate_table_x8dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8dc)%Z)) : word) = Some 4556691. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8dc : is_ecall 4556691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8dc : decode_any 4556691 = Some (OpImm ALU_ADD 15 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8e0 *)
Lemma RF_inflate_table_x8e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8e0)%Z)) : word) = Some 11005027. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8e0 : is_ecall 11005027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8e0 : decode_any 11005027 = Some (Branch BC_LTU 15 10 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8e4 *)
Lemma RF_inflate_table_x8e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8e4)%Z)) : word) = Some 16166947. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8e4 : is_ecall 16166947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8e4 : decode_any 16166947 = Some (Store SZ8 13 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8e8 *)
Lemma RF_inflate_table_x8e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8e8)%Z)) : word) = Some 12947491. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8e8 : is_ecall 12947491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8e8 : decode_any 12947491 = Some (Store SZ2 11 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8ec *)
Lemma RF_inflate_table_x8ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8ec)%Z)) : word) = Some 364835. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8ec : is_ecall 364835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8ec : decode_any 364835 = Some (Store SZ2 11 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8f0 *)
Lemma RF_inflate_table_x8f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8f0)%Z)) : word) = Some 1050771. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8f0 : is_ecall 1050771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8f0 : decode_any 1050771 = Some (OpImm ALU_ADD 17 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8f4 *)
Lemma RF_inflate_table_x8f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8f4)%Z)) : word) = Some 4125093999. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8f4 : is_ecall 4125093999 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8f4 : decode_any 4125093999 = Some (Jal 0 2096988, 4%Z). Proof. vm_refl. Qed.
(* inflate_table+0x8f8 *)
Lemma RF_inflate_table_x8f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_table + 0x8f8)%Z)) : word) = Some 3221229683. Proof. vm_refl. Qed.
Lemma RE_inflate_table_x8f8 : is_ecall 3221229683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_table_x8f8 : decode_any 3221229683 = Some (Csr CSR_RW 0 0 3072, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x0 *)
Lemma RF_inflate_fast_x0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x0)%Z)) : word) = Some 4127260947. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x0 : is_ecall 4127260947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x0 : decode_any 4127260947 = Some (OpImm ALU_ADD 2 2 3936, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4 *)
Lemma RF_inflate_fast_x4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4)%Z)) : word) = Some 135347235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4 : is_ecall 135347235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4 : decode_any 135347235 = Some (Store SZ8 2 1 152, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x8 *)
Lemma RF_inflate_fast_x8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x8)%Z)) : word) = Some 142686243. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x8 : is_ecall 142686243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x8 : decode_any 142686243 = Some (Store SZ8 2 8 144, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xc *)
Lemma RF_inflate_fast_xc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xc)%Z)) : word) = Some 143733795. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xc : is_ecall 143733795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xc : decode_any 143733795 = Some (Store SZ8 2 9 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x10 *)
Lemma RF_inflate_fast_x10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x10)%Z)) : word) = Some 153169955. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x10 : is_ecall 153169955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x10 : decode_any 153169955 = Some (Store SZ8 2 18 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x14 *)
Lemma RF_inflate_fast_x14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x14)%Z)) : word) = Some 120667171. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x14 : is_ecall 120667171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x14 : decode_any 120667171 = Some (Store SZ8 2 19 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x18 *)
Lemma RF_inflate_fast_x18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x18)%Z)) : word) = Some 121714723. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x18 : is_ecall 121714723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x18 : decode_any 121714723 = Some (Store SZ8 2 20 112, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1c *)
Lemma RF_inflate_fast_x1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1c)%Z)) : word) = Some 122762275. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1c : is_ecall 122762275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1c : decode_any 122762275 = Some (Store SZ8 2 21 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x20 *)
Lemma RF_inflate_fast_x20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x20)%Z)) : word) = Some 123809827. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x20 : is_ecall 123809827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x20 : decode_any 123809827 = Some (Store SZ8 2 22 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x24 *)
Lemma RF_inflate_fast_x24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x24)%Z)) : word) = Some 91307043. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x24 : is_ecall 91307043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x24 : decode_any 91307043 = Some (Store SZ8 2 23 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x28 *)
Lemma RF_inflate_fast_x28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x28)%Z)) : word) = Some 92354595. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x28 : is_ecall 92354595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x28 : decode_any 92354595 = Some (Store SZ8 2 24 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2c *)
Lemma RF_inflate_fast_x2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2c)%Z)) : word) = Some 93402147. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2c : is_ecall 93402147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2c : decode_any 93402147 = Some (Store SZ8 2 25 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x30 *)
Lemma RF_inflate_fast_x30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x30)%Z)) : word) = Some 94449699. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x30 : is_ecall 94449699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x30 : decode_any 94449699 = Some (Store SZ8 2 26 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x34 *)
Lemma RF_inflate_fast_x34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x34)%Z)) : word) = Some 61946915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x34 : is_ecall 61946915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x34 : decode_any 61946915 = Some (Store SZ8 2 27 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x38 *)
Lemma RF_inflate_fast_x38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x38)%Z)) : word) = Some 2013596771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x38 : is_ecall 2013596771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x38 : decode_any 2013596771 = Some (Branch BC_EQ 10 0 1944, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x3c *)
Lemma RF_inflate_fast_x3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x3c)%Z)) : word) = Some 7697939. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x3c : is_ecall 7697939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x3c : decode_any 7697939 = Some (OpImm ALU_AND 12 10 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x40 *)
Lemma RF_inflate_fast_x40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x40)%Z)) : word) = Some 2013665379. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x40 : is_ecall 2013665379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x40 : decode_any 2013665379 = Some (Branch BC_NE 12 0 1936, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x44 *)
Lemma RF_inflate_fast_x44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x44)%Z)) : word) = Some 8726019. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x44 : is_ecall 8726019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x44 : decode_any 8726019 = Some (Load SZ4 true 12 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x48 *)
Lemma RF_inflate_fast_x48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x48)%Z)) : word) = Some 342019. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x48 : is_ecall 342019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x48 : decode_any 342019 = Some (Load SZ8 true 16 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x4c *)
Lemma RF_inflate_fast_x4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x4c)%Z)) : word) = Some 4290119187. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x4c : is_ecall 4290119187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x4c : decode_any 4290119187 = Some (OpImm ALU_ADD 12 12 4091, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x50 *)
Lemma RF_inflate_fast_x50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x50)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x50 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x50 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x54 *)
Lemma RF_inflate_fast_x54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x54)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x54 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x54 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x58 *)
Lemma RF_inflate_fast_x58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x58)%Z)) : word) = Some 13108787. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x58 : is_ecall 13108787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x58 : decode_any 13108787 = Some (Op ALU_ADD 12 16 12, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x5c *)
Lemma RF_inflate_fast_x5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x5c)%Z)) : word) = Some 1996909155. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x5c : is_ecall 1996909155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x5c : decode_any 1996909155 = Some (Branch BC_LTU 12 16 1908, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x60 *)
Lemma RF_inflate_fast_x60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x60)%Z)) : word) = Some 16791219. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x60 : is_ecall 16791219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x60 : decode_any 16791219 = Some (Op ALU_SLTU 13 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x64 *)
Lemma RF_inflate_fast_x64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x64)%Z)) : word) = Some 1455891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x64 : is_ecall 1455891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x64 : decode_any 1455891 = Some (OpImm ALU_SLTU 14 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x68 *)
Lemma RF_inflate_fast_x68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x68)%Z)) : word) = Some 15124147. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x68 : is_ecall 15124147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x68 : decode_any 15124147 = Some (Op ALU_XOR 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x6c *)
Lemma RF_inflate_fast_x6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x6c)%Z)) : word) = Some 1980138083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x6c : is_ecall 1980138083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x6c : decode_any 1980138083 = Some (Branch BC_EQ 13 0 1892, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x70 *)
Lemma RF_inflate_fast_x70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x70)%Z)) : word) = Some 33892099. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x70 : is_ecall 33892099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x70 : decode_any 33892099 = Some (Load SZ4 true 14 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x74 *)
Lemma RF_inflate_fast_x74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x74)%Z)) : word) = Some 25508611. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x74 : is_ecall 25508611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x74 : decode_any 25508611 = Some (Load SZ8 true 22 10 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x78 *)
Lemma RF_inflate_fast_x78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x78)%Z)) : word) = Some 1088783803. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x78 : is_ecall 1088783803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x78 : decode_any 1088783803 = Some (Op32 ALU_SUB 11 11 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x7c *)
Lemma RF_inflate_fast_x7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x7c)%Z)) : word) = Some 33920403. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x7c : is_ecall 33920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x7c : decode_any 33920403 = Some (ShiftImm ALU_SLL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x80 *)
Lemma RF_inflate_fast_x80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x80)%Z)) : word) = Some 33937043. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x80 : is_ecall 33937043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x80 : decode_any 33937043 = Some (ShiftImm ALU_SRL 13 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x84 *)
Lemma RF_inflate_fast_x84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x84)%Z)) : word) = Some 1960535651. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x84 : is_ecall 1960535651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x84 : decode_any 1960535651 = Some (Branch BC_LTU 22 13 1868, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x88 *)
Lemma RF_inflate_fast_x88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x88)%Z)) : word) = Some 23082419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x88 : is_ecall 23082419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x88 : decode_any 23082419 = Some (Op ALU_SLTU 11 0 22, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x8c *)
Lemma RF_inflate_fast_x8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x8c)%Z)) : word) = Some 14370739. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x8c : is_ecall 14370739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x8c : decode_any 14370739 = Some (Op ALU_XOR 15 22 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x90 *)
Lemma RF_inflate_fast_x90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x90)%Z)) : word) = Some 1554323. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x90 : is_ecall 1554323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x90 : decode_any 1554323 = Some (OpImm ALU_SLTU 15 15 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x94 *)
Lemma RF_inflate_fast_x94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x94)%Z)) : word) = Some 16107443. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x94 : is_ecall 16107443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x94 : decode_any 16107443 = Some (Op ALU_XOR 15 11 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x98 *)
Lemma RF_inflate_fast_x98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x98)%Z)) : word) = Some 1913097315. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x98 : is_ecall 1913097315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x98 : decode_any 1913097315 = Some (Branch BC_EQ 15 0 1848, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x9c *)
Lemma RF_inflate_fast_x9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x9c)%Z)) : word) = Some 4025943827. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x9c : is_ecall 4025943827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x9c : decode_any 4025943827 = Some (OpImm ALU_ADD 14 14 3839, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xa0 *)
Lemma RF_inflate_fast_xa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xa0)%Z)) : word) = Some 34019091. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xa0 : is_ecall 34019091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xa0 : decode_any 34019091 = Some (ShiftImm ALU_SLL 14 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xa4 *)
Lemma RF_inflate_fast_xa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xa4)%Z)) : word) = Some 34035475. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xa4 : is_ecall 34035475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xa4 : decode_any 34035475 = Some (ShiftImm ALU_SRL 14 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xa8 *)
Lemma RF_inflate_fast_xa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xa8)%Z)) : word) = Some 15403699. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xa8 : is_ecall 15403699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xa8 : decode_any 15403699 = Some (Op ALU_ADD 21 22 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xac *)
Lemma RF_inflate_fast_xac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xac)%Z)) : word) = Some 1936384611. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xac : is_ecall 1936384611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xac : decode_any 1936384611 = Some (Branch BC_LTU 21 22 1828, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xb0 *)
Lemma RF_inflate_fast_xb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xb0)%Z)) : word) = Some 1750803. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xb0 : is_ecall 1750803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xb0 : decode_any 1750803 = Some (OpImm ALU_SLTU 14 21 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xb4 *)
Lemma RF_inflate_fast_xb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xb4)%Z)) : word) = Some 15058355. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xb4 : is_ecall 15058355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xb4 : decode_any 15058355 = Some (Op ALU_XOR 11 11 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xb8 *)
Lemma RF_inflate_fast_xb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xb8)%Z)) : word) = Some 1879411811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xb8 : is_ecall 1879411811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xb8 : decode_any 1879411811 = Some (Branch BC_EQ 11 0 1816, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xbc *)
Lemma RF_inflate_fast_xbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xbc)%Z)) : word) = Some 59061635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xbc : is_ecall 59061635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xbc : decode_any 59061635 = Some (Load SZ8 true 11 10 56, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xc0 *)
Lemma RF_inflate_fast_xc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xc0)%Z)) : word) = Some 1879410787. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xc0 : is_ecall 1879410787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xc0 : decode_any 1879410787 = Some (Branch BC_EQ 11 0 1808, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xc4 *)
Lemma RF_inflate_fast_xc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xc4)%Z)) : word) = Some 7730963. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xc4 : is_ecall 7730963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xc4 : decode_any 7730963 = Some (OpImm ALU_AND 14 11 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xc8 *)
Lemma RF_inflate_fast_xc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xc8)%Z)) : word) = Some 1879512163. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xc8 : is_ecall 1879512163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xc8 : decode_any 1879512163 = Some (Branch BC_NE 14 0 1800, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xcc *)
Lemma RF_inflate_fast_xcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xcc)%Z)) : word) = Some 142975619. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xcc : is_ecall 142975619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xcc : decode_any 142975619 = Some (Load SZ4 true 5 11 136, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xd0 *)
Lemma RF_inflate_fast_xd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xd0)%Z)) : word) = Some 33556243. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xd0 : is_ecall 33556243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xd0 : decode_any 33556243 = Some (OpImm ALU_ADD 14 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xd4 *)
Lemma RF_inflate_fast_xd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xd4)%Z)) : word) = Some 1860370019. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xd4 : is_ecall 1860370019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xd4 : decode_any 1860370019 = Some (Branch BC_GEU 5 14 1788, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xd8 *)
Lemma RF_inflate_fast_xd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xd8)%Z)) : word) = Some 147170179. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xd8 : is_ecall 147170179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xd8 : decode_any 147170179 = Some (Load SZ4 true 7 11 140, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xdc *)
Lemma RF_inflate_fast_xdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xdc)%Z)) : word) = Some 32508051. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xdc : is_ecall 32508051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xdc : decode_any 32508051 = Some (OpImm ALU_ADD 17 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xe0 *)
Lemma RF_inflate_fast_xe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xe0)%Z)) : word) = Some 1853417571. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xe0 : is_ecall 1853417571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xe0 : decode_any 1853417571 = Some (Branch BC_LTU 17 7 1776, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xe4 *)
Lemma RF_inflate_fast_xe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xe4)%Z)) : word) = Some 1088095923. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xe4 : is_ecall 1088095923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xe4 : decode_any 1088095923 = Some (Op ALU_SUB 13 22 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xe8 *)
Lemma RF_inflate_fast_xe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xe8)%Z)) : word) = Some 47263779. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xe8 : is_ecall 47263779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xe8 : decode_any 47263779 = Some (Store SZ8 2 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xec *)
Lemma RF_inflate_fast_xec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xec)%Z)) : word) = Some 75869827. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xec : is_ecall 75869827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xec : decode_any 75869827 = Some (Load SZ4 true 29 11 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xf0 *)
Lemma RF_inflate_fast_xf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xf0)%Z)) : word) = Some 80062083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xf0 : is_ecall 80062083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xf0 : decode_any 80062083 = Some (Load SZ4 true 13 11 76, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xf4 *)
Lemma RF_inflate_fast_xf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xf4)%Z)) : word) = Some 13712419. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xf4 : is_ecall 13712419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xf4 : decode_any 13712419 = Some (Store SZ8 2 13 24, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xf8 *)
Lemma RF_inflate_fast_xf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xf8)%Z)) : word) = Some 84258307. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xf8 : is_ecall 84258307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xf8 : decode_any 84258307 = Some (Load SZ4 true 28 11 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0xfc *)
Lemma RF_inflate_fast_xfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0xfc)%Z)) : word) = Some 92649091. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_xfc : is_ecall 92649091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_xfc : decode_any 92649091 = Some (Load SZ8 true 13 11 88, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x100 *)
Lemma RF_inflate_fast_x100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x100)%Z)) : word) = Some 47264803. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x100 : is_ecall 47264803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x100 : decode_any 47264803 = Some (Store SZ8 2 13 40, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x104 *)
Lemma RF_inflate_fast_x104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x104)%Z)) : word) = Some 101037827. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x104 : is_ecall 101037827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x104 : decode_any 101037827 = Some (Load SZ8 true 14 11 96, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x108 *)
Lemma RF_inflate_fast_x108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x108)%Z)) : word) = Some 109422467. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x108 : is_ecall 109422467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x108 : decode_any 109422467 = Some (Load SZ4 true 15 11 104, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x10c *)
Lemma RF_inflate_fast_x10c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x10c)%Z)) : word) = Some 126205699. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x10c : is_ecall 126205699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x10c : decode_any 126205699 = Some (Load SZ8 true 30 11 120, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x110 *)
Lemma RF_inflate_fast_x110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x110)%Z)) : word) = Some 134594435. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x110 : is_ecall 134594435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x110 : decode_any 134594435 = Some (Load SZ8 true 31 11 128, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x114 *)
Lemma RF_inflate_fast_x114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x114)%Z)) : word) = Some 4293919763. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x114 : is_ecall 4293919763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x114 : decode_any 4293919763 = Some (OpImm ALU_ADD 8 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x118 *)
Lemma RF_inflate_fast_x118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x118)%Z)) : word) = Some 9911. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x118 : is_ecall 9911 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x118 : decode_any 9911 = Some (Lui 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x11c *)
Lemma RF_inflate_fast_x11c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x11c)%Z)) : word) = Some 14681235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x11c : is_ecall 14681235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x11c : decode_any 14681235 = Some (OpImm ALU_ADD 9 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x120 *)
Lemma RF_inflate_fast_x120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x120)%Z)) : word) = Some 2099475. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x120 : is_ecall 2099475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x120 : decode_any 2099475 = Some (OpImm ALU_ADD 18 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x124 *)
Lemma RF_inflate_fast_x124 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x124)%Z)) : word) = Some 66062739. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x124 : is_ecall 66062739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x124 : decode_any 66062739 = Some (OpImm ALU_ADD 19 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x128 *)
Lemma RF_inflate_fast_x128 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x128)%Z)) : word) = Some 5509819. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x128 : is_ecall 5509819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x128 : decode_any 5509819 = Some (Op32 ALU_SLL 5 8 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x12c *)
Lemma RF_inflate_fast_x12c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x12c)%Z)) : word) = Some 7607099. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x12c : is_ecall 7607099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x12c : decode_any 7607099 = Some (Op32 ALU_SLL 6 8 7, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x130 *)
Lemma RF_inflate_fast_x130 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x130)%Z)) : word) = Some 3213264539. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x130 : is_ecall 3213264539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x130 : decode_any 3213264539 = Some (OpImm32 13 13 3064, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x134 *)
Lemma RF_inflate_fast_x134 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x134)%Z)) : word) = Some 4294101523. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x134 : is_ecall 4294101523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x134 : decode_any 4294101523 = Some (OpImm ALU_XOR 20 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x138 *)
Lemma RF_inflate_fast_x138 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x138)%Z)) : word) = Some 4294132371. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x138 : is_ecall 4294132371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x138 : decode_any 4294132371 = Some (OpImm ALU_XOR 5 6 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x13c *)
Lemma RF_inflate_fast_x13c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x13c)%Z)) : word) = Some 38877219. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x13c : is_ecall 38877219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x13c : decode_any 38877219 = Some (Store SZ8 2 5 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x140 *)
Lemma RF_inflate_fast_x140 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x140)%Z)) : word) = Some 13993651. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x140 : is_ecall 13993651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x140 : decode_any 13993651 = Some (Op ALU_ADD 13 11 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x144 *)
Lemma RF_inflate_fast_x144 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x144)%Z)) : word) = Some 13711395. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x144 : is_ecall 13711395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x144 : decode_any 13711395 = Some (Store SZ8 2 13 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x148 *)
Lemma RF_inflate_fast_x148 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x148)%Z)) : word) = Some 30487587. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x148 : is_ecall 30487587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x148 : decode_any 30487587 = Some (Store SZ8 2 29 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x14c *)
Lemma RF_inflate_fast_x14c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x14c)%Z)) : word) = Some 31329971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x14c : is_ecall 31329971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x14c : decode_any 31329971 = Some (Op ALU_ADD 29 28 29, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x150 *)
Lemma RF_inflate_fast_x150 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x150)%Z)) : word) = Some 30486563. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x150 : is_ecall 30486563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x150 : decode_any 30486563 = Some (Store SZ8 2 29 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x154 *)
Lemma RF_inflate_fast_x154 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x154)%Z)) : word) = Some 4294921235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x154 : is_ecall 4294921235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x154 : decode_any 4294921235 = Some (OpImm ALU_XOR 24 30 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x158 *)
Lemma RF_inflate_fast_x158 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x158)%Z)) : word) = Some 4294954131. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x158 : is_ecall 4294954131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x158 : decode_any 4294954131 = Some (OpImm ALU_XOR 25 31 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x15c *)
Lemma RF_inflate_fast_x15c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x15c)%Z)) : word) = Some 31472947. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x15c : is_ecall 31472947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x15c : decode_any 31472947 = Some (Op ALU_SLTU 26 0 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x160 *)
Lemma RF_inflate_fast_x160 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x160)%Z)) : word) = Some 49605219. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x160 : is_ecall 49605219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x160 : decode_any 49605219 = Some (Branch BC_LTU 9 15 52, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x164 *)
Lemma RF_inflate_fast_x164 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x164)%Z)) : word) = Some 1574547. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x164 : is_ecall 1574547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x164 : decode_any 1574547 = Some (OpImm ALU_ADD 13 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x168 *)
Lemma RF_inflate_fast_x168 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x168)%Z)) : word) = Some 1730602083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x168 : is_ecall 1730602083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x168 : decode_any 1730602083 = Some (Branch BC_LTU 13 18 1640, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x16c *)
Lemma RF_inflate_fast_x16c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x16c)%Z)) : word) = Some 1720091235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x16c : is_ecall 1720091235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x16c : decode_any 1720091235 = Some (Branch BC_EQ 13 8 1636, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x170 *)
Lemma RF_inflate_fast_x170 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x170)%Z)) : word) = Some 542339. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x170 : is_ecall 542339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x170 : decode_any 542339 = Some (Load SZ1 false 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x174 *)
Lemma RF_inflate_fast_x174 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x174)%Z)) : word) = Some 1589891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x174 : is_ecall 1589891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x174 : decode_any 1589891 = Some (Load SZ1 false 5 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x178 *)
Lemma RF_inflate_fast_x178 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x178)%Z)) : word) = Some 2623507. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x178 : is_ecall 2623507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x178 : decode_any 2623507 = Some (OpImm ALU_ADD 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x17c *)
Lemma RF_inflate_fast_x17c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x17c)%Z)) : word) = Some 8880915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x17c : is_ecall 8880915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x17c : decode_any 8880915 = Some (OpImm ALU_ADD 6 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x180 *)
Lemma RF_inflate_fast_x180 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x180)%Z)) : word) = Some 16160435. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x180 : is_ecall 16160435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x180 : decode_any 16160435 = Some (Op ALU_SLL 13 13 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x184 *)
Lemma RF_inflate_fast_x184 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x184)%Z)) : word) = Some 6460083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x184 : is_ecall 6460083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x184 : decode_any 6460083 = Some (Op ALU_SLL 5 5 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x188 *)
Lemma RF_inflate_fast_x188 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x188)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x188 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x188 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x18c *)
Lemma RF_inflate_fast_x18c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x18c)%Z)) : word) = Some 5670707. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x18c : is_ecall 5670707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x18c : decode_any 5670707 = Some (Op ALU_ADD 14 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x190 *)
Lemma RF_inflate_fast_x190 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x190)%Z)) : word) = Some 17295251. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x190 : is_ecall 17295251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x190 : decode_any 17295251 = Some (OpImm ALU_OR 15 15 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x194 *)
Lemma RF_inflate_fast_x194 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x194)%Z)) : word) = Some 21460659. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x194 : is_ecall 21460659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x194 : decode_any 21460659 = Some (Op ALU_AND 13 14 20, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x198 *)
Lemma RF_inflate_fast_x198 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x198)%Z)) : word) = Some 2528915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x198 : is_ecall 2528915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x198 : decode_any 2528915 = Some (ShiftImm ALU_SLL 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x19c *)
Lemma RF_inflate_fast_x19c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x19c)%Z)) : word) = Some 31883955. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x19c : is_ecall 31883955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x19c : decode_any 31883955 = Some (Op ALU_ADD 5 13 30, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1a0 *)
Lemma RF_inflate_fast_x1a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1a0)%Z)) : word) = Some 1675815011. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1a0 : is_ecall 1675815011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1a0 : decode_any 1675815011 = Some (Branch BC_LTU 5 30 1584, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1a4 *)
Lemma RF_inflate_fast_x1a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1a4)%Z)) : word) = Some 1226387. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1a4 : is_ecall 1226387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1a4 : decode_any 1226387 = Some (OpImm ALU_SLTU 13 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1a8 *)
Lemma RF_inflate_fast_x1a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1a8)%Z)) : word) = Some 14501555. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1a8 : is_ecall 14501555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1a8 : decode_any 14501555 = Some (Op ALU_XOR 13 26 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1ac *)
Lemma RF_inflate_fast_x1ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1ac)%Z)) : word) = Some 1644593763. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1ac : is_ecall 1644593763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1ac : decode_any 1644593763 = Some (Branch BC_EQ 13 0 1572, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1b0 *)
Lemma RF_inflate_fast_x1b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1b0)%Z)) : word) = Some 1242771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1b0 : is_ecall 1242771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1b0 : decode_any 1242771 = Some (OpImm ALU_AND 13 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1b4 *)
Lemma RF_inflate_fast_x1b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1b4)%Z)) : word) = Some 1611046499. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1b4 : is_ecall 1611046499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1b4 : decode_any 1611046499 = Some (Branch BC_NE 13 0 1564, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1b8 *)
Lemma RF_inflate_fast_x1b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1b8)%Z)) : word) = Some 1611598947. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1b8 : is_ecall 1611598947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1b8 : decode_any 1611598947 = Some (Branch BC_EQ 30 0 1560, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1bc *)
Lemma RF_inflate_fast_x1bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1bc)%Z)) : word) = Some 1229571. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1bc : is_ecall 1229571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1bc : decode_any 1229571 = Some (Load SZ1 false 6 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1c0 *)
Lemma RF_inflate_fast_x1c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1c0)%Z)) : word) = Some 1617553507. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1c0 : is_ecall 1617553507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1c0 : decode_any 1617553507 = Some (Branch BC_LTU 19 6 1552, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1c4 *)
Lemma RF_inflate_fast_x1c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1c4)%Z)) : word) = Some 181891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1c4 : is_ecall 181891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1c4 : decode_any 181891 = Some (Load SZ1 false 13 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1c8 *)
Lemma RF_inflate_fast_x1c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1c8)%Z)) : word) = Some 6772531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1c8 : is_ecall 6772531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1c8 : decode_any 6772531 = Some (Op ALU_SRL 14 14 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1cc *)
Lemma RF_inflate_fast_x1cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1cc)%Z)) : word) = Some 1080526779. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1cc : is_ecall 1080526779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1cc : decode_any 1080526779 = Some (Op32 ALU_SUB 15 15 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1d0 *)
Lemma RF_inflate_fast_x1d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1d0)%Z)) : word) = Some 67536995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1d0 : is_ecall 67536995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1d0 : decode_any 67536995 = Some (Branch BC_EQ 13 0 80, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1d4 *)
Lemma RF_inflate_fast_x1d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1d4)%Z)) : word) = Some 17232659. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1d4 : is_ecall 17232659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1d4 : decode_any 17232659 = Some (OpImm ALU_AND 6 13 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1d8 *)
Lemma RF_inflate_fast_x1d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1d8)%Z)) : word) = Some 100865635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1d8 : is_ecall 100865635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1d8 : decode_any 100865635 = Some (Branch BC_NE 6 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1dc *)
Lemma RF_inflate_fast_x1dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1dc)%Z)) : word) = Some 67564307. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1dc : is_ecall 67564307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1dc : decode_any 67564307 = Some (OpImm ALU_AND 6 13 64, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1e0 *)
Lemma RF_inflate_fast_x1e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1e0)%Z)) : word) = Some 1409488995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1e0 : is_ecall 1409488995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1e0 : decode_any 1409488995 = Some (Branch BC_NE 6 0 1360, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1e4 *)
Lemma RF_inflate_fast_x1e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1e4)%Z)) : word) = Some 2282115. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1e4 : is_ecall 2282115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1e4 : decode_any 2282115 = Some (Load SZ2 false 5 5 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1e8 *)
Lemma RF_inflate_fast_x1e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1e8)%Z)) : word) = Some 2265747. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1e8 : is_ecall 2265747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1e8 : decode_any 2265747 = Some (ShiftImm ALU_SLL 5 5 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1ec *)
Lemma RF_inflate_fast_x1ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1ec)%Z)) : word) = Some 1583112803. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1ec : is_ecall 1583112803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1ec : decode_any 1583112803 = Some (Branch BC_LTU 24 5 1508, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1f0 *)
Lemma RF_inflate_fast_x1f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1f0)%Z)) : word) = Some 1591271523. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1f0 : is_ecall 1591271523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1f0 : decode_any 1591271523 = Some (Branch BC_LTU 17 13 1504, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1f4 *)
Lemma RF_inflate_fast_x1f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1f4)%Z)) : word) = Some 6226611. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1f4 : is_ecall 6226611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1f4 : decode_any 6226611 = Some (Op ALU_ADD 5 30 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1f8 *)
Lemma RF_inflate_fast_x1f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1f8)%Z)) : word) = Some 13899451. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1f8 : is_ecall 13899451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1f8 : decode_any 13899451 = Some (Op32 ALU_SLL 13 8 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x1fc *)
Lemma RF_inflate_fast_x1fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x1fc)%Z)) : word) = Some 4294362771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x1fc : is_ecall 4294362771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x1fc : decode_any 4294362771 = Some (OpImm ALU_XOR 13 13 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x200 *)
Lemma RF_inflate_fast_x200 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x200)%Z)) : word) = Some 14120627. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x200 : is_ecall 14120627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x200 : decode_any 14120627 = Some (Op ALU_AND 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x204 *)
Lemma RF_inflate_fast_x204 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x204)%Z)) : word) = Some 2528915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x204 : is_ecall 2528915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x204 : decode_any 2528915 = Some (ShiftImm ALU_SLL 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x208 *)
Lemma RF_inflate_fast_x208 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x208)%Z)) : word) = Some 4294099731. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x208 : is_ecall 4294099731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x208 : decode_any 4294099731 = Some (OpImm ALU_XOR 6 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x20c *)
Lemma RF_inflate_fast_x20c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x20c)%Z)) : word) = Some 1557357155. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x20c : is_ecall 1557357155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x20c : decode_any 1557357155 = Some (Branch BC_LTU 6 13 1476, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x210 *)
Lemma RF_inflate_fast_x210 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x210)%Z)) : word) = Some 13796019. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x210 : is_ecall 13796019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x210 : decode_any 13796019 = Some (Op ALU_ADD 5 5 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x214 *)
Lemma RF_inflate_fast_x214 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x214)%Z)) : word) = Some 1242771. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x214 : is_ecall 1242771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x214 : decode_any 1242771 = Some (OpImm ALU_AND 13 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x218 *)
Lemma RF_inflate_fast_x218 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x218)%Z)) : word) = Some 4194730723. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x218 : is_ecall 4194730723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x218 : decode_any 4194730723 = Some (Branch BC_EQ 13 0 8100, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x21c *)
Lemma RF_inflate_fast_x21c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x21c)%Z)) : word) = Some 1530921071. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x21c : is_ecall 1530921071 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x21c : decode_any 1530921071 = Some (Jal 0 1460, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x220 *)
Lemma RF_inflate_fast_x220 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x220)%Z)) : word) = Some 1771155. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x220 : is_ecall 1771155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x220 : decode_any 1771155 = Some (OpImm ALU_ADD 13 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x224 *)
Lemma RF_inflate_fast_x224 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x224)%Z)) : word) = Some 1529276003. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x224 : is_ecall 1529276003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x224 : decode_any 1529276003 = Some (Branch BC_LTU 13 18 1452, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x228 *)
Lemma RF_inflate_fast_x228 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x228)%Z)) : word) = Some 2278019. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x228 : is_ecall 2278019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x228 : decode_any 2278019 = Some (Load SZ1 false 5 5 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x22c *)
Lemma RF_inflate_fast_x22c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x22c)%Z)) : word) = Some 5963811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x22c : is_ecall 5963811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x22c : decode_any 5963811 = Some (Store SZ1 22 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x230 *)
Lemma RF_inflate_fast_x230 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x230)%Z)) : word) = Some 428819. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x230 : is_ecall 428819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x230 : decode_any 428819 = Some (OpImm ALU_ADD 22 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x234 *)
Lemma RF_inflate_fast_x234 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x234)%Z)) : word) = Some 14681235. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x234 : is_ecall 14681235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x234 : decode_any 14681235 = Some (OpImm ALU_ADD 9 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x238 *)
Lemma RF_inflate_fast_x238 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x238)%Z)) : word) = Some 1388869731. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x238 : is_ecall 1388869731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x238 : decode_any 1388869731 = Some (Branch BC_GEU 16 12 1328, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x23c *)
Lemma RF_inflate_fast_x23c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x23c)%Z)) : word) = Some 4082852579. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x23c : is_ecall 4082852579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x23c : decode_any 4082852579 = Some (Branch BC_LTU 22 21 7972, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x240 *)
Lemma RF_inflate_fast_x240 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x240)%Z)) : word) = Some 1384120431. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x240 : is_ecall 1384120431 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x240 : decode_any 1384120431 = Some (Jal 0 1320, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x244 *)
Lemma RF_inflate_fast_x244 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x244)%Z)) : word) = Some 2284931. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x244 : is_ecall 2284931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x244 : decode_any 2284931 = Some (Load SZ2 false 27 5 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x248 *)
Lemma RF_inflate_fast_x248 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x248)%Z)) : word) = Some 16184979. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x248 : is_ecall 16184979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x248 : decode_any 16184979 = Some (OpImm ALU_AND 13 13 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x24c *)
Lemma RF_inflate_fast_x24c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x24c)%Z)) : word) = Some 67535971. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x24c : is_ecall 67535971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x24c : decode_any 67535971 = Some (Branch BC_EQ 13 0 72, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x250 *)
Lemma RF_inflate_fast_x250 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x250)%Z)) : word) = Some 47706211. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x250 : is_ecall 47706211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x250 : decode_any 47706211 = Some (Branch BC_GEU 15 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x254 *)
Lemma RF_inflate_fast_x254 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x254)%Z)) : word) = Some 1573523. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x254 : is_ecall 1573523 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x254 : decode_any 1573523 = Some (OpImm ALU_ADD 5 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x258 *)
Lemma RF_inflate_fast_x258 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x258)%Z)) : word) = Some 1461906531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x258 : is_ecall 1461906531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x258 : decode_any 1461906531 = Some (Branch BC_LTU 5 18 1400, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x25c *)
Lemma RF_inflate_fast_x25c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x25c)%Z)) : word) = Some 541443. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x25c : is_ecall 541443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x25c : decode_any 541443 = Some (Load SZ1 false 6 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x260 *)
Lemma RF_inflate_fast_x260 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x260)%Z)) : word) = Some 165907. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x260 : is_ecall 165907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x260 : decode_any 165907 = Some (OpImm ALU_ADD 16 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x264 *)
Lemma RF_inflate_fast_x264 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x264)%Z)) : word) = Some 15930035. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x264 : is_ecall 15930035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x264 : decode_any 15930035 = Some (Op ALU_SLL 5 6 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x268 *)
Lemma RF_inflate_fast_x268 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x268)%Z)) : word) = Some 14845747. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x268 : is_ecall 14845747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x268 : decode_any 14845747 = Some (Op ALU_ADD 14 5 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x26c *)
Lemma RF_inflate_fast_x26c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x26c)%Z)) : word) = Some 8882067. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x26c : is_ecall 8882067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x26c : decode_any 8882067 = Some (OpImm ALU_ADD 15 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x270 *)
Lemma RF_inflate_fast_x270 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x270)%Z)) : word) = Some 14680851. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x270 : is_ecall 14680851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x270 : decode_any 14680851 = Some (OpImm ALU_ADD 6 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x274 *)
Lemma RF_inflate_fast_x274 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x274)%Z)) : word) = Some 13898427. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x274 : is_ecall 13898427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x274 : decode_any 13898427 = Some (Op32 ALU_SLL 5 8 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x278 *)
Lemma RF_inflate_fast_x278 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x278)%Z)) : word) = Some 4294099603. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x278 : is_ecall 4294099603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x278 : decode_any 4294099603 = Some (OpImm ALU_XOR 5 5 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x27c *)
Lemma RF_inflate_fast_x27c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x27c)%Z)) : word) = Some 5730995. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x27c : is_ecall 5730995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x27c : decode_any 5730995 = Some (Op ALU_AND 5 14 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x280 *)
Lemma RF_inflate_fast_x280 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x280)%Z)) : word) = Some 14112563. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x280 : is_ecall 14112563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x280 : decode_any 14112563 = Some (Op ALU_SRL 14 14 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x284 *)
Lemma RF_inflate_fast_x284 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x284)%Z)) : word) = Some 28478899. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x284 : is_ecall 28478899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x284 : decode_any 28478899 = Some (Op ALU_ADD 27 5 27, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x288 *)
Lemma RF_inflate_fast_x288 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x288)%Z)) : word) = Some 1087866811. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x288 : is_ecall 1087866811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x288 : decode_any 1087866811 = Some (Op32 ALU_SUB 15 15 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x28c *)
Lemma RF_inflate_fast_x28c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x28c)%Z)) : word) = Some 15956067. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x28c : is_ecall 15956067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x28c : decode_any 15956067 = Some (Branch BC_GEU 6 15 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x290 *)
Lemma RF_inflate_fast_x290 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x290)%Z)) : word) = Some 62914671. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x290 : is_ecall 62914671 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x290 : decode_any 62914671 = Some (Jal 0 60, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x294 *)
Lemma RF_inflate_fast_x294 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x294)%Z)) : word) = Some 14680851. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x294 : is_ecall 14680851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x294 : decode_any 14680851 = Some (OpImm ALU_ADD 6 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x298 *)
Lemma RF_inflate_fast_x298 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x298)%Z)) : word) = Some 49506915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x298 : is_ecall 49506915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x298 : decode_any 49506915 = Some (Branch BC_LTU 6 15 52, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x29c *)
Lemma RF_inflate_fast_x29c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x29c)%Z)) : word) = Some 1574547. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x29c : is_ecall 1574547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x29c : decode_any 1574547 = Some (OpImm ALU_ADD 13 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2a0 *)
Lemma RF_inflate_fast_x2a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2a0)%Z)) : word) = Some 1395058787. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2a0 : is_ecall 1395058787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2a0 : decode_any 1395058787 = Some (Branch BC_LTU 13 18 1328, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2a4 *)
Lemma RF_inflate_fast_x2a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2a4)%Z)) : word) = Some 1384547939. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2a4 : is_ecall 1384547939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2a4 : decode_any 1384547939 = Some (Branch BC_EQ 13 8 1324, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2a8 *)
Lemma RF_inflate_fast_x2a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2a8)%Z)) : word) = Some 542339. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2a8 : is_ecall 542339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2a8 : decode_any 542339 = Some (Load SZ1 false 13 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2ac *)
Lemma RF_inflate_fast_x2ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2ac)%Z)) : word) = Some 1589891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2ac : is_ecall 1589891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2ac : decode_any 1589891 = Some (Load SZ1 false 5 16 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2b0 *)
Lemma RF_inflate_fast_x2b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2b0)%Z)) : word) = Some 2623507. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2b0 : is_ecall 2623507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2b0 : decode_any 2623507 = Some (OpImm ALU_ADD 16 16 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2b4 *)
Lemma RF_inflate_fast_x2b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2b4)%Z)) : word) = Some 8880915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2b4 : is_ecall 8880915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2b4 : decode_any 8880915 = Some (OpImm ALU_ADD 6 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2b8 *)
Lemma RF_inflate_fast_x2b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2b8)%Z)) : word) = Some 16160435. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2b8 : is_ecall 16160435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2b8 : decode_any 16160435 = Some (Op ALU_SLL 13 13 15, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2bc *)
Lemma RF_inflate_fast_x2bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2bc)%Z)) : word) = Some 6460083. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2bc : is_ecall 6460083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2bc : decode_any 6460083 = Some (Op ALU_SLL 5 5 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2c0 *)
Lemma RF_inflate_fast_x2c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2c0)%Z)) : word) = Some 15107763. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2c0 : is_ecall 15107763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2c0 : decode_any 15107763 = Some (Op ALU_ADD 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2c4 *)
Lemma RF_inflate_fast_x2c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2c4)%Z)) : word) = Some 5670707. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2c4 : is_ecall 5670707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2c4 : decode_any 5670707 = Some (Op ALU_ADD 14 13 5, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2c8 *)
Lemma RF_inflate_fast_x2c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2c8)%Z)) : word) = Some 17295251. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2c8 : is_ecall 17295251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2c8 : decode_any 17295251 = Some (OpImm ALU_OR 15 15 16, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2cc *)
Lemma RF_inflate_fast_x2cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2cc)%Z)) : word) = Some 50411139. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2cc : is_ecall 50411139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2cc : decode_any 50411139 = Some (Load SZ8 true 13 2 48, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2d0 *)
Lemma RF_inflate_fast_x2d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2d0)%Z)) : word) = Some 14120627. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2d0 : is_ecall 14120627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2d0 : decode_any 14120627 = Some (Op ALU_AND 13 14 13, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2d4 *)
Lemma RF_inflate_fast_x2d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2d4)%Z)) : word) = Some 2528915. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2d4 : is_ecall 2528915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2d4 : decode_any 2528915 = Some (ShiftImm ALU_SLL 13 13 2, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2d8 *)
Lemma RF_inflate_fast_x2d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2d8)%Z)) : word) = Some 32933555. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2d8 : is_ecall 32933555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2d8 : decode_any 32933555 = Some (Op ALU_ADD 13 13 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2dc *)
Lemma RF_inflate_fast_x2dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2dc)%Z)) : word) = Some 1341581923. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2dc : is_ecall 1341581923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2dc : decode_any 1341581923 = Some (Branch BC_LTU 13 31 1268, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2e0 *)
Lemma RF_inflate_fast_x2e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2e0)%Z)) : word) = Some 32518835. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2e0 : is_ecall 32518835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2e0 : decode_any 32518835 = Some (Op ALU_SLTU 5 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2e4 *)
Lemma RF_inflate_fast_x2e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2e4)%Z)) : word) = Some 1487635. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2e4 : is_ecall 1487635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2e4 : decode_any 1487635 = Some (OpImm ALU_SLTU 6 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2e8 *)
Lemma RF_inflate_fast_x2e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2e8)%Z)) : word) = Some 6472371. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2e8 : is_ecall 6472371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2e8 : decode_any 6472371 = Some (Op ALU_XOR 5 5 6, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2ec *)
Lemma RF_inflate_fast_x2ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2ec)%Z)) : word) = Some 1308787299. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2ec : is_ecall 1308787299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2ec : decode_any 1308787299 = Some (Branch BC_EQ 5 0 1252, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2f0 *)
Lemma RF_inflate_fast_x2f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2f0)%Z)) : word) = Some 1503891. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2f0 : is_ecall 1503891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2f0 : decode_any 1503891 = Some (OpImm ALU_AND 5 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2f4 *)
Lemma RF_inflate_fast_x2f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2f4)%Z)) : word) = Some 1275240035. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2f4 : is_ecall 1275240035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2f4 : decode_any 1275240035 = Some (Branch BC_NE 5 0 1244, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2f8 *)
Lemma RF_inflate_fast_x2f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2f8)%Z)) : word) = Some 1276087395. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2f8 : is_ecall 1276087395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2f8 : decode_any 1276087395 = Some (Branch BC_EQ 31 0 1240, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x2fc *)
Lemma RF_inflate_fast_x2fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x2fc)%Z)) : word) = Some 1491715. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x2fc : is_ecall 1491715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x2fc : decode_any 1491715 = Some (Load SZ1 false 6 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x300 *)
Lemma RF_inflate_fast_x300 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x300)%Z)) : word) = Some 1282009187. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x300 : is_ecall 1282009187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x300 : decode_any 1282009187 = Some (Branch BC_LTU 19 6 1232, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x304 *)
Lemma RF_inflate_fast_x304 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x304)%Z)) : word) = Some 443011. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x304 : is_ecall 443011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x304 : decode_any 443011 = Some (Load SZ1 false 5 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate_fast+0x308 *)
Lemma RF_inflate_fast_x308 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate_fast + 0x308)%Z)) : word) = Some 6772531. Proof. vm_refl. Qed.
Lemma RE_inflate_fast_x308 : is_ecall 6772531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_fast_x308 : decode_any 6772531 = Some (Op ALU_SRL 14 14 6, 4%Z). Proof. vm_refl. Qed.
End FXG.
