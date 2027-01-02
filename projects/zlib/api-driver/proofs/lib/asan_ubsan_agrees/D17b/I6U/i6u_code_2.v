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
   Style i6u (chunk 2 of 5): RF_<n> : fetch_word R_segs (w64 PC) = Some WORD; RE_<n> : is_ecall WORD = ..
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
(* inflate+0x177c *)
Lemma RF_inflate_x177c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x177c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x177c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x177c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1780 *)
Lemma RF_inflate_x1780 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1780)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1780 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1780 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1784 *)
Lemma RF_inflate_x1784 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1784)%Z)) : word) = Some 1644630243. Proof. vm_refl. Qed.
Lemma RE_inflate_x1784 : is_ecall 1644630243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1784 : decode_any 1644630243 = Some (Branch BC_NE 14 0 3616, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1788 *)
Lemma RF_inflate_x1788 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1788)%Z)) : word) = Some 100935203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1788 : is_ecall 100935203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1788 : decode_any 100935203 = Some (Store SZ4 8 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x178c *)
Lemma RF_inflate_x178c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x178c)%Z)) : word) = Some 4270884627. Proof. vm_refl. Qed.
Lemma RE_inflate_x178c : is_ecall 4270884627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x178c : decode_any 4270884627 = Some (OpImm ALU_ADD 14 1 4073, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1790 *)
Lemma RF_inflate_x1790 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1790)%Z)) : word) = Some 14951459. Proof. vm_refl. Qed.
Lemma RE_inflate_x1790 : is_ecall 14951459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1790 : decode_any 14951459 = Some (Store SZ4 8 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1794 *)
Lemma RF_inflate_x1794 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1794)%Z)) : word) = Some 396563. Proof. vm_refl. Qed.
Lemma RE_inflate_x1794 : is_ecall 396563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1794 : decode_any 396563 = Some (OpImm ALU_ADD 26 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1798 *)
Lemma RF_inflate_x1798 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1798)%Z)) : word) = Some 30688771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1798 : is_ecall 30688771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1798 : decode_any 30688771 = Some (Load SZ1 false 12 8 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x179c *)
Lemma RF_inflate_x179c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x179c)%Z)) : word) = Some 8812051. Proof. vm_refl. Qed.
Lemma RE_inflate_x179c : is_ecall 8812051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x179c : decode_any 8812051 = Some (OpImm ALU_AND 12 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17a0 *)
Lemma RF_inflate_x17a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17a0)%Z)) : word) = Some 33952355. Proof. vm_refl. Qed.
Lemma RE_inflate_x17a0 : is_ecall 33952355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17a0 : decode_any 33952355 = Some (Branch BC_NE 12 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17a4 *)
Lemma RF_inflate_x17a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17a4)%Z)) : word) = Some 58996227. Proof. vm_refl. Qed.
Lemma RE_inflate_x17a4 : is_ecall 58996227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17a4 : decode_any 58996227 = Some (Load SZ8 true 12 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17a8 *)
Lemma RF_inflate_x17a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17a8)%Z)) : word) = Some 772146787. Proof. vm_refl. Qed.
Lemma RE_inflate_x17a8 : is_ecall 772146787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17a8 : decode_any 772146787 = Some (Branch BC_EQ 12 0 748, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17ac *)
Lemma RF_inflate_x17ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17ac)%Z)) : word) = Some 7763347. Proof. vm_refl. Qed.
Lemma RE_inflate_x17ac : is_ecall 7763347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17ac : decode_any 7763347 = Some (OpImm ALU_AND 11 12 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17b0 *)
Lemma RF_inflate_x17b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17b0)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x17b0 : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17b0 : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17b4 *)
Lemma RF_inflate_x17b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17b4)%Z)) : word) = Some 146804847. Proof. vm_refl. Qed.
Lemma RE_inflate_x17b4 : is_ecall 146804847 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17b4 : decode_any 146804847 = Some (Jal 0 4236, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17b8 *)
Lemma RF_inflate_x17b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17b8)%Z)) : word) = Some 33960995. Proof. vm_refl. Qed.
Lemma RE_inflate_x17b8 : is_ecall 33960995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17b8 : decode_any 33960995 = Some (Store SZ8 12 0 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17bc *)
Lemma RF_inflate_x17bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17bc)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_x17bc : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17bc : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17c0 *)
Lemma RF_inflate_x17c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17c0)%Z)) : word) = Some 222298223. Proof. vm_refl. Qed.
Lemma RE_inflate_x17c0 : is_ecall 222298223 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17c0 : decode_any 222298223 = Some (Jal 0 212, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17c4 *)
Lemma RF_inflate_x17c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17c4)%Z)) : word) = Some 1477151971. Proof. vm_refl. Qed.
Lemma RE_inflate_x17c4 : is_ecall 1477151971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17c4 : decode_any 1477151971 = Some (Branch BC_EQ 23 0 3480, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17c8 *)
Lemma RF_inflate_x17c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17c8)%Z)) : word) = Some 857187. Proof. vm_refl. Qed.
Lemma RE_inflate_x17c8 : is_ecall 857187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17c8 : decode_any 857187 = Some (Branch BC_NE 26 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17cc *)
Lemma RF_inflate_x17cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17cc)%Z)) : word) = Some 121639023. Proof. vm_refl. Qed.
Lemma RE_inflate_x17cc : is_ecall 121639023 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17cc : decode_any 121639023 = Some (Jal 0 4212, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17d0 *)
Lemma RF_inflate_x17d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17d0)%Z)) : word) = Some 3475. Proof. vm_refl. Qed.
Lemma RE_inflate_x17d0 : is_ecall 3475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17d0 : decode_any 3475 = Some (OpImm ALU_ADD 27 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17d4 *)
Lemma RF_inflate_x17d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17d4)%Z)) : word) = Some 2707. Proof. vm_refl. Qed.
Lemma RE_inflate_x17d4 : is_ecall 2707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17d4 : decode_any 2707 = Some (OpImm ALU_ADD 21 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17d8 *)
Lemma RF_inflate_x17d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17d8)%Z)) : word) = Some 34313619. Proof. vm_refl. Qed.
Lemma RE_inflate_x17d8 : is_ecall 34313619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17d8 : decode_any 34313619 = Some (ShiftImm ALU_SLL 11 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17dc *)
Lemma RF_inflate_x17dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17dc)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_x17dc : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17dc : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17e0 *)
Lemma RF_inflate_x17e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17e0)%Z)) : word) = Some 4294789907. Proof. vm_refl. Qed.
Lemma RE_inflate_x17e0 : is_ecall 4294789907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17e0 : decode_any 4294789907 = Some (OpImm ALU_XOR 22 26 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17e4 *)
Lemma RF_inflate_x17e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17e4)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_x17e4 : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17e4 : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17e8 *)
Lemma RF_inflate_x17e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17e8)%Z)) : word) = Some 22770787. Proof. vm_refl. Qed.
Lemma RE_inflate_x17e8 : is_ecall 22770787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17e8 : decode_any 22770787 = Some (Branch BC_GEU 22 21 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17ec *)
Lemma RF_inflate_x17ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17ec)%Z)) : word) = Some 88084591. Proof. vm_refl. Qed.
Lemma RE_inflate_x17ec : is_ecall 88084591 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17ec : decode_any 88084591 = Some (Jal 0 4180, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17f0 *)
Lemma RF_inflate_x17f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17f0)%Z)) : word) = Some 58996355. Proof. vm_refl. Qed.
Lemma RE_inflate_x17f0 : is_ecall 58996355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17f0 : decode_any 58996355 = Some (Load SZ8 true 13 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17f4 *)
Lemma RF_inflate_x17f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17f4)%Z)) : word) = Some 674819. Proof. vm_refl. Qed.
Lemma RE_inflate_x17f4 : is_ecall 674819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17f4 : decode_any 674819 = Some (Load SZ1 false 24 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17f8 *)
Lemma RF_inflate_x17f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17f8)%Z)) : word) = Some 67535459. Proof. vm_refl. Qed.
Lemma RE_inflate_x17f8 : is_ecall 67535459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17f8 : decode_any 67535459 = Some (Branch BC_EQ 13 0 68, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x17fc *)
Lemma RF_inflate_x17fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x17fc)%Z)) : word) = Some 7796243. Proof. vm_refl. Qed.
Lemma RE_inflate_x17fc : is_ecall 7796243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x17fc : decode_any 7796243 = Some (OpImm ALU_AND 12 13 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1800 *)
Lemma RF_inflate_x1800 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1800)%Z)) : word) = Some 394339. Proof. vm_refl. Qed.
Lemma RE_inflate_x1800 : is_ecall 394339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1800 : decode_any 394339 = Some (Branch BC_EQ 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1804 *)
Lemma RF_inflate_x1804 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1804)%Z)) : word) = Some 62918767. Proof. vm_refl. Qed.
Lemma RE_inflate_x1804 : is_ecall 62918767 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1804 : decode_any 62918767 = Some (Jal 0 4156, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1808 *)
Lemma RF_inflate_x1808 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1808)%Z)) : word) = Some 42382851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1808 : is_ecall 42382851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1808 : decode_any 42382851 = Some (Load SZ8 true 12 13 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x180c *)
Lemma RF_inflate_x180c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x180c)%Z)) : word) = Some 33949795. Proof. vm_refl. Qed.
Lemma RE_inflate_x180c : is_ecall 33949795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x180c : decode_any 33949795 = Some (Branch BC_EQ 12 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1810 *)
Lemma RF_inflate_x1810 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1810)%Z)) : word) = Some 113534723. Proof. vm_refl. Qed.
Lemma RE_inflate_x1810 : is_ecall 113534723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1810 : decode_any 113534723 = Some (Load SZ4 false 14 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1814 *)
Lemma RF_inflate_x1814 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1814)%Z)) : word) = Some 50767491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1814 : is_ecall 50767491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1814 : decode_any 50767491 = Some (Load SZ4 true 13 13 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1818 *)
Lemma RF_inflate_x1818 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1818)%Z)) : word) = Some 460699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1818 : is_ecall 460699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1818 : decode_any 460699 = Some (OpImm32 15 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x181c *)
Lemma RF_inflate_x181c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x181c)%Z)) : word) = Some 47706211. Proof. vm_refl. Qed.
Lemma RE_inflate_x181c : is_ecall 47706211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x181c : decode_any 47706211 = Some (Branch BC_GEU 15 13 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1820 *)
Lemma RF_inflate_x1820 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1820)%Z)) : word) = Some 1509011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1820 : is_ecall 1509011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1820 : decode_any 1509011 = Some (OpImm ALU_ADD 13 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1824 *)
Lemma RF_inflate_x1824 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1824)%Z)) : word) = Some 4294330259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1824 : is_ecall 4294330259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1824 : decode_any 4294330259 = Some (OpImm ALU_XOR 15 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1828 *)
Lemma RF_inflate_x1828 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1828)%Z)) : word) = Some 114566691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1828 : is_ecall 114566691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1828 : decode_any 114566691 = Some (Store SZ4 8 13 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x182c *)
Lemma RF_inflate_x182c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x182c)%Z)) : word) = Some 15201379. Proof. vm_refl. Qed.
Lemma RE_inflate_x182c : is_ecall 15201379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x182c : decode_any 15201379 = Some (Branch BC_GEU 15 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1830 *)
Lemma RF_inflate_x1830 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1830)%Z)) : word) = Some 16781423. Proof. vm_refl. Qed.
Lemma RE_inflate_x1830 : is_ecall 16781423 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1830 : decode_any 16781423 = Some (Jal 0 4112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1834 *)
Lemma RF_inflate_x1834 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1834)%Z)) : word) = Some 15074867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1834 : is_ecall 15074867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1834 : decode_any 15074867 = Some (Op ALU_ADD 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1838 *)
Lemma RF_inflate_x1838 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1838)%Z)) : word) = Some 25559075. Proof. vm_refl. Qed.
Lemma RE_inflate_x1838 : is_ecall 25559075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1838 : decode_any 25559075 = Some (Store SZ1 12 24 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x183c *)
Lemma RF_inflate_x183c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x183c)%Z)) : word) = Some 1739411. Proof. vm_refl. Qed.
Lemma RE_inflate_x183c : is_ecall 1739411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x183c : decode_any 1739411 = Some (OpImm ALU_ADD 21 21 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1840 *)
Lemma RF_inflate_x1840 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1840)%Z)) : word) = Some 1706515. Proof. vm_refl. Qed.
Lemma RE_inflate_x1840 : is_ecall 1706515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1840 : decode_any 1706515 = Some (OpImm ALU_ADD 20 20 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1844 *)
Lemma RF_inflate_x1844 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1844)%Z)) : word) = Some 1936795. Proof. vm_refl. Qed.
Lemma RE_inflate_x1844 : is_ecall 1936795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1844 : decode_any 1936795 = Some (OpImm32 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1848 *)
Lemma RF_inflate_x1848 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1848)%Z)) : word) = Some 787555. Proof. vm_refl. Qed.
Lemma RE_inflate_x1848 : is_ecall 787555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1848 : decode_any 787555 = Some (Branch BC_EQ 24 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x184c *)
Lemma RF_inflate_x184c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x184c)%Z)) : word) = Some 4173000419. Proof. vm_refl. Qed.
Lemma RE_inflate_x184c : is_ecall 4173000419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x184c : decode_any 4173000419 = Some (Branch BC_LTU 21 11 8092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1850 *)
Lemma RF_inflate_x1850 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1850)%Z)) : word) = Some 30688643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1850 : is_ecall 30688643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1850 : decode_any 30688643 = Some (Load SZ1 false 11 8 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1854 *)
Lemma RF_inflate_x1854 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1854)%Z)) : word) = Some 2487699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1854 : is_ecall 2487699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1854 : decode_any 2487699 = Some (OpImm ALU_AND 11 11 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1858 *)
Lemma RF_inflate_x1858 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1858)%Z)) : word) = Some 33917027. Proof. vm_refl. Qed.
Lemma RE_inflate_x1858 : is_ecall 33917027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1858 : decode_any 33917027 = Some (Branch BC_EQ 11 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x185c *)
Lemma RF_inflate_x185c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x185c)%Z)) : word) = Some 17057155. Proof. vm_refl. Qed.
Lemma RE_inflate_x185c : is_ecall 17057155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x185c : decode_any 17057155 = Some (Load SZ1 false 11 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1860 *)
Lemma RF_inflate_x1860 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1860)%Z)) : word) = Some 4584851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1860 : is_ecall 4584851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1860 : decode_any 4584851 = Some (OpImm ALU_AND 11 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1864 *)
Lemma RF_inflate_x1864 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1864)%Z)) : word) = Some 33915491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1864 : is_ecall 33915491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1864 : decode_any 33915491 = Some (Branch BC_EQ 11 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1868 *)
Lemma RF_inflate_x1868 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1868)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1868 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1868 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x186c *)
Lemma RF_inflate_x186c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x186c)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x186c : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x186c : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1870 *)
Lemma RF_inflate_x1870 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1870)%Z)) : word) = Some 886291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1870 : is_ecall 886291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1870 : decode_any 886291 = Some (OpImm ALU_ADD 12 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1874 *)
Lemma RF_inflate_x1874 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1874)%Z)) : word) = Some 4220485871. Proof. vm_refl. Qed.
Lemma RE_inflate_x1874 : is_ecall 4220485871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1874 : decode_any 4220485871 = Some (Jal 1 2066360, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1878 *)
Lemma RF_inflate_x1878 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1878)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1878 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1878 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x187c *)
Lemma RF_inflate_x187c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x187c)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x187c : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x187c : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1880 *)
Lemma RF_inflate_x1880 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1880)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1880 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1880 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1884 *)
Lemma RF_inflate_x1884 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1884)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1884 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1884 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1888 *)
Lemma RF_inflate_x1888 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1888)%Z)) : word) = Some 2069589219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1888 : is_ecall 2069589219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1888 : decode_any 2069589219 = Some (Branch BC_LTU 22 21 4024, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x188c *)
Lemma RF_inflate_x188c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x188c)%Z)) : word) = Some 1242305763. Proof. vm_refl. Qed.
Lemma RE_inflate_x188c : is_ecall 1242305763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x188c : decode_any 1242305763 = Some (Branch BC_NE 24 0 3240, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1890 *)
Lemma RF_inflate_x1890 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1890)%Z)) : word) = Some 1102810043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1890 : is_ecall 1102810043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1890 : decode_any 1102810043 = Some (Op32 ALU_SUB 23 23 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1894 *)
Lemma RF_inflate_x1894 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1894)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1894 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1894 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1898 *)
Lemma RF_inflate_x1898 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1898)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1898 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1898 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x189c *)
Lemma RF_inflate_x189c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x189c)%Z)) : word) = Some 100935203. Proof. vm_refl. Qed.
Lemma RE_inflate_x189c : is_ecall 100935203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x189c : decode_any 100935203 = Some (Store SZ4 8 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18a0 *)
Lemma RF_inflate_x18a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18a0)%Z)) : word) = Some 4271932947. Proof. vm_refl. Qed.
Lemma RE_inflate_x18a0 : is_ecall 4271932947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18a0 : decode_any 4271932947 = Some (OpImm ALU_ADD 12 1 4074, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18a4 *)
Lemma RF_inflate_x18a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18a4)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x18a4 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18a4 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18a8 *)
Lemma RF_inflate_x18a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18a8)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x18a8 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18a8 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18ac *)
Lemma RF_inflate_x18ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18ac)%Z)) : word) = Some 30688771. Proof. vm_refl. Qed.
Lemma RE_inflate_x18ac : is_ecall 30688771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18ac : decode_any 30688771 = Some (Load SZ1 false 12 8 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18b0 *)
Lemma RF_inflate_x18b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18b0)%Z)) : word) = Some 17200659. Proof. vm_refl. Qed.
Lemma RE_inflate_x18b0 : is_ecall 17200659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18b0 : decode_any 17200659 = Some (OpImm ALU_AND 12 12 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18b4 *)
Lemma RF_inflate_x18b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18b4)%Z)) : word) = Some 33951843. Proof. vm_refl. Qed.
Lemma RE_inflate_x18b4 : is_ecall 33951843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18b4 : decode_any 33951843 = Some (Branch BC_NE 12 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18b8 *)
Lemma RF_inflate_x18b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18b8)%Z)) : word) = Some 58996099. Proof. vm_refl. Qed.
Lemma RE_inflate_x18b8 : is_ecall 58996099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18b8 : decode_any 58996099 = Some (Load SZ8 true 11 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18bc *)
Lemma RF_inflate_x18bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18bc)%Z)) : word) = Some 362595. Proof. vm_refl. Qed.
Lemma RE_inflate_x18bc : is_ecall 362595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18bc : decode_any 362595 = Some (Branch BC_EQ 11 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18c0 *)
Lemma RF_inflate_x18c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18c0)%Z)) : word) = Some 7730707. Proof. vm_refl. Qed.
Lemma RE_inflate_x18c0 : is_ecall 7730707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18c0 : decode_any 7730707 = Some (OpImm ALU_AND 12 11 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18c4 *)
Lemma RF_inflate_x18c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18c4)%Z)) : word) = Some 1980112611. Proof. vm_refl. Qed.
Lemma RE_inflate_x18c4 : is_ecall 1980112611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18c4 : decode_any 1980112611 = Some (Branch BC_NE 12 0 3964, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18c8 *)
Lemma RF_inflate_x18c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18c8)%Z)) : word) = Some 33930275. Proof. vm_refl. Qed.
Lemma RE_inflate_x18c8 : is_ecall 33930275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18c8 : decode_any 33930275 = Some (Store SZ8 11 0 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18cc *)
Lemma RF_inflate_x18cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18cc)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_x18cc : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18cc : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18d0 *)
Lemma RF_inflate_x18d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18d0)%Z)) : word) = Some 205521007. Proof. vm_refl. Qed.
Lemma RE_inflate_x18d0 : is_ecall 205521007 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18d0 : decode_any 205521007 = Some (Jal 0 196, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18d4 *)
Lemma RF_inflate_x18d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18d4)%Z)) : word) = Some 1208714467. Proof. vm_refl. Qed.
Lemma RE_inflate_x18d4 : is_ecall 1208714467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18d4 : decode_any 1208714467 = Some (Branch BC_EQ 23 0 3208, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18d8 *)
Lemma RF_inflate_x18d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18d8)%Z)) : word) = Some 1980564707. Proof. vm_refl. Qed.
Lemma RE_inflate_x18d8 : is_ecall 1980564707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18d8 : decode_any 1980564707 = Some (Branch BC_EQ 26 0 3944, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18dc *)
Lemma RF_inflate_x18dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18dc)%Z)) : word) = Some 3475. Proof. vm_refl. Qed.
Lemma RE_inflate_x18dc : is_ecall 3475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18dc : decode_any 3475 = Some (OpImm ALU_ADD 27 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18e0 *)
Lemma RF_inflate_x18e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18e0)%Z)) : word) = Some 2707. Proof. vm_refl. Qed.
Lemma RE_inflate_x18e0 : is_ecall 2707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18e0 : decode_any 2707 = Some (OpImm ALU_ADD 21 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18e4 *)
Lemma RF_inflate_x18e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18e4)%Z)) : word) = Some 34313619. Proof. vm_refl. Qed.
Lemma RE_inflate_x18e4 : is_ecall 34313619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18e4 : decode_any 34313619 = Some (ShiftImm ALU_SLL 11 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18e8 *)
Lemma RF_inflate_x18e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18e8)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_x18e8 : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18e8 : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18ec *)
Lemma RF_inflate_x18ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18ec)%Z)) : word) = Some 4294789907. Proof. vm_refl. Qed.
Lemma RE_inflate_x18ec : is_ecall 4294789907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18ec : decode_any 4294789907 = Some (OpImm ALU_XOR 22 26 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18f0 *)
Lemma RF_inflate_x18f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18f0)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_x18f0 : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18f0 : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18f4 *)
Lemma RF_inflate_x18f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18f4)%Z)) : word) = Some 1968924387. Proof. vm_refl. Qed.
Lemma RE_inflate_x18f4 : is_ecall 1968924387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18f4 : decode_any 1968924387 = Some (Branch BC_LTU 22 21 3916, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18f8 *)
Lemma RF_inflate_x18f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18f8)%Z)) : word) = Some 58996355. Proof. vm_refl. Qed.
Lemma RE_inflate_x18f8 : is_ecall 58996355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18f8 : decode_any 58996355 = Some (Load SZ8 true 13 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x18fc *)
Lemma RF_inflate_x18fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x18fc)%Z)) : word) = Some 674819. Proof. vm_refl. Qed.
Lemma RE_inflate_x18fc : is_ecall 674819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x18fc : decode_any 674819 = Some (Load SZ1 false 24 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1900 *)
Lemma RF_inflate_x1900 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1900)%Z)) : word) = Some 33984099. Proof. vm_refl. Qed.
Lemma RE_inflate_x1900 : is_ecall 33984099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1900 : decode_any 33984099 = Some (Branch BC_EQ 13 0 60, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1904 *)
Lemma RF_inflate_x1904 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1904)%Z)) : word) = Some 7796243. Proof. vm_refl. Qed.
Lemma RE_inflate_x1904 : is_ecall 7796243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1904 : decode_any 7796243 = Some (OpImm ALU_AND 12 13 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1908 *)
Lemma RF_inflate_x1908 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1908)%Z)) : word) = Some 1913003235. Proof. vm_refl. Qed.
Lemma RE_inflate_x1908 : is_ecall 1913003235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1908 : decode_any 1913003235 = Some (Branch BC_NE 12 0 3896, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x190c *)
Lemma RF_inflate_x190c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x190c)%Z)) : word) = Some 59160067. Proof. vm_refl. Qed.
Lemma RE_inflate_x190c : is_ecall 59160067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x190c : decode_any 59160067 = Some (Load SZ8 true 12 13 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1910 *)
Lemma RF_inflate_x1910 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1910)%Z)) : word) = Some 33949283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1910 : is_ecall 33949283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1910 : decode_any 33949283 = Some (Branch BC_EQ 12 0 44, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1914 *)
Lemma RF_inflate_x1914 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1914)%Z)) : word) = Some 113534723. Proof. vm_refl. Qed.
Lemma RE_inflate_x1914 : is_ecall 113534723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1914 : decode_any 113534723 = Some (Load SZ4 false 14 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1918 *)
Lemma RF_inflate_x1918 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1918)%Z)) : word) = Some 67544707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1918 : is_ecall 67544707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1918 : decode_any 67544707 = Some (Load SZ4 true 13 13 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x191c *)
Lemma RF_inflate_x191c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x191c)%Z)) : word) = Some 460699. Proof. vm_refl. Qed.
Lemma RE_inflate_x191c : is_ecall 460699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x191c : decode_any 460699 = Some (OpImm32 15 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1920 *)
Lemma RF_inflate_x1920 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1920)%Z)) : word) = Some 14155363. Proof. vm_refl. Qed.
Lemma RE_inflate_x1920 : is_ecall 14155363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1920 : decode_any 14155363 = Some (Branch BC_GEU 15 13 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1924 *)
Lemma RF_inflate_x1924 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1924)%Z)) : word) = Some 1509011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1924 : is_ecall 1509011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1924 : decode_any 1509011 = Some (OpImm ALU_ADD 13 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1928 *)
Lemma RF_inflate_x1928 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1928)%Z)) : word) = Some 4294330259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1928 : is_ecall 4294330259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1928 : decode_any 4294330259 = Some (OpImm ALU_XOR 15 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x192c *)
Lemma RF_inflate_x192c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x192c)%Z)) : word) = Some 114566691. Proof. vm_refl. Qed.
Lemma RE_inflate_x192c : is_ecall 114566691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x192c : decode_any 114566691 = Some (Store SZ4 8 13 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1930 *)
Lemma RF_inflate_x1930 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1930)%Z)) : word) = Some 1894246627. Proof. vm_refl. Qed.
Lemma RE_inflate_x1930 : is_ecall 1894246627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1930 : decode_any 1894246627 = Some (Branch BC_LTU 15 14 3856, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1934 *)
Lemma RF_inflate_x1934 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1934)%Z)) : word) = Some 15074867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1934 : is_ecall 15074867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1934 : decode_any 15074867 = Some (Op ALU_ADD 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1938 *)
Lemma RF_inflate_x1938 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1938)%Z)) : word) = Some 25559075. Proof. vm_refl. Qed.
Lemma RE_inflate_x1938 : is_ecall 25559075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1938 : decode_any 25559075 = Some (Store SZ1 12 24 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x193c *)
Lemma RF_inflate_x193c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x193c)%Z)) : word) = Some 1739411. Proof. vm_refl. Qed.
Lemma RE_inflate_x193c : is_ecall 1739411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x193c : decode_any 1739411 = Some (OpImm ALU_ADD 21 21 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1940 *)
Lemma RF_inflate_x1940 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1940)%Z)) : word) = Some 1706515. Proof. vm_refl. Qed.
Lemma RE_inflate_x1940 : is_ecall 1706515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1940 : decode_any 1706515 = Some (OpImm ALU_ADD 20 20 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1944 *)
Lemma RF_inflate_x1944 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1944)%Z)) : word) = Some 1936795. Proof. vm_refl. Qed.
Lemma RE_inflate_x1944 : is_ecall 1936795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1944 : decode_any 1936795 = Some (OpImm32 27 27 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1948 *)
Lemma RF_inflate_x1948 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1948)%Z)) : word) = Some 787555. Proof. vm_refl. Qed.
Lemma RE_inflate_x1948 : is_ecall 787555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1948 : decode_any 787555 = Some (Branch BC_EQ 24 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x194c *)
Lemma RF_inflate_x194c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x194c)%Z)) : word) = Some 4206552291. Proof. vm_refl. Qed.
Lemma RE_inflate_x194c : is_ecall 4206552291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x194c : decode_any 4206552291 = Some (Branch BC_LTU 21 11 8104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1950 *)
Lemma RF_inflate_x1950 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1950)%Z)) : word) = Some 30688643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1950 : is_ecall 30688643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1950 : decode_any 30688643 = Some (Load SZ1 false 11 8 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1954 *)
Lemma RF_inflate_x1954 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1954)%Z)) : word) = Some 2487699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1954 : is_ecall 2487699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1954 : decode_any 2487699 = Some (OpImm ALU_AND 11 11 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1958 *)
Lemma RF_inflate_x1958 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1958)%Z)) : word) = Some 33917027. Proof. vm_refl. Qed.
Lemma RE_inflate_x1958 : is_ecall 33917027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1958 : decode_any 33917027 = Some (Branch BC_EQ 11 0 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x195c *)
Lemma RF_inflate_x195c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x195c)%Z)) : word) = Some 17057155. Proof. vm_refl. Qed.
Lemma RE_inflate_x195c : is_ecall 17057155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x195c : decode_any 17057155 = Some (Load SZ1 false 11 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1960 *)
Lemma RF_inflate_x1960 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1960)%Z)) : word) = Some 4584851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1960 : is_ecall 4584851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1960 : decode_any 4584851 = Some (OpImm ALU_AND 11 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1964 *)
Lemma RF_inflate_x1964 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1964)%Z)) : word) = Some 33915491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1964 : is_ecall 33915491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1964 : decode_any 33915491 = Some (Branch BC_EQ 11 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1968 *)
Lemma RF_inflate_x1968 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1968)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1968 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1968 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x196c *)
Lemma RF_inflate_x196c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x196c)%Z)) : word) = Some 853395. Proof. vm_refl. Qed.
Lemma RE_inflate_x196c : is_ecall 853395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x196c : decode_any 853395 = Some (OpImm ALU_ADD 11 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1970 *)
Lemma RF_inflate_x1970 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1970)%Z)) : word) = Some 886291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1970 : is_ecall 886291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1970 : decode_any 886291 = Some (OpImm ALU_ADD 12 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1974 *)
Lemma RF_inflate_x1974 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1974)%Z)) : word) = Some 3952050415. Proof. vm_refl. Qed.
Lemma RE_inflate_x1974 : is_ecall 3952050415 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1974 : decode_any 3952050415 = Some (Jal 1 2066104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1978 *)
Lemma RF_inflate_x1978 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1978)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1978 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1978 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x197c *)
Lemma RF_inflate_x197c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x197c)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x197c : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x197c : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1980 *)
Lemma RF_inflate_x1980 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1980)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1980 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1980 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1984 *)
Lemma RF_inflate_x1984 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1984)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1984 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1984 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1988 *)
Lemma RF_inflate_x1988 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1988)%Z)) : word) = Some 1801153763. Proof. vm_refl. Qed.
Lemma RE_inflate_x1988 : is_ecall 1801153763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1988 : decode_any 1801153763 = Some (Branch BC_LTU 22 21 3768, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x198c *)
Lemma RF_inflate_x198c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x198c)%Z)) : word) = Some 973870307. Proof. vm_refl. Qed.
Lemma RE_inflate_x198c : is_ecall 973870307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x198c : decode_any 973870307 = Some (Branch BC_NE 24 0 2984, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1990 *)
Lemma RF_inflate_x1990 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1990)%Z)) : word) = Some 1102810043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1990 : is_ecall 1102810043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1990 : decode_any 1102810043 = Some (Op32 ALU_SUB 23 23 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1994 *)
Lemma RF_inflate_x1994 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1994)%Z)) : word) = Some 4272981395. Proof. vm_refl. Qed.
Lemma RE_inflate_x1994 : is_ecall 4272981395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1994 : decode_any 4272981395 = Some (OpImm ALU_ADD 11 1 4075, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1998 *)
Lemma RF_inflate_x1998 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1998)%Z)) : word) = Some 11805731. Proof. vm_refl. Qed.
Lemma RE_inflate_x1998 : is_ecall 11805731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1998 : decode_any 11805731 = Some (Store SZ4 8 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x199c *)
Lemma RF_inflate_x199c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x199c)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x199c : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x199c : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19a0 *)
Lemma RF_inflate_x19a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19a0)%Z)) : word) = Some 29648259. Proof. vm_refl. Qed.
Lemma RE_inflate_x19a0 : is_ecall 29648259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19a0 : decode_any 29648259 = Some (Load SZ4 false 11 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19a4 *)
Lemma RF_inflate_x19a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19a4)%Z)) : word) = Some 537261587. Proof. vm_refl. Qed.
Lemma RE_inflate_x19a4 : is_ecall 537261587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19a4 : decode_any 537261587 = Some (OpImm ALU_AND 12 11 512, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19a8 *)
Lemma RF_inflate_x19a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19a8)%Z)) : word) = Some 134613091. Proof. vm_refl. Qed.
Lemma RE_inflate_x19a8 : is_ecall 134613091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19a8 : decode_any 134613091 = Some (Branch BC_EQ 12 0 144, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19ac *)
Lemma RF_inflate_x19ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19ac)%Z)) : word) = Some 15730195. Proof. vm_refl. Qed.
Lemma RE_inflate_x19ac : is_ecall 15730195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19ac : decode_any 15730195 = Some (OpImm ALU_ADD 12 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19b0 *)
Lemma RF_inflate_x19b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19b0)%Z)) : word) = Some 87452771. Proof. vm_refl. Qed.
Lemma RE_inflate_x19b0 : is_ecall 87452771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19b0 : decode_any 87452771 = Some (Branch BC_LTU 12 19 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19b4 *)
Lemma RF_inflate_x19b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19b4)%Z)) : word) = Some 853651. Proof. vm_refl. Qed.
Lemma RE_inflate_x19b4 : is_ecall 853651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19b4 : decode_any 853651 = Some (OpImm ALU_ADD 13 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19b8 *)
Lemma RF_inflate_x19b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19b8)%Z)) : word) = Some 624403. Proof. vm_refl. Qed.
Lemma RE_inflate_x19b8 : is_ecall 624403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19b8 : decode_any 624403 = Some (OpImm ALU_ADD 14 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19bc *)
Lemma RF_inflate_x19bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19bc)%Z)) : word) = Some 624787. Proof. vm_refl. Qed.
Lemma RE_inflate_x19bc : is_ecall 624787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19bc : decode_any 624787 = Some (OpImm ALU_ADD 17 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19c0 *)
Lemma RF_inflate_x19c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19c0)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x19c0 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19c0 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19c4 *)
Lemma RF_inflate_x19c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19c4)%Z)) : word) = Some 852627. Proof. vm_refl. Qed.
Lemma RE_inflate_x19c4 : is_ecall 852627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19c4 : decode_any 852627 = Some (OpImm ALU_ADD 5 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19c8 *)
Lemma RF_inflate_x19c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19c8)%Z)) : word) = Some 570821347. Proof. vm_refl. Qed.
Lemma RE_inflate_x19c8 : is_ecall 570821347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19c8 : decode_any 570821347 = Some (Branch BC_EQ 12 0 2612, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19cc *)
Lemma RF_inflate_x19cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19cc)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_inflate_x19cc : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19cc : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19d0 *)
Lemma RF_inflate_x19d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19d0)%Z)) : word) = Some 2099091. Proof. vm_refl. Qed.
Lemma RE_inflate_x19d0 : is_ecall 2099091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19d0 : decode_any 2099091 = Some (OpImm ALU_ADD 15 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19d4 *)
Lemma RF_inflate_x19d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19d4)%Z)) : word) = Some 1727456995. Proof. vm_refl. Qed.
Lemma RE_inflate_x19d4 : is_ecall 1727456995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19d4 : decode_any 1727456995 = Some (Branch BC_LTU 13 15 3692, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19d8 *)
Lemma RF_inflate_x19d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19d8)%Z)) : word) = Some 559123. Proof. vm_refl. Qed.
Lemma RE_inflate_x19d8 : is_ecall 559123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19d8 : decode_any 559123 = Some (OpImm ALU_ADD 16 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19dc *)
Lemma RF_inflate_x19dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19dc)%Z)) : word) = Some 1214355. Proof. vm_refl. Qed.
Lemma RE_inflate_x19dc : is_ecall 1214355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19dc : decode_any 1214355 = Some (OpImm ALU_ADD 15 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19e0 *)
Lemma RF_inflate_x19e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19e0)%Z)) : word) = Some 180867. Proof. vm_refl. Qed.
Lemma RE_inflate_x19e0 : is_ecall 180867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19e0 : decode_any 180867 = Some (Load SZ1 false 5 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19e4 *)
Lemma RF_inflate_x19e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19e4)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x19e4 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19e4 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19e8 *)
Lemma RF_inflate_x19e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19e8)%Z)) : word) = Some 8947859. Proof. vm_refl. Qed.
Lemma RE_inflate_x19e8 : is_ecall 8947859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19e8 : decode_any 8947859 = Some (OpImm ALU_ADD 17 17 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19ec *)
Lemma RF_inflate_x19ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19ec)%Z)) : word) = Some 8389395. Proof. vm_refl. Qed.
Lemma RE_inflate_x19ec : is_ecall 8389395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19ec : decode_any 8389395 = Some (OpImm ALU_ADD 6 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19f0 *)
Lemma RF_inflate_x19f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19f0)%Z)) : word) = Some 16945843. Proof. vm_refl. Qed.
Lemma RE_inflate_x19f0 : is_ecall 16945843 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19f0 : decode_any 16945843 = Some (Op ALU_SLL 5 5 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19f4 *)
Lemma RF_inflate_x19f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19f4)%Z)) : word) = Some 26381491. Proof. vm_refl. Qed.
Lemma RE_inflate_x19f4 : is_ecall 26381491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19f4 : decode_any 26381491 = Some (Op ALU_ADD 25 5 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19f8 *)
Lemma RF_inflate_x19f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19f8)%Z)) : word) = Some 8849179. Proof. vm_refl. Qed.
Lemma RE_inflate_x19f8 : is_ecall 8849179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19f8 : decode_any 8849179 = Some (OpImm32 14 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x19fc *)
Lemma RF_inflate_x19fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x19fc)%Z)) : word) = Some 492179. Proof. vm_refl. Qed.
Lemma RE_inflate_x19fc : is_ecall 492179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x19fc : decode_any 492179 = Some (OpImm ALU_ADD 5 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a00 *)
Lemma RF_inflate_x1a00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a00)%Z)) : word) = Some 4234700003. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a00 : is_ecall 4234700003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a00 : decode_any 4234700003 = Some (Branch BC_LTU 16 6 8136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a04 *)
Lemma RF_inflate_x1a04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a04)%Z)) : word) = Some 16777327. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a04 : is_ecall 16777327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a04 : decode_any 16777327 = Some (Jal 0 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a08 *)
Lemma RF_inflate_x1a08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a08)%Z)) : word) = Some 853907. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a08 : is_ecall 853907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a08 : decode_any 853907 = Some (OpImm ALU_ADD 15 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a0c *)
Lemma RF_inflate_x1a0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a0c)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a0c : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a0c : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a10 *)
Lemma RF_inflate_x1a10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a10)%Z)) : word) = Some 624403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a10 : is_ecall 624403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a10 : decode_any 624403 = Some (OpImm ALU_ADD 14 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a14 *)
Lemma RF_inflate_x1a14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a14)%Z)) : word) = Some 17057411. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a14 : is_ecall 17057411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a14 : decode_any 17057411 = Some (Load SZ1 false 13 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a18 *)
Lemma RF_inflate_x1a18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a18)%Z)) : word) = Some 4650643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a18 : is_ecall 4650643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a18 : decode_any 4650643 = Some (OpImm ALU_AND 13 13 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a1c *)
Lemma RF_inflate_x1a1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a1c)%Z)) : word) = Some 427619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a1c : is_ecall 427619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a1c : decode_any 427619 = Some (Branch BC_EQ 13 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a20 *)
Lemma RF_inflate_x1a20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a20)%Z)) : word) = Some 42227331. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a20 : is_ecall 42227331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a20 : decode_any 42227331 = Some (Load SZ2 false 13 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a24 *)
Lemma RF_inflate_x1a24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a24)%Z)) : word) = Some 115121251. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a24 : is_ecall 115121251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a24 : decode_any 115121251 = Some (Branch BC_NE 25 13 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a28 *)
Lemma RF_inflate_x1a28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a28)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a28 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a28 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a2c *)
Lemma RF_inflate_x1a2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a2c)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a2c : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a2c : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a30 *)
Lemma RF_inflate_x1a30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a30)%Z)) : word) = Some 494867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a30 : is_ecall 494867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a30 : decode_any 494867 = Some (OpImm ALU_ADD 26 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a34 *)
Lemma RF_inflate_x1a34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a34)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a34 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a34 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a38 *)
Lemma RF_inflate_x1a38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a38)%Z)) : word) = Some 58995971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a38 : is_ecall 58995971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a38 : decode_any 58995971 = Some (Load SZ8 true 10 8 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a3c *)
Lemma RF_inflate_x1a3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a3c)%Z)) : word) = Some 33882211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a3c : is_ecall 33882211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a3c : decode_any 33882211 = Some (Branch BC_EQ 10 0 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a40 *)
Lemma RF_inflate_x1a40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a40)%Z)) : word) = Some 7697939. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a40 : is_ecall 7697939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a40 : decode_any 7697939 = Some (OpImm ALU_AND 12 10 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a44 *)
Lemma RF_inflate_x1a44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a44)%Z)) : word) = Some 1577459427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a44 : is_ecall 1577459427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a44 : decode_any 1577459427 = Some (Branch BC_NE 12 0 3580, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a48 *)
Lemma RF_inflate_x1a48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a48)%Z)) : word) = Some 56989075. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a48 : is_ecall 56989075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a48 : decode_any 56989075 = Some (ShiftImm ALU_SLL 11 11 54, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a4c *)
Lemma RF_inflate_x1a4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a4c)%Z)) : word) = Some 1050131. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a4c : is_ecall 1050131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a4c : decode_any 1050131 = Some (OpImm ALU_ADD 12 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a50 *)
Lemma RF_inflate_x1a50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a50)%Z)) : word) = Some 66442643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a50 : is_ecall 66442643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a50 : decode_any 66442643 = Some (ShiftImm ALU_SRL 11 11 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a54 *)
Lemma RF_inflate_x1a54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a54)%Z)) : word) = Some 78979619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a54 : is_ecall 78979619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a54 : decode_any 78979619 = Some (Store SZ4 10 11 68, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a58 *)
Lemma RF_inflate_x1a58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a58)%Z)) : word) = Some 80028707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a58 : is_ecall 80028707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a58 : decode_any 80028707 = Some (Store SZ4 10 12 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a5c *)
Lemma RF_inflate_x1a5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a5c)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a5c : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a5c : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a60 *)
Lemma RF_inflate_x1a60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a60)%Z)) : word) = Some 1427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a60 : is_ecall 1427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a60 : decode_any 1427 = Some (OpImm ALU_ADD 11 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a64 *)
Lemma RF_inflate_x1a64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a64)%Z)) : word) = Some 1555. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a64 : is_ecall 1555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a64 : decode_any 1555 = Some (OpImm ALU_ADD 12 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a68 *)
Lemma RF_inflate_x1a68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a68)%Z)) : word) = Some 3696197871. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a68 : is_ecall 3696197871 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a68 : decode_any 3696197871 = Some (Jal 1 2065860, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a6c *)
Lemma RF_inflate_x1a6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a6c)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a6c : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a6c : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a70 *)
Lemma RF_inflate_x1a70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a70)%Z)) : word) = Some 329107. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a70 : is_ecall 329107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a70 : decode_any 329107 = Some (OpImm ALU_ADD 11 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a74 *)
Lemma RF_inflate_x1a74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a74)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a74 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a74 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a78 *)
Lemma RF_inflate_x1a78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a78)%Z)) : word) = Some 4276127251. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a78 : is_ecall 4276127251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a78 : decode_any 4276127251 = Some (OpImm ALU_ADD 12 1 4078, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a7c *)
Lemma RF_inflate_x1a7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a7c)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a7c : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a7c : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a80 *)
Lemma RF_inflate_x1a80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a80)%Z)) : word) = Some 45364259. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a80 : is_ecall 45364259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a80 : decode_any 45364259 = Some (Store SZ8 8 11 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a84 *)
Lemma RF_inflate_x1a84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a84)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a84 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a84 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a88 *)
Lemma RF_inflate_x1a88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a88)%Z)) : word) = Some 112799779. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a88 : is_ecall 112799779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a88 : decode_any 112799779 = Some (Store SZ8 18 11 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a8c *)
Lemma RF_inflate_x1a8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a8c)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a8c : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a8c : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a90 *)
Lemma RF_inflate_x1a90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a90)%Z)) : word) = Some 3994017903. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a90 : is_ecall 3994017903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a90 : decode_any 3994017903 = Some (Jal 0 2090720, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a94 *)
Lemma RF_inflate_x1a94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a94)%Z)) : word) = Some 854547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a94 : is_ecall 854547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a94 : decode_any 854547 = Some (OpImm ALU_ADD 20 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a98 *)
Lemma RF_inflate_x1a98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a98)%Z)) : word) = Some 3764383855. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a98 : is_ecall 3764383855 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a98 : decode_any 3764383855 = Some (Jal 0 2096644, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1a9c *)
Lemma RF_inflate_x1a9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1a9c)%Z)) : word) = Some 4294890903. Proof. vm_refl. Qed.
Lemma RE_inflate_x1a9c : is_ecall 4294890903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1a9c : decode_any 4294890903 = Some (Auipc 11 1048557, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1aa0 *)
Lemma RF_inflate_x1aa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1aa0)%Z)) : word) = Some 4004873619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1aa0 : is_ecall 4004873619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1aa0 : decode_any 4004873619 = Some (OpImm ALU_ADD 11 11 3819, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1aa4 *)
Lemma RF_inflate_x1aa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1aa4)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1aa4 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1aa4 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1aa8 *)
Lemma RF_inflate_x1aa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1aa8)%Z)) : word) = Some 45692963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1aa8 : is_ecall 45692963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1aa8 : decode_any 45692963 = Some (Store SZ8 18 11 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1aac *)
Lemma RF_inflate_x1aac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1aac)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1aac : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1aac : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ab0 *)
Lemma RF_inflate_x1ab0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ab0)%Z)) : word) = Some 494867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ab0 : is_ecall 494867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ab0 : decode_any 494867 = Some (OpImm ALU_ADD 26 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ab4 *)
Lemma RF_inflate_x1ab4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ab4)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ab4 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ab4 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ab8 *)
Lemma RF_inflate_x1ab8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ab8)%Z)) : word) = Some 461203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ab8 : is_ecall 461203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ab8 : decode_any 461203 = Some (OpImm ALU_ADD 19 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1abc *)
Lemma RF_inflate_x1abc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1abc)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1abc : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1abc : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ac0 *)
Lemma RF_inflate_x1ac0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ac0)%Z)) : word) = Some 3943686255. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ac0 : is_ecall 3943686255 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ac0 : decode_any 3943686255 = Some (Jal 0 2090672, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ac4 *)
Lemma RF_inflate_x1ac4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ac4)%Z)) : word) = Some 67186723. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ac4 : is_ecall 67186723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ac4 : decode_any 67186723 = Some (Store SZ8 2 0 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ac8 *)
Lemma RF_inflate_x1ac8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ac8)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ac8 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ac8 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1acc *)
Lemma RF_inflate_x1acc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1acc)%Z)) : word) = Some 4284515603. Proof. vm_refl. Qed.
Lemma RE_inflate_x1acc : is_ecall 4284515603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1acc : decode_any 4284515603 = Some (OpImm ALU_ADD 10 1 4086, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ad0 *)
Lemma RF_inflate_x1ad0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ad0)%Z)) : word) = Some 6293011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ad0 : is_ecall 6293011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ad0 : decode_any 6293011 = Some (OpImm ALU_ADD 12 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ad4 *)
Lemma RF_inflate_x1ad4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ad4)%Z)) : word) = Some 10757155. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ad4 : is_ecall 10757155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ad4 : decode_any 10757155 = Some (Store SZ4 8 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ad8 *)
Lemma RF_inflate_x1ad8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ad8)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ad8 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ad8 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1adc *)
Lemma RF_inflate_x1adc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1adc)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1adc : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1adc : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ae0 *)
Lemma RF_inflate_x1ae0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ae0)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ae0 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ae0 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ae4 *)
Lemma RF_inflate_x1ae4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ae4)%Z)) : word) = Some 650480867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ae4 : is_ecall 650480867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ae4 : decode_any 650480867 = Some (Branch BC_EQ 11 12 2680, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ae8 *)
Lemma RF_inflate_x1ae8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ae8)%Z)) : word) = Some 4285564307. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ae8 : is_ecall 4285564307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ae8 : decode_any 4285564307 = Some (OpImm ALU_ADD 11 1 4087, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1aec *)
Lemma RF_inflate_x1aec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1aec)%Z)) : word) = Some 11805731. Proof. vm_refl. Qed.
Lemma RE_inflate_x1aec : is_ecall 11805731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1aec : decode_any 11805731 = Some (Store SZ4 8 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1af0 *)
Lemma RF_inflate_x1af0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1af0)%Z)) : word) = Some 6292883. Proof. vm_refl. Qed.
Lemma RE_inflate_x1af0 : is_ecall 6292883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1af0 : decode_any 6292883 = Some (OpImm ALU_ADD 11 0 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1af4 *)
Lemma RF_inflate_x1af4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1af4)%Z)) : word) = Some 146532451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1af4 : is_ecall 146532451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1af4 : decode_any 146532451 = Some (Branch BC_LTU 23 11 144, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1af8 *)
Lemma RF_inflate_x1af8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1af8)%Z)) : word) = Some 270534035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1af8 : is_ecall 270534035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1af8 : decode_any 270534035 = Some (OpImm ALU_ADD 11 0 258, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1afc *)
Lemma RF_inflate_x1afc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1afc)%Z)) : word) = Some 117519875. Proof. vm_refl. Qed.
Lemma RE_inflate_x1afc : is_ecall 117519875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1afc : decode_any 117519875 = Some (Load SZ8 true 12 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b00 *)
Lemma RF_inflate_x1b00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b00)%Z)) : word) = Some 146170467. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b00 : is_ecall 146170467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b00 : decode_any 146170467 = Some (Branch BC_LTU 12 11 132, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b04 *)
Lemma RF_inflate_x1b04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b04)%Z)) : word) = Some 7341459. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b04 : is_ecall 7341459 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b04 : decode_any 7341459 = Some (OpImm ALU_ADD 11 0 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b08 *)
Lemma RF_inflate_x1b08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b08)%Z)) : word) = Some 120974947. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b08 : is_ecall 120974947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b08 : decode_any 120974947 = Some (Branch BC_LTU 11 19 124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b0c *)
Lemma RF_inflate_x1b0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b0c)%Z)) : word) = Some 27701283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b0c : is_ecall 27701283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b0c : decode_any 27701283 = Some (Store SZ8 13 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b10 *)
Lemma RF_inflate_x1b10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b10)%Z)) : word) = Some 24552483. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b10 : is_ecall 24552483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b10 : decode_any 24552483 = Some (Store SZ4 13 23 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b14 *)
Lemma RF_inflate_x1b14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b14)%Z)) : word) = Some 9878563. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b14 : is_ecall 9878563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b14 : decode_any 9878563 = Some (Store SZ8 13 9 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b18 *)
Lemma RF_inflate_x1b18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b18)%Z)) : word) = Some 117519619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b18 : is_ecall 117519619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b18 : decode_any 117519619 = Some (Load SZ8 true 10 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b1c *)
Lemma RF_inflate_x1b1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b1c)%Z)) : word) = Some 44474403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b1c : is_ecall 44474403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b1c : decode_any 44474403 = Some (Store SZ4 13 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b20 *)
Lemma RF_inflate_x1b20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b20)%Z)) : word) = Some 127152163. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b20 : is_ecall 127152163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b20 : decode_any 127152163 = Some (Store SZ8 8 25 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b24 *)
Lemma RF_inflate_x1b24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b24)%Z)) : word) = Some 120857635. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b24 : is_ecall 120857635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b24 : decode_any 120857635 = Some (Store SZ4 8 19 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b28 *)
Lemma RF_inflate_x1b28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b28)%Z)) : word) = Some 591123. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b28 : is_ecall 591123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b28 : decode_any 591123 = Some (OpImm ALU_ADD 10 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b2c *)
Lemma RF_inflate_x1b2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b2c)%Z)) : word) = Some 92353923. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b2c : is_ecall 92353923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b2c : decode_any 92353923 = Some (Load SZ8 true 11 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b30 *)
Lemma RF_inflate_x1b30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b30)%Z)) : word) = Some 1497379055. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b30 : is_ecall 1497379055 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b30 : decode_any 1497379055 = Some (Jal 1 13716, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b34 *)
Lemma RF_inflate_x1b34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b34)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b34 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b34 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b38 *)
Lemma RF_inflate_x1b38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b38)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b38 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b38 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b3c *)
Lemma RF_inflate_x1b3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b3c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b3c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b3c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b40 *)
Lemma RF_inflate_x1b40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b40)%Z)) : word) = Some 605443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b40 : is_ecall 605443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b40 : decode_any 605443 = Some (Load SZ8 true 26 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b44 *)
Lemma RF_inflate_x1b44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b44)%Z)) : word) = Some 8989571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b44 : is_ecall 8989571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b44 : decode_any 8989571 = Some (Load SZ4 true 23 18 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b48 *)
Lemma RF_inflate_x1b48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b48)%Z)) : word) = Some 25769091. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b48 : is_ecall 25769091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b48 : decode_any 25769091 = Some (Load SZ8 true 9 18 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b4c *)
Lemma RF_inflate_x1b4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b4c)%Z)) : word) = Some 34153859. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b4c : is_ecall 34153859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b4c : decode_any 34153859 = Some (Load SZ4 true 11 18 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b50 *)
Lemma RF_inflate_x1b50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b50)%Z)) : word) = Some 112277539. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b50 : is_ecall 112277539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b50 : decode_any 112277539 = Some (Store SZ8 2 11 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b54 *)
Lemma RF_inflate_x1b54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b54)%Z)) : word) = Some 8660483. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b54 : is_ecall 8660483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b54 : decode_any 8660483 = Some (Load SZ4 true 12 8 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b58 *)
Lemma RF_inflate_x1b58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b58)%Z)) : word) = Some 100940931. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b58 : is_ecall 100940931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b58 : decode_any 100940931 = Some (Load SZ8 true 25 8 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b5c *)
Lemma RF_inflate_x1b5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b5c)%Z)) : word) = Some 109324675. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b5c : is_ecall 109324675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b5c : decode_any 109324675 = Some (Load SZ4 true 19 8 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b60 *)
Lemma RF_inflate_x1b60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b60)%Z)) : word) = Some 17847. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b60 : is_ecall 17847 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b60 : decode_any 17847 = Some (Lui 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b64 *)
Lemma RF_inflate_x1b64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b64)%Z)) : word) = Some 4092954395. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b64 : is_ecall 4092954395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b64 : decode_any 4092954395 = Some (OpImm32 14 11 3903, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b68 *)
Lemma RF_inflate_x1b68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b68)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b68 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b68 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b6c *)
Lemma RF_inflate_x1b6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b6c)%Z)) : word) = Some 15074403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b6c : is_ecall 15074403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b6c : decode_any 15074403 = Some (Branch BC_EQ 12 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b70 *)
Lemma RF_inflate_x1b70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b70)%Z)) : word) = Some 3759136879. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b70 : is_ecall 3759136879 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b70 : decode_any 3759136879 = Some (Jal 0 2090496, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b74 *)
Lemma RF_inflate_x1b74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b74)%Z)) : word) = Some 4293920275. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b74 : is_ecall 4293920275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b74 : decode_any 4293920275 = Some (OpImm ALU_ADD 12 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b78 *)
Lemma RF_inflate_x1b78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b78)%Z)) : word) = Some 58799875. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b78 : is_ecall 58799875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b78 : decode_any 58799875 = Some (Load SZ8 true 14 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b7c *)
Lemma RF_inflate_x1b7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b7c)%Z)) : word) = Some 13050403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b7c : is_ecall 13050403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b7c : decode_any 13050403 = Some (Store SZ4 14 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b80 *)
Lemma RF_inflate_x1b80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b80)%Z)) : word) = Some 3742359663. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b80 : is_ecall 3742359663 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b80 : decode_any 3742359663 = Some (Jal 0 2090480, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b84 *)
Lemma RF_inflate_x1b84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b84)%Z)) : word) = Some 142894467. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b84 : is_ecall 142894467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b84 : decode_any 142894467 = Some (Load SZ4 false 11 8 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b88 *)
Lemma RF_inflate_x1b88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b88)%Z)) : word) = Some 32507411. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b88 : is_ecall 32507411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b88 : decode_any 32507411 = Some (OpImm ALU_ADD 12 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b8c *)
Lemma RF_inflate_x1b8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b8c)%Z)) : word) = Some 58799747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b8c : is_ecall 58799747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b8c : decode_any 58799747 = Some (Load SZ8 true 13 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b90 *)
Lemma RF_inflate_x1b90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b90)%Z)) : word) = Some 434723. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b90 : is_ecall 434723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b90 : decode_any 434723 = Some (Store SZ4 13 0 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b94 *)
Lemma RF_inflate_x1b94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b94)%Z)) : word) = Some 1253467875. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b94 : is_ecall 1253467875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b94 : decode_any 1253467875 = Some (Branch BC_LTU 12 11 3244, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b98 *)
Lemma RF_inflate_x1b98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b98)%Z)) : word) = Some 126105219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b98 : is_ecall 126105219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b98 : decode_any 126105219 = Some (Load SZ8 true 13 8 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1b9c *)
Lemma RF_inflate_x1b9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1b9c)%Z)) : word) = Some 4293920275. Proof. vm_refl. Qed.
Lemma RE_inflate_x1b9c : is_ecall 4293920275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1b9c : decode_any 4293920275 = Some (OpImm ALU_ADD 12 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ba0 *)
Lemma RF_inflate_x1ba0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ba0)%Z)) : word) = Some 11933115. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ba0 : is_ecall 11933115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ba0 : decode_any 11933115 = Some (Op32 ALU_SLL 11 12 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ba4 *)
Lemma RF_inflate_x1ba4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ba4)%Z)) : word) = Some 4294299283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ba4 : is_ecall 4294299283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ba4 : decode_any 4294299283 = Some (OpImm ALU_XOR 29 11 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ba8 *)
Lemma RF_inflate_x1ba8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ba8)%Z)) : word) = Some 27194291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ba8 : is_ecall 27194291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ba8 : decode_any 27194291 = Some (Op ALU_AND 7 29 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bac *)
Lemma RF_inflate_x1bac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bac)%Z)) : word) = Some 2332051. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bac : is_ecall 2332051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bac : decode_any 2332051 = Some (ShiftImm ALU_SLL 11 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bb0 *)
Lemma RF_inflate_x1bb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bb0)%Z)) : word) = Some 13993395. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bb0 : is_ecall 13993395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bb0 : decode_any 13993395 = Some (Op ALU_ADD 11 11 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bb4 *)
Lemma RF_inflate_x1bb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bb4)%Z)) : word) = Some 1221977827. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bb4 : is_ecall 1221977827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bb4 : decode_any 1221977827 = Some (Branch BC_LTU 11 13 3212, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bb8 *)
Lemma RF_inflate_x1bb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bb8)%Z)) : word) = Some 13645747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bb8 : is_ecall 13645747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bb8 : decode_any 13645747 = Some (Op ALU_SLTU 15 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bbc *)
Lemma RF_inflate_x1bbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bbc)%Z)) : word) = Some 1422739. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bbc : is_ecall 1422739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bbc : decode_any 1422739 = Some (OpImm ALU_SLTU 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bc0 *)
Lemma RF_inflate_x1bc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bc0)%Z)) : word) = Some 12043699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bc0 : is_ecall 12043699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bc0 : decode_any 12043699 = Some (Op ALU_XOR 11 15 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bc4 *)
Lemma RF_inflate_x1bc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bc4)%Z)) : word) = Some 1174769379. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bc4 : is_ecall 1174769379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bc4 : decode_any 1174769379 = Some (Branch BC_EQ 11 0 3196, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bc8 *)
Lemma RF_inflate_x1bc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bc8)%Z)) : word) = Some 34182547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bc8 : is_ecall 34182547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bc8 : decode_any 34182547 = Some (ShiftImm ALU_SLL 11 19 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bcc *)
Lemma RF_inflate_x1bcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bcc)%Z)) : word) = Some 34316051. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bcc : is_ecall 34316051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bcc : decode_any 34316051 = Some (ShiftImm ALU_SLL 30 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bd0 *)
Lemma RF_inflate_x1bd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bd0)%Z)) : word) = Some 33937427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bd0 : is_ecall 33937427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bd0 : decode_any 33937427 = Some (ShiftImm ALU_SRL 16 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bd4 *)
Lemma RF_inflate_x1bd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bd4)%Z)) : word) = Some 34560147. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bd4 : is_ecall 34560147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bd4 : decode_any 34560147 = Some (ShiftImm ALU_SRL 17 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bd8 *)
Lemma RF_inflate_x1bd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bd8)%Z)) : word) = Some 31412883. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bd8 : is_ecall 31412883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bd8 : decode_any 31412883 = Some (ShiftImm ALU_SRL 5 30 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bdc *)
Lemma RF_inflate_x1bdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bdc)%Z)) : word) = Some 852755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bdc : is_ecall 852755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bdc : decode_any 852755 = Some (OpImm ALU_ADD 6 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1be0 *)
Lemma RF_inflate_x1be0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1be0)%Z)) : word) = Some 624019. Proof. vm_refl. Qed.
Lemma RE_inflate_x1be0 : is_ecall 624019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1be0 : decode_any 624019 = Some (OpImm ALU_ADD 11 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1be4 *)
Lemma RF_inflate_x1be4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1be4)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x1be4 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1be4 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1be8 *)
Lemma RF_inflate_x1be8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1be8)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1be8 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1be8 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bec *)
Lemma RF_inflate_x1bec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bec)%Z)) : word) = Some 2331539. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bec : is_ecall 2331539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bec : decode_any 2331539 = Some (ShiftImm ALU_SLL 7 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bf0 *)
Lemma RF_inflate_x1bf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bf0)%Z)) : word) = Some 7766963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bf0 : is_ecall 7766963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bf0 : decode_any 7766963 = Some (Op ALU_ADD 7 13 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bf4 *)
Lemma RF_inflate_x1bf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bf4)%Z)) : word) = Some 2350595. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bf4 : is_ecall 2350595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bf4 : decode_any 2350595 = Some (Load SZ2 false 28 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bf8 *)
Lemma RF_inflate_x1bf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bf8)%Z)) : word) = Some 250755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bf8 : is_ecall 250755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bf8 : decode_any 250755 = Some (Load SZ2 false 7 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1bfc *)
Lemma RF_inflate_x1bfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1bfc)%Z)) : word) = Some 17702419. Proof. vm_refl. Qed.
Lemma RE_inflate_x1bfc : is_ecall 17702419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1bfc : decode_any 17702419 = Some (ShiftImm ALU_SLL 28 28 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c00 *)
Lemma RF_inflate_x1c00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c00)%Z)) : word) = Some 8284723. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c00 : is_ecall 8284723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c00 : decode_any 8284723 = Some (Op ALU_OR 20 28 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c04 *)
Lemma RF_inflate_x1c04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c04)%Z)) : word) = Some 9068051. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c04 : is_ecall 9068051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c04 : decode_any 9068051 = Some (ShiftImm ALU_SRL 28 20 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c08 *)
Lemma RF_inflate_x1c08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c08)%Z)) : word) = Some 268333971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c08 : is_ecall 268333971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c08 : decode_any 268333971 = Some (OpImm ALU_AND 7 28 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c0c *)
Lemma RF_inflate_x1c0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c0c)%Z)) : word) = Some 108556387. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c0c : is_ecall 108556387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c0c : decode_any 108556387 = Some (Branch BC_GEU 16 7 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c10 *)
Lemma RF_inflate_x1c10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c10)%Z)) : word) = Some 67505891. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c10 : is_ecall 67505891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c10 : decode_any 67505891 = Some (Branch BC_EQ 12 0 2140, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c14 *)
Lemma RF_inflate_x1c14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c14)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c14 : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c14 : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c18 *)
Lemma RF_inflate_x1c18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c18)%Z)) : word) = Some 2098067. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c18 : is_ecall 2098067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c18 : decode_any 2098067 = Some (OpImm ALU_ADD 7 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c1c *)
Lemma RF_inflate_x1c1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c1c)%Z)) : word) = Some 1114858211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c1c : is_ecall 1114858211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c1c : decode_any 1114858211 = Some (Branch BC_LTU 6 7 3108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c20 *)
Lemma RF_inflate_x1c20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c20)%Z)) : word) = Some 66061203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c20 : is_ecall 66061203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c20 : decode_any 66061203 = Some (OpImm ALU_ADD 7 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c24 *)
Lemma RF_inflate_x1c24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c24)%Z)) : word) = Some 1090776803. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c24 : is_ecall 1090776803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c24 : decode_any 1090776803 = Some (Branch BC_LTU 7 16 3100, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c28 *)
Lemma RF_inflate_x1c28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c28)%Z)) : word) = Some 476035. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c28 : is_ecall 476035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c28 : decode_any 476035 = Some (Load SZ1 false 7 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c2c *)
Lemma RF_inflate_x1c2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c2c)%Z)) : word) = Some 17011635. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c2c : is_ecall 17011635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c2c : decode_any 17011635 = Some (Op ALU_SLL 7 7 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c30 *)
Lemma RF_inflate_x1c30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c30)%Z)) : word) = Some 26447027. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c30 : is_ecall 26447027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c30 : decode_any 26447027 = Some (Op ALU_ADD 25 7 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c34 *)
Lemma RF_inflate_x1c34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c34)%Z)) : word) = Some 27194291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c34 : is_ecall 27194291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c34 : decode_any 27194291 = Some (Op ALU_AND 7 29 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c38 *)
Lemma RF_inflate_x1c38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c38)%Z)) : word) = Some 2334227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c38 : is_ecall 2334227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c38 : decode_any 2334227 = Some (ShiftImm ALU_SLL 28 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c3c *)
Lemma RF_inflate_x1c3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c3c)%Z)) : word) = Some 14552627. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c3c : is_ecall 14552627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c3c : decode_any 14552627 = Some (Op ALU_ADD 28 28 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c40 *)
Lemma RF_inflate_x1c40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c40)%Z)) : word) = Some 1088315619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c40 : is_ecall 1088315619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c40 : decode_any 1088315619 = Some (Branch BC_LTU 28 13 3072, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c44 *)
Lemma RF_inflate_x1c44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c44)%Z)) : word) = Some 1509139. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c44 : is_ecall 1509139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c44 : decode_any 1509139 = Some (OpImm ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c48 *)
Lemma RF_inflate_x1c48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c48)%Z)) : word) = Some 8914963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c48 : is_ecall 8914963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c48 : decode_any 8914963 = Some (OpImm ALU_ADD 16 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c4c *)
Lemma RF_inflate_x1c4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c4c)%Z)) : word) = Some 1981971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c4c : is_ecall 1981971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c4c : decode_any 1981971 = Some (OpImm ALU_SLTU 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c50 *)
Lemma RF_inflate_x1c50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c50)%Z)) : word) = Some 8750483. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c50 : is_ecall 8750483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c50 : decode_any 8750483 = Some (OpImm ALU_ADD 11 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c54 *)
Lemma RF_inflate_x1c54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c54)%Z)) : word) = Some 4286743187. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c54 : is_ecall 4286743187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c54 : decode_any 4286743187 = Some (OpImm ALU_ADD 5 5 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c58 *)
Lemma RF_inflate_x1c58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c58)%Z)) : word) = Some 29871667. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c58 : is_ecall 29871667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c58 : decode_any 29871667 = Some (Op ALU_XOR 28 15 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c5c *)
Lemma RF_inflate_x1c5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c5c)%Z)) : word) = Some 4294477971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c5c : is_ecall 4294477971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c5c : decode_any 4294477971 = Some (OpImm ALU_ADD 17 17 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c60 *)
Lemma RF_inflate_x1c60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c60)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c60 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c60 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c64 *)
Lemma RF_inflate_x1c64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c64)%Z)) : word) = Some 4161672419. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c64 : is_ecall 4161672419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c64 : decode_any 4161672419 = Some (Branch BC_NE 28 0 8072, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c68 *)
Lemma RF_inflate_x1c68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c68)%Z)) : word) = Some 1032847471. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c68 : is_ecall 1032847471 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c68 : decode_any 1032847471 = Some (Jal 0 3032, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c6c *)
Lemma RF_inflate_x1c6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c6c)%Z)) : word) = Some 268074643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c6c : is_ecall 268074643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c6c : decode_any 268074643 = Some (OpImm ALU_AND 29 20 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c70 *)
Lemma RF_inflate_x1c70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c70)%Z)) : word) = Some 4294872851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c70 : is_ecall 4294872851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c70 : decode_any 4294872851 = Some (OpImm ALU_ADD 30 29 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c74 *)
Lemma RF_inflate_x1c74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c74)%Z)) : word) = Some 14684051. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c74 : is_ecall 14684051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c74 : decode_any 14684051 = Some (OpImm ALU_ADD 31 0 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c78 *)
Lemma RF_inflate_x1c78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c78)%Z)) : word) = Some 267381347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c78 : is_ecall 267381347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c78 : decode_any 267381347 = Some (Branch BC_LTU 31 30 244, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c7c *)
Lemma RF_inflate_x1c7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c7c)%Z)) : word) = Some 61111. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c7c : is_ecall 61111 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c7c : decode_any 61111 = Some (Lui 29 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c80 *)
Lemma RF_inflate_x1c80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c80)%Z)) : word) = Some 31096499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c80 : is_ecall 31096499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c80 : decode_any 31096499 = Some (Op ALU_AND 29 20 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c84 *)
Lemma RF_inflate_x1c84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c84)%Z)) : word) = Some 974036707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c84 : is_ecall 974036707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c84 : decode_any 974036707 = Some (Branch BC_NE 29 0 3004, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c88 *)
Lemma RF_inflate_x1c88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c88)%Z)) : word) = Some 268074771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c88 : is_ecall 268074771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c88 : decode_any 268074771 = Some (OpImm ALU_AND 30 20 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c8c *)
Lemma RF_inflate_x1c8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c8c)%Z)) : word) = Some 31690547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c8c : is_ecall 31690547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c8c : decode_any 31690547 = Some (Op ALU_ADD 30 7 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c90 *)
Lemma RF_inflate_x1c90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c90)%Z)) : word) = Some 32509587. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c90 : is_ecall 32509587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c90 : decode_any 32509587 = Some (OpImm ALU_ADD 29 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c94 *)
Lemma RF_inflate_x1c94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c94)%Z)) : word) = Some 1005512419. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c94 : is_ecall 1005512419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c94 : decode_any 1005512419 = Some (Branch BC_LTU 29 30 2988, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c98 *)
Lemma RF_inflate_x1c98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c98)%Z)) : word) = Some 17456787. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c98 : is_ecall 17456787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c98 : decode_any 17456787 = Some (ShiftImm ALU_SRL 29 20 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1c9c *)
Lemma RF_inflate_x1c9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1c9c)%Z)) : word) = Some 4293922707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1c9c : is_ecall 4293922707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1c9c : decode_any 4293922707 = Some (OpImm ALU_ADD 31 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ca0 *)
Lemma RF_inflate_x1ca0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ca0)%Z)) : word) = Some 32481083. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ca0 : is_ecall 32481083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ca0 : decode_any 32481083 = Some (Op32 ALU_SLL 30 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ca4 *)
Lemma RF_inflate_x1ca4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ca4)%Z)) : word) = Some 4294922003. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ca4 : is_ecall 4294922003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ca4 : decode_any 4294922003 = Some (OpImm ALU_XOR 30 30 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ca8 *)
Lemma RF_inflate_x1ca8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ca8)%Z)) : word) = Some 32309171. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ca8 : is_ecall 32309171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ca8 : decode_any 32309171 = Some (Op ALU_AND 31 25 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cac *)
Lemma RF_inflate_x1cac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cac)%Z)) : word) = Some 8380347. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cac : is_ecall 8380347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cac : decode_any 8380347 = Some (Op32 ALU_SRL 31 31 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cb0 *)
Lemma RF_inflate_x1cb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cb0)%Z)) : word) = Some 31428531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cb0 : is_ecall 31428531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cb0 : decode_any 31428531 = Some (Op ALU_ADD 31 31 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cb4 *)
Lemma RF_inflate_x1cb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cb4)%Z)) : word) = Some 34578323. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cb4 : is_ecall 34578323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cb4 : decode_any 34578323 = Some (ShiftImm ALU_SLL 31 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cb8 *)
Lemma RF_inflate_x1cb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cb8)%Z)) : word) = Some 32496019. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cb8 : is_ecall 32496019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cb8 : decode_any 32496019 = Some (ShiftImm ALU_SRL 19 31 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cbc *)
Lemma RF_inflate_x1cbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cbc)%Z)) : word) = Some 14256563. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cbc : is_ecall 14256563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cbc : decode_any 14256563 = Some (Op ALU_ADD 19 19 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cc0 *)
Lemma RF_inflate_x1cc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cc0)%Z)) : word) = Some 953802979. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cc0 : is_ecall 953802979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cc0 : decode_any 953802979 = Some (Branch BC_LTU 19 13 2944, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cc4 *)
Lemma RF_inflate_x1cc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cc4)%Z)) : word) = Some 1685907. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cc4 : is_ecall 1685907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cc4 : decode_any 1685907 = Some (OpImm ALU_SLTU 19 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cc8 *)
Lemma RF_inflate_x1cc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cc8)%Z)) : word) = Some 20433331. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cc8 : is_ecall 20433331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cc8 : decode_any 20433331 = Some (Op ALU_XOR 19 15 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ccc *)
Lemma RF_inflate_x1ccc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ccc)%Z)) : word) = Some 906595043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ccc : is_ecall 906595043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ccc : decode_any 906595043 = Some (Branch BC_EQ 19 0 2932, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cd0 *)
Lemma RF_inflate_x1cd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cd0)%Z)) : word) = Some 34593299. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cd0 : is_ecall 34593299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cd0 : decode_any 34593299 = Some (ShiftImm ALU_SRL 20 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cd4 *)
Lemma RF_inflate_x1cd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cd4)%Z)) : word) = Some 231827. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cd4 : is_ecall 231827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cd4 : decode_any 231827 = Some (OpImm ALU_ADD 19 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cd8 *)
Lemma RF_inflate_x1cd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cd8)%Z)) : word) = Some 526995. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cd8 : is_ecall 526995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cd8 : decode_any 526995 = Some (OpImm ALU_ADD 21 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cdc *)
Lemma RF_inflate_x1cdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cdc)%Z)) : word) = Some 462739. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cdc : is_ecall 462739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cdc : decode_any 462739 = Some (OpImm ALU_ADD 31 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ce0 *)
Lemma RF_inflate_x1ce0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ce0)%Z)) : word) = Some 2759187. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ce0 : is_ecall 2759187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ce0 : decode_any 2759187 = Some (ShiftImm ALU_SLL 20 20 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ce4 *)
Lemma RF_inflate_x1ce4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ce4)%Z)) : word) = Some 21400115. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ce4 : is_ecall 21400115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ce4 : decode_any 21400115 = Some (Op ALU_ADD 20 13 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ce8 *)
Lemma RF_inflate_x1ce8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ce8)%Z)) : word) = Some 2775811. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ce8 : is_ecall 2775811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ce8 : decode_any 2775811 = Some (Load SZ2 false 22 20 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cec *)
Lemma RF_inflate_x1cec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cec)%Z)) : word) = Some 678403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cec : is_ecall 678403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cec : decode_any 678403 = Some (Load SZ2 false 20 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cf0 *)
Lemma RF_inflate_x1cf0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cf0)%Z)) : word) = Some 17505043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cf0 : is_ecall 17505043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cf0 : decode_any 17505043 = Some (ShiftImm ALU_SLL 22 22 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cf4 *)
Lemma RF_inflate_x1cf4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cf4)%Z)) : word) = Some 21719603. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cf4 : is_ecall 21719603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cf4 : decode_any 21719603 = Some (Op ALU_OR 20 22 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cf8 *)
Lemma RF_inflate_x1cf8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cf8)%Z)) : word) = Some 9067283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cf8 : is_ecall 9067283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cf8 : decode_any 9067283 = Some (ShiftImm ALU_SRL 22 20 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1cfc *)
Lemma RF_inflate_x1cfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1cfc)%Z)) : word) = Some 268139411. Proof. vm_refl. Qed.
Lemma RE_inflate_x1cfc : is_ecall 268139411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1cfc : decode_any 268139411 = Some (OpImm ALU_AND 23 22 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d00 *)
Lemma RF_inflate_x1d00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d00)%Z)) : word) = Some 8096691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d00 : is_ecall 8096691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d00 : decode_any 8096691 = Some (Op ALU_ADD 23 23 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d04 *)
Lemma RF_inflate_x1d04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d04)%Z)) : word) = Some 125499491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d04 : is_ecall 125499491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d04 : decode_any 125499491 = Some (Branch BC_GEU 21 23 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d08 *)
Lemma RF_inflate_x1d08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d08)%Z)) : word) = Some 397027. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d08 : is_ecall 397027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d08 : decode_any 397027 = Some (Branch BC_EQ 12 0 2076, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d0c *)
Lemma RF_inflate_x1d0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d0c)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d0c : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d0c : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d10 *)
Lemma RF_inflate_x1d10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d10)%Z)) : word) = Some 2099731. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d10 : is_ecall 2099731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d10 : decode_any 2099731 = Some (OpImm ALU_ADD 20 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d14 *)
Lemma RF_inflate_x1d14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d14)%Z)) : word) = Some 860055267. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d14 : is_ecall 860055267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d14 : decode_any 860055267 = Some (Branch BC_LTU 6 20 2860, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d18 *)
Lemma RF_inflate_x1d18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d18)%Z)) : word) = Some 66062867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d18 : is_ecall 66062867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d18 : decode_any 66062867 = Some (OpImm ALU_ADD 20 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d1c *)
Lemma RF_inflate_x1d1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d1c)%Z)) : word) = Some 861561571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d1c : is_ecall 861561571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d1c : decode_any 861561571 = Some (Branch BC_LTU 20 21 2852, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d20 *)
Lemma RF_inflate_x1d20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d20)%Z)) : word) = Some 1034755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d20 : is_ecall 1034755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d20 : decode_any 1034755 = Some (Load SZ1 false 20 31 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d24 *)
Lemma RF_inflate_x1d24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d24)%Z)) : word) = Some 22682163. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d24 : is_ecall 22682163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d24 : decode_any 22682163 = Some (Op ALU_SLL 20 20 21, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d28 *)
Lemma RF_inflate_x1d28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d28)%Z)) : word) = Some 26873011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d28 : is_ecall 26873011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d28 : decode_any 26873011 = Some (Op ALU_ADD 25 20 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d2c *)
Lemma RF_inflate_x1d2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d2c)%Z)) : word) = Some 32307763. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d2c : is_ecall 32307763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d2c : decode_any 32307763 = Some (Op ALU_AND 20 25 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d30 *)
Lemma RF_inflate_x1d30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d30)%Z)) : word) = Some 8018491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d30 : is_ecall 8018491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d30 : decode_any 8018491 = Some (Op32 ALU_SRL 20 20 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d34 *)
Lemma RF_inflate_x1d34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d34)%Z)) : word) = Some 31066675. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d34 : is_ecall 31066675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d34 : decode_any 31066675 = Some (Op ALU_ADD 20 20 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d38 *)
Lemma RF_inflate_x1d38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d38)%Z)) : word) = Some 34216467. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d38 : is_ecall 34216467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d38 : decode_any 34216467 = Some (ShiftImm ALU_SLL 20 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d3c *)
Lemma RF_inflate_x1d3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d3c)%Z)) : word) = Some 32135955. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d3c : is_ecall 32135955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d3c : decode_any 32135955 = Some (ShiftImm ALU_SRL 22 20 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d40 *)
Lemma RF_inflate_x1d40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d40)%Z)) : word) = Some 14355251. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d40 : is_ecall 14355251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d40 : decode_any 14355251 = Some (Op ALU_ADD 22 22 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d44 *)
Lemma RF_inflate_x1d44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d44)%Z)) : word) = Some 786132707. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d44 : is_ecall 786132707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d44 : decode_any 786132707 = Some (Branch BC_LTU 22 13 2812, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d48 *)
Lemma RF_inflate_x1d48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d48)%Z)) : word) = Some 2068371. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d48 : is_ecall 2068371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d48 : decode_any 2068371 = Some (OpImm ALU_ADD 31 31 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d4c *)
Lemma RF_inflate_x1d4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d4c)%Z)) : word) = Some 9079443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d4c : is_ecall 9079443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d4c : decode_any 9079443 = Some (OpImm ALU_ADD 21 21 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d50 *)
Lemma RF_inflate_x1d50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d50)%Z)) : word) = Some 34232851. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d50 : is_ecall 34232851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d50 : decode_any 34232851 = Some (ShiftImm ALU_SRL 20 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d54 *)
Lemma RF_inflate_x1d54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d54)%Z)) : word) = Some 1784595. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d54 : is_ecall 1784595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d54 : decode_any 1784595 = Some (OpImm ALU_SLTU 22 22 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d58 *)
Lemma RF_inflate_x1d58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d58)%Z)) : word) = Some 23579443. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d58 : is_ecall 23579443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d58 : decode_any 23579443 = Some (Op ALU_XOR 22 15 22, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d5c *)
Lemma RF_inflate_x1d5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d5c)%Z)) : word) = Some 4287203731. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d5c : is_ecall 4287203731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d5c : decode_any 4287203731 = Some (OpImm ALU_ADD 19 19 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d60 *)
Lemma RF_inflate_x1d60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d60)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d60 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d60 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d64 *)
Lemma RF_inflate_x1d64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d64)%Z)) : word) = Some 4127923939. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d64 : is_ecall 4127923939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d64 : decode_any 4127923939 = Some (Branch BC_NE 22 0 8060, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d68 *)
Lemma RF_inflate_x1d68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d68)%Z)) : word) = Some 764412015. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d68 : is_ecall 764412015 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d68 : decode_any 764412015 = Some (Jal 0 2776, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d6c *)
Lemma RF_inflate_x1d6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d6c)%Z)) : word) = Some 915. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d6c : is_ecall 915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d6c : decode_any 915 = Some (OpImm ALU_ADD 7 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d70 *)
Lemma RF_inflate_x1d70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d70)%Z)) : word) = Some 37748847. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d70 : is_ecall 37748847 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d70 : decode_any 37748847 = Some (Jal 0 36, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d74 *)
Lemma RF_inflate_x1d74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d74)%Z)) : word) = Some 268074643. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d74 : is_ecall 268074643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d74 : decode_any 268074643 = Some (OpImm ALU_AND 29 20 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d78 *)
Lemma RF_inflate_x1d78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d78)%Z)) : word) = Some 1094026683. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d78 : is_ecall 1094026683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d78 : decode_any 1094026683 = Some (Op32 ALU_SUB 11 11 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d7c *)
Lemma RF_inflate_x1d7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d7c)%Z)) : word) = Some 33453715. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d7c : is_ecall 33453715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d7c : decode_any 33453715 = Some (OpImm ALU_AND 13 28 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d80 *)
Lemma RF_inflate_x1d80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d80)%Z)) : word) = Some 14474419. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d80 : is_ecall 14474419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d80 : decode_any 14474419 = Some (Op ALU_SRL 25 25 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d84 *)
Lemma RF_inflate_x1d84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d84)%Z)) : word) = Some 58799747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d84 : is_ecall 58799747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d84 : decode_any 58799747 = Some (Load SZ8 true 13 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d88 *)
Lemma RF_inflate_x1d88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d88)%Z)) : word) = Some 7774755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d88 : is_ecall 7774755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d88 : decode_any 7774755 = Some (Store SZ4 13 7 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d8c *)
Lemma RF_inflate_x1d8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d8c)%Z)) : word) = Some 724499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d8c : is_ecall 724499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d8c : decode_any 724499 = Some (OpImm ALU_ADD 28 22 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d90 *)
Lemma RF_inflate_x1d90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d90)%Z)) : word) = Some 1017619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d90 : is_ecall 1017619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d90 : decode_any 1017619 = Some (OpImm ALU_ADD 14 31 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d94 *)
Lemma RF_inflate_x1d94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d94)%Z)) : word) = Some 202274451. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d94 : is_ecall 202274451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d94 : decode_any 202274451 = Some (OpImm ALU_AND 13 28 192, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d98 *)
Lemma RF_inflate_x1d98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d98)%Z)) : word) = Some 705074403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d98 : is_ecall 705074403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d98 : decode_any 705074403 = Some (Branch BC_NE 13 0 2728, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1d9c *)
Lemma RF_inflate_x1d9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1d9c)%Z)) : word) = Some 17454739. Proof. vm_refl. Qed.
Lemma RE_inflate_x1d9c : is_ecall 17454739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1d9c : decode_any 17454739 = Some (ShiftImm ALU_SRL 13 20 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1da0 *)
Lemma RF_inflate_x1da0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1da0)%Z)) : word) = Some 67008403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1da0 : is_ecall 67008403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1da0 : decode_any 67008403 = Some (OpImm ALU_AND 15 28 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1da4 *)
Lemma RF_inflate_x1da4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1da4)%Z)) : word) = Some 30203059. Proof. vm_refl. Qed.
Lemma RE_inflate_x1da4 : is_ecall 30203059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1da4 : decode_any 30203059 = Some (Op ALU_SRL 25 25 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1da8 *)
Lemma RF_inflate_x1da8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1da8)%Z)) : word) = Some 1089833403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1da8 : is_ecall 1089833403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1da8 : decode_any 1089833403 = Some (Op32 ALU_SUB 19 11 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dac *)
Lemma RF_inflate_x1dac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dac)%Z)) : word) = Some 15959987. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dac : is_ecall 15959987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dac : decode_any 15959987 = Some (Op ALU_ADD 15 7 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1db0 *)
Lemma RF_inflate_x1db0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1db0)%Z)) : word) = Some 58799491. Proof. vm_refl. Qed.
Lemma RE_inflate_x1db0 : is_ecall 58799491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1db0 : decode_any 58799491 = Some (Load SZ8 true 11 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1db4 *)
Lemma RF_inflate_x1db4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1db4)%Z)) : word) = Some 16097827. Proof. vm_refl. Qed.
Lemma RE_inflate_x1db4 : is_ecall 16097827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1db4 : decode_any 16097827 = Some (Store SZ4 11 15 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1db8 *)
Lemma RF_inflate_x1db8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1db8)%Z)) : word) = Some 114566691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1db8 : is_ecall 114566691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1db8 : decode_any 114566691 = Some (Store SZ4 8 13 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dbc *)
Lemma RF_inflate_x1dbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dbc)%Z)) : word) = Some 1309573219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dbc : is_ecall 1309573219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dbc : decode_any 1309573219 = Some (Branch BC_EQ 29 0 1248, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dc0 *)
Lemma RF_inflate_x1dc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dc0)%Z)) : word) = Some 34535315. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dc0 : is_ecall 34535315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dc0 : decode_any 34535315 = Some (OpImm ALU_AND 15 29 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dc4 *)
Lemma RF_inflate_x1dc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dc4)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dc4 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dc4 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dc8 *)
Lemma RF_inflate_x1dc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dc8)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dc8 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dc8 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dcc *)
Lemma RF_inflate_x1dcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dcc)%Z)) : word) = Some 1309119075. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dcc : is_ecall 1309119075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dcc : decode_any 1309119075 = Some (Branch BC_NE 15 0 1252, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dd0 *)
Lemma RF_inflate_x1dd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dd0)%Z)) : word) = Some 68089747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dd0 : is_ecall 68089747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dd0 : decode_any 68089747 = Some (OpImm ALU_AND 15 29 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dd4 *)
Lemma RF_inflate_x1dd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dd4)%Z)) : word) = Some 1309121123. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dd4 : is_ecall 1309121123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dd4 : decode_any 1309121123 = Some (Branch BC_NE 15 0 1268, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dd8 *)
Lemma RF_inflate_x1dd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dd8)%Z)) : word) = Some 16709011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dd8 : is_ecall 16709011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dd8 : decode_any 16709011 = Some (OpImm ALU_AND 11 29 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ddc *)
Lemma RF_inflate_x1ddc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ddc)%Z)) : word) = Some 4286613139. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ddc : is_ecall 4286613139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ddc : decode_any 4286613139 = Some (OpImm ALU_ADD 13 1 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1de0 *)
Lemma RF_inflate_x1de0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1de0)%Z)) : word) = Some 112470563. Proof. vm_refl. Qed.
Lemma RE_inflate_x1de0 : is_ecall 112470563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1de0 : decode_any 112470563 = Some (Store SZ4 8 11 116, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1de4 *)
Lemma RF_inflate_x1de4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1de4)%Z)) : word) = Some 13902883. Proof. vm_refl. Qed.
Lemma RE_inflate_x1de4 : is_ecall 13902883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1de4 : decode_any 13902883 = Some (Store SZ4 8 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1de8 *)
Lemma RF_inflate_x1de8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1de8)%Z)) : word) = Some 361571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1de8 : is_ecall 361571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1de8 : decode_any 361571 = Some (Branch BC_EQ 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dec *)
Lemma RF_inflate_x1dec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dec)%Z)) : word) = Some 3348095087. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dec : is_ecall 3348095087 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dec : decode_any 3348095087 = Some (Jal 0 2090104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1df0 *)
Lemma RF_inflate_x1df0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1df0)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x1df0 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1df0 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1df4 *)
Lemma RF_inflate_x1df4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1df4)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1df4 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1df4 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1df8 *)
Lemma RF_inflate_x1df8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1df8)%Z)) : word) = Some 58799747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1df8 : is_ecall 58799747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1df8 : decode_any 58799747 = Some (Load SZ8 true 13 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1dfc *)
Lemma RF_inflate_x1dfc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1dfc)%Z)) : word) = Some 113517955. Proof. vm_refl. Qed.
Lemma RE_inflate_x1dfc : is_ecall 113517955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1dfc : decode_any 113517955 = Some (Load SZ4 true 11 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e00 *)
Lemma RF_inflate_x1e00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e00)%Z)) : word) = Some 4287661587. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e00 : is_ecall 4287661587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e00 : decode_any 4287661587 = Some (OpImm ALU_ADD 12 1 4089, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e04 *)
Lemma RF_inflate_x1e04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e04)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e04 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e04 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e08 *)
Lemma RF_inflate_x1e08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e08)%Z)) : word) = Some 11969571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e08 : is_ecall 11969571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e08 : decode_any 11969571 = Some (Store SZ4 13 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e0c *)
Lemma RF_inflate_x1e0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e0c)%Z)) : word) = Some 147088899. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e0c : is_ecall 147088899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e0c : decode_any 147088899 = Some (Load SZ4 false 12 8 140, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e10 *)
Lemma RF_inflate_x1e10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e10)%Z)) : word) = Some 32507283. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e10 : is_ecall 32507283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e10 : decode_any 32507283 = Some (OpImm ALU_ADD 11 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e14 *)
Lemma RF_inflate_x1e14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e14)%Z)) : word) = Some 583395043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e14 : is_ecall 583395043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e14 : decode_any 583395043 = Some (Branch BC_LTU 11 12 2604, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e18 *)
Lemma RF_inflate_x1e18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e18)%Z)) : word) = Some 134493571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e18 : is_ecall 134493571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e18 : decode_any 134493571 = Some (Load SZ8 true 11 8 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e1c *)
Lemma RF_inflate_x1e1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e1c)%Z)) : word) = Some 4293920403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e1c : is_ecall 4293920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e1c : decode_any 4293920403 = Some (OpImm ALU_ADD 13 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e20 *)
Lemma RF_inflate_x1e20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e20)%Z)) : word) = Some 13014587. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e20 : is_ecall 13014587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e20 : decode_any 13014587 = Some (Op32 ALU_SLL 12 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e24 *)
Lemma RF_inflate_x1e24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e24)%Z)) : word) = Some 4294332051. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e24 : is_ecall 4294332051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e24 : decode_any 4294332051 = Some (OpImm ALU_XOR 29 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e28 *)
Lemma RF_inflate_x1e28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e28)%Z)) : word) = Some 27194291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e28 : is_ecall 27194291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e28 : decode_any 27194291 = Some (Op ALU_AND 7 29 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e2c *)
Lemma RF_inflate_x1e2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e2c)%Z)) : word) = Some 2332179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e2c : is_ecall 2332179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e2c : decode_any 2332179 = Some (ShiftImm ALU_SLL 12 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e30 *)
Lemma RF_inflate_x1e30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e30)%Z)) : word) = Some 11929139. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e30 : is_ecall 11929139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e30 : decode_any 11929139 = Some (Op ALU_ADD 12 12 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e34 *)
Lemma RF_inflate_x1e34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e34)%Z)) : word) = Some 548824803. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e34 : is_ecall 548824803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e34 : decode_any 548824803 = Some (Branch BC_LTU 12 11 2572, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e38 *)
Lemma RF_inflate_x1e38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e38)%Z)) : word) = Some 11548339. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e38 : is_ecall 11548339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e38 : decode_any 11548339 = Some (Op ALU_SLTU 13 0 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e3c *)
Lemma RF_inflate_x1e3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e3c)%Z)) : word) = Some 1455635. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e3c : is_ecall 1455635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e3c : decode_any 1455635 = Some (OpImm ALU_SLTU 12 12 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e40 *)
Lemma RF_inflate_x1e40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e40)%Z)) : word) = Some 13026867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e40 : is_ecall 13026867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e40 : decode_any 13026867 = Some (Op ALU_XOR 12 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e44 *)
Lemma RF_inflate_x1e44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e44)%Z)) : word) = Some 503713507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e44 : is_ecall 503713507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e44 : decode_any 503713507 = Some (Branch BC_EQ 12 0 2556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e48 *)
Lemma RF_inflate_x1e48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e48)%Z)) : word) = Some 34183059. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e48 : is_ecall 34183059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e48 : decode_any 34183059 = Some (ShiftImm ALU_SLL 15 19 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e4c *)
Lemma RF_inflate_x1e4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e4c)%Z)) : word) = Some 34316179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e4c : is_ecall 34316179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e4c : decode_any 34316179 = Some (ShiftImm ALU_SLL 31 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e50 *)
Lemma RF_inflate_x1e50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e50)%Z)) : word) = Some 34068371. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e50 : is_ecall 34068371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e50 : decode_any 34068371 = Some (ShiftImm ALU_SRL 15 15 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e54 *)
Lemma RF_inflate_x1e54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e54)%Z)) : word) = Some 34592787. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e54 : is_ecall 34592787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e54 : decode_any 34592787 = Some (ShiftImm ALU_SRL 16 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e58 *)
Lemma RF_inflate_x1e58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e58)%Z)) : word) = Some 31447187. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e58 : is_ecall 31447187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e58 : decode_any 31447187 = Some (ShiftImm ALU_SRL 17 31 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e5c *)
Lemma RF_inflate_x1e5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e5c)%Z)) : word) = Some 852755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e5c : is_ecall 852755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e5c : decode_any 852755 = Some (OpImm ALU_ADD 6 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e60 *)
Lemma RF_inflate_x1e60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e60)%Z)) : word) = Some 624403. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e60 : is_ecall 624403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e60 : decode_any 624403 = Some (OpImm ALU_ADD 14 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e64 *)
Lemma RF_inflate_x1e64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e64)%Z)) : word) = Some 852627. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e64 : is_ecall 852627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e64 : decode_any 852627 = Some (OpImm ALU_ADD 5 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e68 *)
Lemma RF_inflate_x1e68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e68)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e68 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e68 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e6c *)
Lemma RF_inflate_x1e6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e6c)%Z)) : word) = Some 2331539. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e6c : is_ecall 2331539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e6c : decode_any 2331539 = Some (ShiftImm ALU_SLL 7 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e70 *)
Lemma RF_inflate_x1e70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e70)%Z)) : word) = Some 7701427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e70 : is_ecall 7701427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e70 : decode_any 7701427 = Some (Op ALU_ADD 7 11 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e74 *)
Lemma RF_inflate_x1e74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e74)%Z)) : word) = Some 2350595. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e74 : is_ecall 2350595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e74 : decode_any 2350595 = Some (Load SZ2 false 28 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e78 *)
Lemma RF_inflate_x1e78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e78)%Z)) : word) = Some 250755. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e78 : is_ecall 250755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e78 : decode_any 250755 = Some (Load SZ2 false 7 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e7c *)
Lemma RF_inflate_x1e7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e7c)%Z)) : word) = Some 17702419. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e7c : is_ecall 17702419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e7c : decode_any 17702419 = Some (ShiftImm ALU_SLL 28 28 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e80 *)
Lemma RF_inflate_x1e80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e80)%Z)) : word) = Some 8286003. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e80 : is_ecall 8286003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e80 : decode_any 8286003 = Some (Op ALU_OR 30 28 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e84 *)
Lemma RF_inflate_x1e84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e84)%Z)) : word) = Some 9393043. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e84 : is_ecall 9393043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e84 : decode_any 9393043 = Some (ShiftImm ALU_SRL 7 30 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e88 *)
Lemma RF_inflate_x1e88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e88)%Z)) : word) = Some 267648531. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e88 : is_ecall 267648531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e88 : decode_any 267648531 = Some (OpImm ALU_AND 28 7 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e8c *)
Lemma RF_inflate_x1e8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e8c)%Z)) : word) = Some 130543715. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e8c : is_ecall 130543715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e8c : decode_any 130543715 = Some (Branch BC_GEU 15 28 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e90 *)
Lemma RF_inflate_x1e90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e90)%Z)) : word) = Some 1476788835. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e90 : is_ecall 1476788835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e90 : decode_any 1476788835 = Some (Branch BC_EQ 12 0 1412, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e94 *)
Lemma RF_inflate_x1e94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e94)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e94 : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e94 : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e98 *)
Lemma RF_inflate_x1e98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e98)%Z)) : word) = Some 2098067. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e98 : is_ecall 2098067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e98 : decode_any 2098067 = Some (OpImm ALU_ADD 7 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1e9c *)
Lemma RF_inflate_x1e9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1e9c)%Z)) : word) = Some 443769571. Proof. vm_refl. Qed.
Lemma RE_inflate_x1e9c : is_ecall 443769571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1e9c : decode_any 443769571 = Some (Branch BC_LTU 6 7 2468, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ea0 *)
Lemma RF_inflate_x1ea0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ea0)%Z)) : word) = Some 66061203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ea0 : is_ecall 66061203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ea0 : decode_any 66061203 = Some (OpImm ALU_ADD 7 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ea4 *)
Lemma RF_inflate_x1ea4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ea4)%Z)) : word) = Some 418639587. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ea4 : is_ecall 418639587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ea4 : decode_any 418639587 = Some (Branch BC_LTU 7 15 2460, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ea8 *)
Lemma RF_inflate_x1ea8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ea8)%Z)) : word) = Some 181123. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ea8 : is_ecall 181123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ea8 : decode_any 181123 = Some (Load SZ1 false 7 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1eac *)
Lemma RF_inflate_x1eac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1eac)%Z)) : word) = Some 15963059. Proof. vm_refl. Qed.
Lemma RE_inflate_x1eac : is_ecall 15963059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1eac : decode_any 15963059 = Some (Op ALU_SLL 7 7 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1eb0 *)
Lemma RF_inflate_x1eb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1eb0)%Z)) : word) = Some 26447027. Proof. vm_refl. Qed.
Lemma RE_inflate_x1eb0 : is_ecall 26447027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1eb0 : decode_any 26447027 = Some (Op ALU_ADD 25 7 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1eb4 *)
Lemma RF_inflate_x1eb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1eb4)%Z)) : word) = Some 27194291. Proof. vm_refl. Qed.
Lemma RE_inflate_x1eb4 : is_ecall 27194291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1eb4 : decode_any 27194291 = Some (Op ALU_AND 7 29 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1eb8 *)
Lemma RF_inflate_x1eb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1eb8)%Z)) : word) = Some 2334227. Proof. vm_refl. Qed.
Lemma RE_inflate_x1eb8 : is_ecall 2334227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1eb8 : decode_any 2334227 = Some (ShiftImm ALU_SLL 28 7 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ebc *)
Lemma RF_inflate_x1ebc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ebc)%Z)) : word) = Some 12455475. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ebc : is_ecall 12455475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ebc : decode_any 12455475 = Some (Op ALU_ADD 28 28 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ec0 *)
Lemma RF_inflate_x1ec0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ec0)%Z)) : word) = Some 415129827. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ec0 : is_ecall 415129827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ec0 : decode_any 415129827 = Some (Branch BC_LTU 28 11 2432, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ec4 *)
Lemma RF_inflate_x1ec4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ec4)%Z)) : word) = Some 1213075. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ec4 : is_ecall 1213075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ec4 : decode_any 1213075 = Some (OpImm ALU_ADD 5 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ec8 *)
Lemma RF_inflate_x1ec8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ec8)%Z)) : word) = Some 8882067. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ec8 : is_ecall 8882067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ec8 : decode_any 8882067 = Some (OpImm ALU_ADD 15 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ecc *)
Lemma RF_inflate_x1ecc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ecc)%Z)) : word) = Some 1981971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ecc : is_ecall 1981971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ecc : decode_any 1981971 = Some (OpImm ALU_SLTU 28 28 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ed0 *)
Lemma RF_inflate_x1ed0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ed0)%Z)) : word) = Some 8849171. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ed0 : is_ecall 8849171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ed0 : decode_any 8849171 = Some (OpImm ALU_ADD 14 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ed4 *)
Lemma RF_inflate_x1ed4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ed4)%Z)) : word) = Some 4287137939. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ed4 : is_ecall 4287137939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ed4 : decode_any 4287137939 = Some (OpImm ALU_ADD 17 17 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ed8 *)
Lemma RF_inflate_x1ed8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ed8)%Z)) : word) = Some 29806131. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ed8 : is_ecall 29806131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ed8 : decode_any 29806131 = Some (Op ALU_XOR 28 13 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1edc *)
Lemma RF_inflate_x1edc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1edc)%Z)) : word) = Some 4294445075. Proof. vm_refl. Qed.
Lemma RE_inflate_x1edc : is_ecall 4294445075 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1edc : decode_any 4294445075 = Some (OpImm ALU_ADD 16 16 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ee0 *)
Lemma RF_inflate_x1ee0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ee0)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ee0 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ee0 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ee4 *)
Lemma RF_inflate_x1ee4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ee4)%Z)) : word) = Some 4161672419. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ee4 : is_ecall 4161672419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ee4 : decode_any 4161672419 = Some (Branch BC_NE 28 0 8072, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ee8 *)
Lemma RF_inflate_x1ee8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ee8)%Z)) : word) = Some 361758831. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ee8 : is_ecall 361758831 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ee8 : decode_any 361758831 = Some (Jal 0 2392, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1eec *)
Lemma RF_inflate_x1eec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1eec)%Z)) : word) = Some 268402323. Proof. vm_refl. Qed.
Lemma RE_inflate_x1eec : is_ecall 268402323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1eec : decode_any 268402323 = Some (OpImm ALU_AND 29 30 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ef0 *)
Lemma RF_inflate_x1ef0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ef0)%Z)) : word) = Some 15732627. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ef0 : is_ecall 15732627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ef0 : decode_any 15732627 = Some (OpImm ALU_ADD 31 0 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ef4 *)
Lemma RF_inflate_x1ef4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ef4)%Z)) : word) = Some 266332771. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ef4 : is_ecall 266332771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ef4 : decode_any 266332771 = Some (Branch BC_LTU 31 29 244, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ef8 *)
Lemma RF_inflate_x1ef8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ef8)%Z)) : word) = Some 61111. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ef8 : is_ecall 61111 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ef8 : decode_any 61111 = Some (Lui 29 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1efc *)
Lemma RF_inflate_x1efc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1efc)%Z)) : word) = Some 31424179. Proof. vm_refl. Qed.
Lemma RE_inflate_x1efc : is_ecall 31424179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1efc : decode_any 31424179 = Some (Op ALU_AND 29 30 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f00 *)
Lemma RF_inflate_x1f00 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f00)%Z)) : word) = Some 336498915. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f00 : is_ecall 336498915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f00 : decode_any 336498915 = Some (Branch BC_NE 29 0 2368, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f04 *)
Lemma RF_inflate_x1f04 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f04)%Z)) : word) = Some 16744339. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f04 : is_ecall 16744339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f04 : decode_any 16744339 = Some (OpImm ALU_AND 31 30 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f08 *)
Lemma RF_inflate_x1f08 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f08)%Z)) : word) = Some 33427379. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f08 : is_ecall 33427379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f08 : decode_any 33427379 = Some (Op ALU_ADD 31 28 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f0c *)
Lemma RF_inflate_x1f0c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f0c)%Z)) : word) = Some 32509587. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f0c : is_ecall 32509587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f0c : decode_any 32509587 = Some (OpImm ALU_ADD 29 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f10 *)
Lemma RF_inflate_x1f10 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f10)%Z)) : word) = Some 335472867. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f10 : is_ecall 335472867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f10 : decode_any 335472867 = Some (Branch BC_LTU 29 31 2352, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f14 *)
Lemma RF_inflate_x1f14 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f14)%Z)) : word) = Some 17784467. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f14 : is_ecall 17784467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f14 : decode_any 17784467 = Some (ShiftImm ALU_SRL 29 30 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f18 *)
Lemma RF_inflate_x1f18 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f18)%Z)) : word) = Some 4293922579. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f18 : is_ecall 4293922579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f18 : decode_any 4293922579 = Some (OpImm ALU_ADD 30 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f1c *)
Lemma RF_inflate_x1f1c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f1c)%Z)) : word) = Some 33496891. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f1c : is_ecall 33496891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f1c : decode_any 33496891 = Some (Op32 ALU_SLL 30 30 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f20 *)
Lemma RF_inflate_x1f20 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f20)%Z)) : word) = Some 4294922131. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f20 : is_ecall 4294922131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f20 : decode_any 4294922131 = Some (OpImm ALU_XOR 31 30 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f24 *)
Lemma RF_inflate_x1f24 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f24)%Z)) : word) = Some 33357619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f24 : is_ecall 33357619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f24 : decode_any 33357619 = Some (Op ALU_AND 30 25 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f28 *)
Lemma RF_inflate_x1f28 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f28)%Z)) : word) = Some 30367547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f28 : is_ecall 30367547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f28 : decode_any 30367547 = Some (Op32 ALU_SRL 30 30 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f2c *)
Lemma RF_inflate_x1f2c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f2c)%Z)) : word) = Some 31395635. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f2c : is_ecall 31395635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f2c : decode_any 31395635 = Some (Op ALU_ADD 30 30 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f30 *)
Lemma RF_inflate_x1f30 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f30)%Z)) : word) = Some 34545427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f30 : is_ecall 34545427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f30 : decode_any 34545427 = Some (ShiftImm ALU_SLL 30 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f34 *)
Lemma RF_inflate_x1f34 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f34)%Z)) : word) = Some 32463251. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f34 : is_ecall 32463251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f34 : decode_any 32463251 = Some (ShiftImm ALU_SRL 19 30 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f38 *)
Lemma RF_inflate_x1f38 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f38)%Z)) : word) = Some 12159411. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f38 : is_ecall 12159411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f38 : decode_any 12159411 = Some (Op ALU_ADD 19 19 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f3c *)
Lemma RF_inflate_x1f3c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f3c)%Z)) : word) = Some 280617699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f3c : is_ecall 280617699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f3c : decode_any 280617699 = Some (Branch BC_LTU 19 11 2308, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f40 *)
Lemma RF_inflate_x1f40 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f40)%Z)) : word) = Some 1685907. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f40 : is_ecall 1685907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f40 : decode_any 1685907 = Some (OpImm ALU_SLTU 19 19 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f44 *)
Lemma RF_inflate_x1f44 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f44)%Z)) : word) = Some 20367795. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f44 : is_ecall 20367795 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f44 : decode_any 20367795 = Some (Op ALU_XOR 19 13 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f48 *)
Lemma RF_inflate_x1f48 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f48)%Z)) : word) = Some 235506915. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f48 : is_ecall 235506915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f48 : decode_any 235506915 = Some (Branch BC_EQ 19 0 2296, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f4c *)
Lemma RF_inflate_x1f4c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f4c)%Z)) : word) = Some 34561811. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f4c : is_ecall 34561811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f4c : decode_any 34561811 = Some (ShiftImm ALU_SRL 30 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f50 *)
Lemma RF_inflate_x1f50 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f50)%Z)) : word) = Some 919955. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f50 : is_ecall 919955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f50 : decode_any 919955 = Some (OpImm ALU_ADD 19 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f54 *)
Lemma RF_inflate_x1f54 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f54)%Z)) : word) = Some 494099. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f54 : is_ecall 494099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f54 : decode_any 494099 = Some (OpImm ALU_ADD 20 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f58 *)
Lemma RF_inflate_x1f58 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f58)%Z)) : word) = Some 167187. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f58 : is_ecall 167187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f58 : decode_any 167187 = Some (OpImm ALU_ADD 26 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f5c *)
Lemma RF_inflate_x1f5c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f5c)%Z)) : word) = Some 3088147. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f5c : is_ecall 3088147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f5c : decode_any 3088147 = Some (ShiftImm ALU_SLL 30 30 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f60 *)
Lemma RF_inflate_x1f60 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f60)%Z)) : word) = Some 31821619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f60 : is_ecall 31821619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f60 : decode_any 31821619 = Some (Op ALU_ADD 30 11 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f64 *)
Lemma RF_inflate_x1f64 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f64)%Z)) : word) = Some 3103363. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f64 : is_ecall 3103363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f64 : decode_any 3103363 = Some (Load SZ2 false 21 30 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f68 *)
Lemma RF_inflate_x1f68 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f68)%Z)) : word) = Some 1007363. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f68 : is_ecall 1007363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f68 : decode_any 1007363 = Some (Load SZ2 false 30 30 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f6c *)
Lemma RF_inflate_x1f6c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f6c)%Z)) : word) = Some 17472147. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f6c : is_ecall 17472147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f6c : decode_any 17472147 = Some (ShiftImm ALU_SLL 21 21 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f70 *)
Lemma RF_inflate_x1f70 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f70)%Z)) : word) = Some 32173875. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f70 : is_ecall 32173875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f70 : decode_any 32173875 = Some (Op ALU_OR 30 21 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f74 *)
Lemma RF_inflate_x1f74 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f74)%Z)) : word) = Some 9394963. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f74 : is_ecall 9394963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f74 : decode_any 9394963 = Some (ShiftImm ALU_SRL 22 30 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f78 *)
Lemma RF_inflate_x1f78 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f78)%Z)) : word) = Some 268139155. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f78 : is_ecall 268139155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f78 : decode_any 268139155 = Some (OpImm ALU_AND 21 22 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f7c *)
Lemma RF_inflate_x1f7c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f7c)%Z)) : word) = Some 30051251. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f7c : is_ecall 30051251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f7c : decode_any 30051251 = Some (Op ALU_ADD 23 21 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f80 *)
Lemma RF_inflate_x1f80 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f80)%Z)) : word) = Some 125467747. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f80 : is_ecall 125467747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f80 : decode_any 125467747 = Some (Branch BC_GEU 20 23 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f84 *)
Lemma RF_inflate_x1f84 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f84)%Z)) : word) = Some 1409682019. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f84 : is_ecall 1409682019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f84 : decode_any 1409682019 = Some (Branch BC_EQ 12 0 1364, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f88 *)
Lemma RF_inflate_x1f88 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f88)%Z)) : word) = Some 1245971. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f88 : is_ecall 1245971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f88 : decode_any 1245971 = Some (OpImm ALU_ADD 6 6 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f8c *)
Lemma RF_inflate_x1f8c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f8c)%Z)) : word) = Some 2101011. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f8c : is_ecall 2101011 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f8c : decode_any 2101011 = Some (OpImm ALU_ADD 30 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f90 *)
Lemma RF_inflate_x1f90 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f90)%Z)) : word) = Some 199452899. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f90 : is_ecall 199452899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f90 : decode_any 199452899 = Some (Branch BC_LTU 6 30 2224, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f94 *)
Lemma RF_inflate_x1f94 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f94)%Z)) : word) = Some 66064147. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f94 : is_ecall 66064147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f94 : decode_any 66064147 = Some (OpImm ALU_ADD 30 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f98 *)
Lemma RF_inflate_x1f98 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f98)%Z)) : word) = Some 189752547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f98 : is_ecall 189752547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f98 : decode_any 189752547 = Some (Branch BC_LTU 30 20 2216, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1f9c *)
Lemma RF_inflate_x1f9c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1f9c)%Z)) : word) = Some 872195. Proof. vm_refl. Qed.
Lemma RE_inflate_x1f9c : is_ecall 872195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1f9c : decode_any 872195 = Some (Load SZ1 false 30 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fa0 *)
Lemma RF_inflate_x1fa0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fa0)%Z)) : word) = Some 21962547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fa0 : is_ecall 21962547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fa0 : decode_any 21962547 = Some (Op ALU_SLL 30 30 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fa4 *)
Lemma RF_inflate_x1fa4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fa4)%Z)) : word) = Some 27200691. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fa4 : is_ecall 27200691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fa4 : decode_any 27200691 = Some (Op ALU_ADD 25 30 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fa8 *)
Lemma RF_inflate_x1fa8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fa8)%Z)) : word) = Some 33357619. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fa8 : is_ecall 33357619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fa8 : decode_any 33357619 = Some (Op ALU_AND 30 25 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fac *)
Lemma RF_inflate_x1fac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fac)%Z)) : word) = Some 30367547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fac : is_ecall 30367547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fac : decode_any 30367547 = Some (Op32 ALU_SRL 30 30 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fb0 *)
Lemma RF_inflate_x1fb0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fb0)%Z)) : word) = Some 31395635. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fb0 : is_ecall 31395635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fb0 : decode_any 31395635 = Some (Op ALU_ADD 30 30 29, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fb4 *)
Lemma RF_inflate_x1fb4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fb4)%Z)) : word) = Some 34545427. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fb4 : is_ecall 34545427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fb4 : decode_any 34545427 = Some (ShiftImm ALU_SLL 30 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fb8 *)
Lemma RF_inflate_x1fb8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fb8)%Z)) : word) = Some 32463507. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fb8 : is_ecall 32463507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fb8 : decode_any 32463507 = Some (ShiftImm ALU_SRL 21 30 30, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fbc *)
Lemma RF_inflate_x1fbc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fbc)%Z)) : word) = Some 12225203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fbc : is_ecall 12225203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fbc : decode_any 12225203 = Some (Op ALU_ADD 21 21 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fc0 *)
Lemma RF_inflate_x1fc0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fc0)%Z)) : word) = Some 146464995. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fc0 : is_ecall 146464995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fc0 : decode_any 146464995 = Some (Branch BC_LTU 21 11 2176, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fc4 *)
Lemma RF_inflate_x1fc4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fc4)%Z)) : word) = Some 1903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fc4 : is_ecall 1903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fc4 : decode_any 1903891 = Some (OpImm ALU_ADD 26 26 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fc8 *)
Lemma RF_inflate_x1fc8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fc8)%Z)) : word) = Some 9046547. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fc8 : is_ecall 9046547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fc8 : decode_any 9046547 = Some (OpImm ALU_ADD 20 20 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fcc *)
Lemma RF_inflate_x1fcc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fcc)%Z)) : word) = Some 34561811. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fcc : is_ecall 34561811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fcc : decode_any 34561811 = Some (ShiftImm ALU_SRL 30 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fd0 *)
Lemma RF_inflate_x1fd0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fd0)%Z)) : word) = Some 1751699. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fd0 : is_ecall 1751699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fd0 : decode_any 1751699 = Some (OpImm ALU_SLTU 21 21 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fd4 *)
Lemma RF_inflate_x1fd4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fd4)%Z)) : word) = Some 22465203. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fd4 : is_ecall 22465203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fd4 : decode_any 22465203 = Some (Op ALU_XOR 21 13 21, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fd8 *)
Lemma RF_inflate_x1fd8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fd8)%Z)) : word) = Some 4287203731. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fd8 : is_ecall 4287203731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fd8 : decode_any 4287203731 = Some (OpImm ALU_ADD 19 19 4088, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fdc *)
Lemma RF_inflate_x1fdc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fdc)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fdc : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fdc : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fe0 *)
Lemma RF_inflate_x1fe0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fe0)%Z)) : word) = Some 4127891171. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fe0 : is_ecall 4127891171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fe0 : decode_any 4127891171 = Some (Branch BC_NE 21 0 8060, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fe4 *)
Lemma RF_inflate_x1fe4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fe4)%Z)) : word) = Some 97517679. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fe4 : is_ecall 97517679 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fe4 : decode_any 97517679 = Some (Jal 0 2140, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fe8 *)
Lemma RF_inflate_x1fe8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fe8)%Z)) : word) = Some 920211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fe8 : is_ecall 920211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fe8 : decode_any 920211 = Some (OpImm ALU_ADD 21 28 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1fec *)
Lemma RF_inflate_x1fec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1fec)%Z)) : word) = Some 232211. Proof. vm_refl. Qed.
Lemma RE_inflate_x1fec : is_ecall 232211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1fec : decode_any 232211 = Some (OpImm ALU_ADD 22 7 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ff0 *)
Lemma RF_inflate_x1ff0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ff0)%Z)) : word) = Some 167187. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ff0 : is_ecall 167187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ff0 : decode_any 167187 = Some (OpImm ALU_ADD 26 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ff4 *)
Lemma RF_inflate_x1ff4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ff4)%Z)) : word) = Some 46137455. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ff4 : is_ecall 46137455 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ff4 : decode_any 46137455 = Some (Jal 0 44, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ff8 *)
Lemma RF_inflate_x1ff8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ff8)%Z)) : word) = Some 58800003. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ff8 : is_ecall 58800003 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ff8 : decode_any 58800003 = Some (Load SZ8 true 15 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x1ffc *)
Lemma RF_inflate_x1ffc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x1ffc)%Z)) : word) = Some 4695683. Proof. vm_refl. Qed.
Lemma RE_inflate_x1ffc : is_ecall 4695683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x1ffc : decode_any 4695683 = Some (Load SZ4 true 13 15 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2000 *)
Lemma RF_inflate_x2000 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2000)%Z)) : word) = Some 29787571. Proof. vm_refl. Qed.
Lemma RE_inflate_x2000 : is_ecall 29787571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2000 : decode_any 29787571 = Some (Op ALU_ADD 11 13 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2004 *)
Lemma RF_inflate_x2004 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2004)%Z)) : word) = Some 29787835. Proof. vm_refl. Qed.
Lemma RE_inflate_x2004 : is_ecall 29787835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2004 : decode_any 29787835 = Some (Op32 ALU_ADD 13 13 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2008 *)
Lemma RF_inflate_x2008 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2008)%Z)) : word) = Some 45522147. Proof. vm_refl. Qed.
Lemma RE_inflate_x2008 : is_ecall 45522147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2008 : decode_any 45522147 = Some (Branch BC_NE 13 11 2104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x200c *)
Lemma RF_inflate_x200c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x200c)%Z)) : word) = Some 1094125371. Proof. vm_refl. Qed.
Lemma RE_inflate_x200c : is_ecall 1094125371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x200c : decode_any 1094125371 = Some (Op32 ALU_SUB 14 14 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2010 *)
Lemma RF_inflate_x2010 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2010)%Z)) : word) = Some 32765587. Proof. vm_refl. Qed.
Lemma RE_inflate_x2010 : is_ecall 32765587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2010 : decode_any 32765587 = Some (OpImm ALU_AND 13 7 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2014 *)
Lemma RF_inflate_x2014 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2014)%Z)) : word) = Some 268402323. Proof. vm_refl. Qed.
Lemma RE_inflate_x2014 : is_ecall 268402323 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2014 : decode_any 268402323 = Some (OpImm ALU_AND 29 30 255, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2018 *)
Lemma RF_inflate_x2018 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2018)%Z)) : word) = Some 14474419. Proof. vm_refl. Qed.
Lemma RE_inflate_x2018 : is_ecall 14474419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2018 : decode_any 14474419 = Some (Op ALU_SRL 25 25 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x201c *)
Lemma RF_inflate_x201c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x201c)%Z)) : word) = Some 12034595. Proof. vm_refl. Qed.
Lemma RE_inflate_x201c : is_ecall 12034595 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x201c : decode_any 12034595 = Some (Store SZ4 15 11 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2020 *)
Lemma RF_inflate_x2020 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2020)%Z)) : word) = Some 202077587. Proof. vm_refl. Qed.
Lemma RE_inflate_x2020 : is_ecall 202077587 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2020 : decode_any 202077587 = Some (OpImm ALU_AND 11 22 192, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2024 *)
Lemma RF_inflate_x2024 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2024)%Z)) : word) = Some 368355. Proof. vm_refl. Qed.
Lemma RE_inflate_x2024 : is_ecall 368355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2024 : decode_any 368355 = Some (Branch BC_NE 11 0 2076, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2028 *)
Lemma RF_inflate_x2028 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2028)%Z)) : word) = Some 58800259. Proof. vm_refl. Qed.
Lemma RE_inflate_x2028 : is_ecall 58800259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2028 : decode_any 58800259 = Some (Load SZ8 true 17 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x202c *)
Lemma RF_inflate_x202c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x202c)%Z)) : word) = Some 4760963. Proof. vm_refl. Qed.
Lemma RE_inflate_x202c : is_ecall 4760963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x202c : decode_any 4760963 = Some (Load SZ4 true 11 17 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2030 *)
Lemma RF_inflate_x2030 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2030)%Z)) : word) = Some 22382515. Proof. vm_refl. Qed.
Lemma RE_inflate_x2030 : is_ecall 22382515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2030 : decode_any 22382515 = Some (Op ALU_ADD 15 11 21, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2034 *)
Lemma RF_inflate_x2034 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2034)%Z)) : word) = Some 22382651. Proof. vm_refl. Qed.
Lemma RE_inflate_x2034 : is_ecall 22382651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2034 : decode_any 22382651 = Some (Op32 ALU_ADD 16 11 21, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2038 *)
Lemma RF_inflate_x2038 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2038)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x2038 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2038 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x203c *)
Lemma RF_inflate_x203c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x203c)%Z)) : word) = Some 16257763. Proof. vm_refl. Qed.
Lemma RE_inflate_x203c : is_ecall 16257763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x203c : decode_any 16257763 = Some (Branch BC_NE 16 15 2052, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2040 *)
Lemma RF_inflate_x2040 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2040)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x2040 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2040 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2044 *)
Lemma RF_inflate_x2044 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2044)%Z)) : word) = Some 23911603. Proof. vm_refl. Qed.
Lemma RE_inflate_x2044 : is_ecall 23911603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2044 : decode_any 23911603 = Some (Op ALU_SRL 25 25 22, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2048 *)
Lemma RF_inflate_x2048 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2048)%Z)) : word) = Some 1096223163. Proof. vm_refl. Qed.
Lemma RE_inflate_x2048 : is_ecall 1096223163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2048 : decode_any 1096223163 = Some (Op32 ALU_SUB 19 14 21, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x204c *)
Lemma RF_inflate_x204c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x204c)%Z)) : word) = Some 68089619. Proof. vm_refl. Qed.
Lemma RE_inflate_x204c : is_ecall 68089619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x204c : decode_any 68089619 = Some (OpImm ALU_AND 14 29 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2050 *)
Lemma RF_inflate_x2050 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2050)%Z)) : word) = Some 16294435. Proof. vm_refl. Qed.
Lemma RE_inflate_x2050 : is_ecall 16294435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2050 : decode_any 16294435 = Some (Store SZ4 17 15 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2054 *)
Lemma RF_inflate_x2054 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2054)%Z)) : word) = Some 403116131. Proof. vm_refl. Qed.
Lemma RE_inflate_x2054 : is_ecall 403116131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2054 : decode_any 403116131 = Some (Branch BC_NE 14 0 384, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2058 *)
Lemma RF_inflate_x2058 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2058)%Z)) : word) = Some 17782675. Proof. vm_refl. Qed.
Lemma RE_inflate_x2058 : is_ecall 17782675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2058 : decode_any 17782675 = Some (ShiftImm ALU_SRL 15 30 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x205c *)
Lemma RF_inflate_x205c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x205c)%Z)) : word) = Some 16709395. Proof. vm_refl. Qed.
Lemma RE_inflate_x205c : is_ecall 16709395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x205c : decode_any 16709395 = Some (OpImm ALU_AND 14 29 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2060 *)
Lemma RF_inflate_x2060 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2060)%Z)) : word) = Some 4288710675. Proof. vm_refl. Qed.
Lemma RE_inflate_x2060 : is_ecall 4288710675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2060 : decode_any 4288710675 = Some (OpImm ALU_ADD 16 1 4090, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2064 *)
Lemma RF_inflate_x2064 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2064)%Z)) : word) = Some 116664355. Proof. vm_refl. Qed.
Lemma RE_inflate_x2064 : is_ecall 116664355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2064 : decode_any 116664355 = Some (Store SZ4 8 15 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2068 *)
Lemma RF_inflate_x2068 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2068)%Z)) : word) = Some 115616291. Proof. vm_refl. Qed.
Lemma RE_inflate_x2068 : is_ecall 115616291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2068 : decode_any 115616291 = Some (Store SZ4 8 14 116, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x206c *)
Lemma RF_inflate_x206c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x206c)%Z)) : word) = Some 17048611. Proof. vm_refl. Qed.
Lemma RE_inflate_x206c : is_ecall 17048611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x206c : decode_any 17048611 = Some (Store SZ4 8 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2070 *)
Lemma RF_inflate_x2070 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2070)%Z)) : word) = Some 101123171. Proof. vm_refl. Qed.
Lemma RE_inflate_x2070 : is_ecall 101123171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2070 : decode_any 101123171 = Some (Branch BC_EQ 14 0 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2074 *)
Lemma RF_inflate_x2074 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2074)%Z)) : word) = Some 115996259. Proof. vm_refl. Qed.
Lemma RE_inflate_x2074 : is_ecall 115996259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2074 : decode_any 115996259 = Some (Branch BC_GEU 19 14 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2078 *)
Lemma RF_inflate_x2078 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2078)%Z)) : word) = Some 34183059. Proof. vm_refl. Qed.
Lemma RE_inflate_x2078 : is_ecall 34183059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2078 : decode_any 34183059 = Some (ShiftImm ALU_SLL 15 19 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x207c *)
Lemma RF_inflate_x207c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x207c)%Z)) : word) = Some 34018707. Proof. vm_refl. Qed.
Lemma RE_inflate_x207c : is_ecall 34018707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x207c : decode_any 34018707 = Some (ShiftImm ALU_SLL 11 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2080 *)
Lemma RF_inflate_x2080 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2080)%Z)) : word) = Some 34068371. Proof. vm_refl. Qed.
Lemma RE_inflate_x2080 : is_ecall 34068371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2080 : decode_any 34068371 = Some (ShiftImm ALU_SRL 15 15 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2084 *)
Lemma RF_inflate_x2084 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2084)%Z)) : word) = Some 33937427. Proof. vm_refl. Qed.
Lemma RE_inflate_x2084 : is_ecall 33937427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2084 : decode_any 33937427 = Some (ShiftImm ALU_SRL 16 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2088 *)
Lemma RF_inflate_x2088 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2088)%Z)) : word) = Some 854163. Proof. vm_refl. Qed.
Lemma RE_inflate_x2088 : is_ecall 854163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2088 : decode_any 854163 = Some (OpImm ALU_ADD 17 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x208c *)
Lemma RF_inflate_x208c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x208c)%Z)) : word) = Some 624019. Proof. vm_refl. Qed.
Lemma RE_inflate_x208c : is_ecall 624019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x208c : decode_any 624019 = Some (OpImm ALU_ADD 11 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2090 *)
Lemma RF_inflate_x2090 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2090)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x2090 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2090 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2094 *)
Lemma RF_inflate_x2094 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2094)%Z)) : word) = Some 852627. Proof. vm_refl. Qed.
Lemma RE_inflate_x2094 : is_ecall 852627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2094 : decode_any 852627 = Some (OpImm ALU_ADD 5 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2098 *)
Lemma RF_inflate_x2098 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2098)%Z)) : word) = Some 1141608035. Proof. vm_refl. Qed.
Lemma RE_inflate_x2098 : is_ecall 1141608035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2098 : decode_any 1141608035 = Some (Branch BC_EQ 23 0 1116, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x209c *)
Lemma RF_inflate_x209c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x209c)%Z)) : word) = Some 1607827. Proof. vm_refl. Qed.
Lemma RE_inflate_x209c : is_ecall 1607827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x209c : decode_any 1607827 = Some (OpImm ALU_ADD 17 17 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20a0 *)
Lemma RF_inflate_x20a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20a0)%Z)) : word) = Some 2098835. Proof. vm_refl. Qed.
Lemma RE_inflate_x20a0 : is_ecall 2098835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20a0 : decode_any 2098835 = Some (OpImm ALU_ADD 13 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20a4 *)
Lemma RF_inflate_x20a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20a4)%Z)) : word) = Some 2027482723. Proof. vm_refl. Qed.
Lemma RE_inflate_x20a4 : is_ecall 2027482723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20a4 : decode_any 2027482723 = Some (Branch BC_LTU 17 13 1948, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20a8 *)
Lemma RF_inflate_x20a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20a8)%Z)) : word) = Some 66061971. Proof. vm_refl. Qed.
Lemma RE_inflate_x20a8 : is_ecall 66061971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20a8 : decode_any 66061971 = Some (OpImm ALU_ADD 13 0 63, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20ac *)
Lemma RF_inflate_x20ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20ac)%Z)) : word) = Some 2029447779. Proof. vm_refl. Qed.
Lemma RE_inflate_x20ac : is_ecall 2029447779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20ac : decode_any 2029447779 = Some (Branch BC_LTU 13 15 1940, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20b0 *)
Lemma RF_inflate_x20b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20b0)%Z)) : word) = Some 180995. Proof. vm_refl. Qed.
Lemma RE_inflate_x20b0 : is_ecall 180995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20b0 : decode_any 180995 = Some (Load SZ1 false 6 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20b4 *)
Lemma RF_inflate_x20b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20b4)%Z)) : word) = Some 1214099. Proof. vm_refl. Qed.
Lemma RE_inflate_x20b4 : is_ecall 1214099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20b4 : decode_any 1214099 = Some (OpImm ALU_ADD 13 5 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20b8 *)
Lemma RF_inflate_x20b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20b8)%Z)) : word) = Some 8750483. Proof. vm_refl. Qed.
Lemma RE_inflate_x20b8 : is_ecall 8750483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20b8 : decode_any 8750483 = Some (OpImm ALU_ADD 11 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20bc *)
Lemma RF_inflate_x20bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20bc)%Z)) : word) = Some 15930035. Proof. vm_refl. Qed.
Lemma RE_inflate_x20bc : is_ecall 15930035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20bc : decode_any 15930035 = Some (Op ALU_SLL 5 6 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20c0 *)
Lemma RF_inflate_x20c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20c0)%Z)) : word) = Some 8882067. Proof. vm_refl. Qed.
Lemma RE_inflate_x20c0 : is_ecall 8882067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20c0 : decode_any 8882067 = Some (OpImm ALU_ADD 15 15 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20c4 *)
Lemma RF_inflate_x20c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20c4)%Z)) : word) = Some 26381491. Proof. vm_refl. Qed.
Lemma RE_inflate_x20c4 : is_ecall 26381491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20c4 : decode_any 26381491 = Some (Op ALU_ADD 25 5 25, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20c8 *)
Lemma RF_inflate_x20c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20c8)%Z)) : word) = Some 4294675355. Proof. vm_refl. Qed.
Lemma RE_inflate_x20c8 : is_ecall 4294675355 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20c8 : decode_any 4294675355 = Some (OpImm32 23 23 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20cc *)
Lemma RF_inflate_x20cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20cc)%Z)) : word) = Some 426643. Proof. vm_refl. Qed.
Lemma RE_inflate_x20cc : is_ecall 426643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20cc : decode_any 426643 = Some (OpImm ALU_ADD 5 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20d0 *)
Lemma RF_inflate_x20d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20d0)%Z)) : word) = Some 4245152995. Proof. vm_refl. Qed.
Lemma RE_inflate_x20d0 : is_ecall 4245152995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20d0 : decode_any 4245152995 = Some (Branch BC_LTU 15 16 8136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20d4 *)
Lemma RF_inflate_x20d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20d4)%Z)) : word) = Some 25165935. Proof. vm_refl. Qed.
Lemma RE_inflate_x20d4 : is_ecall 25165935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20d4 : decode_any 25165935 = Some (Jal 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20d8 *)
Lemma RF_inflate_x20d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20d8)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x20d8 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20d8 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20dc *)
Lemma RF_inflate_x20dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20dc)%Z)) : word) = Some 92274799. Proof. vm_refl. Qed.
Lemma RE_inflate_x20dc : is_ecall 92274799 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20dc : decode_any 92274799 = Some (Jal 0 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20e0 *)
Lemma RF_inflate_x20e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20e0)%Z)) : word) = Some 853651. Proof. vm_refl. Qed.
Lemma RE_inflate_x20e0 : is_ecall 853651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20e0 : decode_any 853651 = Some (OpImm ALU_ADD 13 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20e4 *)
Lemma RF_inflate_x20e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20e4)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x20e4 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20e4 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20e8 *)
Lemma RF_inflate_x20e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20e8)%Z)) : word) = Some 624019. Proof. vm_refl. Qed.
Lemma RE_inflate_x20e8 : is_ecall 624019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20e8 : decode_any 624019 = Some (OpImm ALU_ADD 11 19 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20ec *)
Lemma RF_inflate_x20ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20ec)%Z)) : word) = Some 32507411. Proof. vm_refl. Qed.
Lemma RE_inflate_x20ec : is_ecall 32507411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20ec : decode_any 32507411 = Some (OpImm ALU_ADD 12 0 31, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20f0 *)
Lemma RF_inflate_x20f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20f0)%Z)) : word) = Some 1961257059. Proof. vm_refl. Qed.
Lemma RE_inflate_x20f0 : is_ecall 1961257059 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20f0 : decode_any 1961257059 = Some (Branch BC_LTU 12 14 1872, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20f4 *)
Lemma RF_inflate_x20f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20f4)%Z)) : word) = Some 4293920275. Proof. vm_refl. Qed.
Lemma RE_inflate_x20f4 : is_ecall 4293920275 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20f4 : decode_any 4293920275 = Some (OpImm ALU_ADD 12 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20f8 *)
Lemma RF_inflate_x20f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20f8)%Z)) : word) = Some 117712771. Proof. vm_refl. Qed.
Lemma RE_inflate_x20f8 : is_ecall 117712771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20f8 : decode_any 117712771 = Some (Load SZ4 true 15 8 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x20fc *)
Lemma RF_inflate_x20fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x20fc)%Z)) : word) = Some 58800259. Proof. vm_refl. Qed.
Lemma RE_inflate_x20fc : is_ecall 58800259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x20fc : decode_any 58800259 = Some (Load SZ8 true 17 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2100 *)
Lemma RF_inflate_x2100 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2100)%Z)) : word) = Some 4761603. Proof. vm_refl. Qed.
Lemma RE_inflate_x2100 : is_ecall 4761603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2100 : decode_any 4761603 = Some (Load SZ4 true 16 17 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2104 *)
Lemma RF_inflate_x2104 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2104)%Z)) : word) = Some 15078971. Proof. vm_refl. Qed.
Lemma RE_inflate_x2104 : is_ecall 15078971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2104 : decode_any 15078971 = Some (Op32 ALU_SLL 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2108 *)
Lemma RF_inflate_x2108 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2108)%Z)) : word) = Some 4294329875. Proof. vm_refl. Qed.
Lemma RE_inflate_x2108 : is_ecall 4294329875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2108 : decode_any 4294329875 = Some (OpImm ALU_XOR 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x210c *)
Lemma RF_inflate_x210c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x210c)%Z)) : word) = Some 13432371. Proof. vm_refl. Qed.
Lemma RE_inflate_x210c : is_ecall 13432371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x210c : decode_any 13432371 = Some (Op ALU_AND 12 25 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2110 *)
Lemma RF_inflate_x2110 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2110)%Z)) : word) = Some 13076019. Proof. vm_refl. Qed.
Lemma RE_inflate_x2110 : is_ecall 13076019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2110 : decode_any 13076019 = Some (Op ALU_ADD 12 15 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2114 *)
Lemma RF_inflate_x2114 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2114)%Z)) : word) = Some 1088784827. Proof. vm_refl. Qed.
Lemma RE_inflate_x2114 : is_ecall 1088784827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2114 : decode_any 1088784827 = Some (Op32 ALU_SUB 19 11 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2118 *)
Lemma RF_inflate_x2118 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2118)%Z)) : word) = Some 15522995. Proof. vm_refl. Qed.
Lemma RE_inflate_x2118 : is_ecall 15522995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2118 : decode_any 15522995 = Some (Op ALU_SRL 25 25 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x211c *)
Lemma RF_inflate_x211c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x211c)%Z)) : word) = Some 15206195. Proof. vm_refl. Qed.
Lemma RE_inflate_x211c : is_ecall 15206195 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x211c : decode_any 15206195 = Some (Op ALU_ADD 14 16 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2120 *)
Lemma RF_inflate_x2120 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2120)%Z)) : word) = Some 113518627. Proof. vm_refl. Qed.
Lemma RE_inflate_x2120 : is_ecall 113518627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2120 : decode_any 113518627 = Some (Store SZ4 8 12 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2124 *)
Lemma RF_inflate_x2124 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2124)%Z)) : word) = Some 15245859. Proof. vm_refl. Qed.
Lemma RE_inflate_x2124 : is_ecall 15245859 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2124 : decode_any 15245859 = Some (Store SZ4 17 14 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2128 *)
Lemma RF_inflate_x2128 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2128)%Z)) : word) = Some 429331. Proof. vm_refl. Qed.
Lemma RE_inflate_x2128 : is_ecall 429331 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2128 : decode_any 429331 = Some (OpImm ALU_ADD 26 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x212c *)
Lemma RF_inflate_x212c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x212c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x212c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x212c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2130 *)
Lemma RF_inflate_x2130 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2130)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x2130 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2130 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2134 *)
Lemma RF_inflate_x2134 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2134)%Z)) : word) = Some 4289758739. Proof. vm_refl. Qed.
Lemma RE_inflate_x2134 : is_ecall 4289758739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2134 : decode_any 4289758739 = Some (OpImm ALU_ADD 12 1 4091, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2138 *)
Lemma RF_inflate_x2138 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2138)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x2138 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2138 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x213c *)
Lemma RF_inflate_x213c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x213c)%Z)) : word) = Some 117520131. Proof. vm_refl. Qed.
Lemma RE_inflate_x213c : is_ecall 117520131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x213c : decode_any 117520131 = Some (Load SZ8 true 14 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2140 *)
Lemma RF_inflate_x2140 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2140)%Z)) : word) = Some 1074203747. Proof. vm_refl. Qed.
Lemma RE_inflate_x2140 : is_ecall 1074203747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2140 : decode_any 1074203747 = Some (Branch BC_EQ 14 0 1048, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2144 *)
Lemma RF_inflate_x2144 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2144)%Z)) : word) = Some 117728771. Proof. vm_refl. Qed.
Lemma RE_inflate_x2144 : is_ecall 117728771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2144 : decode_any 117728771 = Some (Load SZ4 false 12 8 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2148 *)
Lemma RF_inflate_x2148 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2148)%Z)) : word) = Some 92354435. Proof. vm_refl. Qed.
Lemma RE_inflate_x2148 : is_ecall 92354435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2148 : decode_any 92354435 = Some (Load SZ8 true 15 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x214c *)
Lemma RF_inflate_x214c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x214c)%Z)) : word) = Some 1088915259. Proof. vm_refl. Qed.
Lemma RE_inflate_x214c : is_ecall 1088915259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x214c : decode_any 1088915259 = Some (Op32 ALU_SUB 14 15 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2150 *)
Lemma RF_inflate_x2150 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2150)%Z)) : word) = Some 395163. Proof. vm_refl. Qed.
Lemma RE_inflate_x2150 : is_ecall 395163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2150 : decode_any 395163 = Some (OpImm32 15 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2154 *)
Lemma RF_inflate_x2154 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2154)%Z)) : word) = Some 49772643. Proof. vm_refl. Qed.
Lemma RE_inflate_x2154 : is_ecall 49772643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2154 : decode_any 49772643 = Some (Branch BC_GEU 14 15 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2158 *)
Lemma RF_inflate_x2158 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2158)%Z)) : word) = Some 79964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x2158 : is_ecall 79964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2158 : decode_any 79964035 = Some (Load SZ4 true 15 8 76, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x215c *)
Lemma RF_inflate_x215c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x215c)%Z)) : word) = Some 1088816699. Proof. vm_refl. Qed.
Lemma RE_inflate_x215c : is_ecall 1088816699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x215c : decode_any 1088816699 = Some (Op32 ALU_SUB 12 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2160 *)
Lemma RF_inflate_x2160 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2160)%Z)) : word) = Some 80213091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2160 : is_ecall 80213091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2160 : decode_any 80213091 = Some (Branch BC_GEU 15 12 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2164 *)
Lemma RF_inflate_x2164 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2164)%Z)) : word) = Some 58799875. Proof. vm_refl. Qed.
Lemma RE_inflate_x2164 : is_ecall 58799875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2164 : decode_any 58799875 = Some (Load SZ8 true 14 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2168 *)
Lemma RF_inflate_x2168 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2168)%Z)) : word) = Some 468739. Proof. vm_refl. Qed.
Lemma RE_inflate_x2168 : is_ecall 468739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2168 : decode_any 468739 = Some (Load SZ4 true 14 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x216c *)
Lemma RF_inflate_x216c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x216c)%Z)) : word) = Some 34016867. Proof. vm_refl. Qed.
Lemma RE_inflate_x216c : is_ecall 34016867 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x216c : decode_any 34016867 = Some (Branch BC_EQ 14 0 60, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2170 *)
Lemma RF_inflate_x2170 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2170)%Z)) : word) = Some 4294886935. Proof. vm_refl. Qed.
Lemma RE_inflate_x2170 : is_ecall 4294886935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2170 : decode_any 4294886935 = Some (Auipc 12 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2174 *)
Lemma RF_inflate_x2174 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2174)%Z)) : word) = Some 3331720723. Proof. vm_refl. Qed.
Lemma RE_inflate_x2174 : is_ecall 3331720723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2174 : decode_any 3331720723 = Some (OpImm ALU_ADD 12 12 3177, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2178 *)
Lemma RF_inflate_x2178 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2178)%Z)) : word) = Some 46577699. Proof. vm_refl. Qed.
Lemma RE_inflate_x2178 : is_ecall 46577699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2178 : decode_any 46577699 = Some (Store SZ8 13 12 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x217c *)
Lemma RF_inflate_x217c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x217c)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x217c : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x217c : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2180 *)
Lemma RF_inflate_x2180 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2180)%Z)) : word) = Some 4280275055. Proof. vm_refl. Qed.
Lemma RE_inflate_x2180 : is_ecall 4280275055 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2180 : decode_any 4280275055 = Some (Jal 0 2088944, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2184 *)
Lemma RF_inflate_x2184 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2184)%Z)) : word) = Some 1791290979. Proof. vm_refl. Qed.
Lemma RE_inflate_x2184 : is_ecall 1791290979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2184 : decode_any 1791290979 = Some (Branch BC_LTU 9 12 1724, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2188 *)
Lemma RF_inflate_x2188 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2188)%Z)) : word) = Some 9450931. Proof. vm_refl. Qed.
Lemma RE_inflate_x2188 : is_ecall 9450931 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2188 : decode_any 9450931 = Some (Op ALU_SLTU 11 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x218c *)
Lemma RF_inflate_x218c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x218c)%Z)) : word) = Some 12895923. Proof. vm_refl. Qed.
Lemma RE_inflate_x218c : is_ecall 12895923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x218c : decode_any 12895923 = Some (Op ALU_XOR 13 9 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2190 *)
Lemma RF_inflate_x2190 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2190)%Z)) : word) = Some 1488531. Proof. vm_refl. Qed.
Lemma RE_inflate_x2190 : is_ecall 1488531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2190 : decode_any 1488531 = Some (OpImm ALU_SLTU 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2194 *)
Lemma RF_inflate_x2194 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2194)%Z)) : word) = Some 14009779. Proof. vm_refl. Qed.
Lemma RE_inflate_x2194 : is_ecall 14009779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2194 : decode_any 14009779 = Some (Op ALU_XOR 11 11 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2198 *)
Lemma RF_inflate_x2198 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2198)%Z)) : word) = Some 1778746467. Proof. vm_refl. Qed.
Lemma RE_inflate_x2198 : is_ecall 1778746467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2198 : decode_any 1778746467 = Some (Branch BC_EQ 11 0 1704, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x219c *)
Lemma RF_inflate_x219c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x219c)%Z)) : word) = Some 113518211. Proof. vm_refl. Qed.
Lemma RE_inflate_x219c : is_ecall 113518211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x219c : decode_any 113518211 = Some (Load SZ4 true 13 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21a0 *)
Lemma RF_inflate_x21a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21a0)%Z)) : word) = Some 1086621107. Proof. vm_refl. Qed.
Lemma RE_inflate_x21a0 : is_ecall 1086621107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21a0 : decode_any 1086621107 = Some (Op ALU_SUB 11 9 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21a4 *)
Lemma RF_inflate_x21a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21a4)%Z)) : word) = Some 125829231. Proof. vm_refl. Qed.
Lemma RE_inflate_x21a4 : is_ecall 125829231 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21a4 : decode_any 125829231 = Some (Jal 0 120, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21a8 *)
Lemma RF_inflate_x21a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21a8)%Z)) : word) = Some 84157827. Proof. vm_refl. Qed.
Lemma RE_inflate_x21a8 : is_ecall 84157827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21a8 : decode_any 84157827 = Some (Load SZ4 true 11 8 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21ac *)
Lemma RF_inflate_x21ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21ac)%Z)) : word) = Some 80080995. Proof. vm_refl. Qed.
Lemma RE_inflate_x21ac : is_ecall 80080995 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21ac : decode_any 80080995 = Some (Branch BC_GEU 11 12 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21b0 *)
Lemma RF_inflate_x21b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21b0)%Z)) : word) = Some 75769603. Proof. vm_refl. Qed.
Lemma RE_inflate_x21b0 : is_ecall 75769603 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21b0 : decode_any 75769603 = Some (Load SZ4 true 14 8 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21b4 *)
Lemma RF_inflate_x21b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21b4)%Z)) : word) = Some 1085670971. Proof. vm_refl. Qed.
Lemma RE_inflate_x21b4 : is_ecall 1085670971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21b4 : decode_any 1085670971 = Some (Op32 ALU_SUB 12 12 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21b8 *)
Lemma RF_inflate_x21b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21b8)%Z)) : word) = Some 92550787. Proof. vm_refl. Qed.
Lemma RE_inflate_x21b8 : is_ecall 92550787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21b8 : decode_any 92550787 = Some (Load SZ8 true 13 8 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21bc *)
Lemma RF_inflate_x21bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21bc)%Z)) : word) = Some 1086785339. Proof. vm_refl. Qed.
Lemma RE_inflate_x21bc : is_ecall 1086785339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21bc : decode_any 1086785339 = Some (Op32 ALU_SUB 14 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21c0 *)
Lemma RF_inflate_x21c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21c0)%Z)) : word) = Some 34019091. Proof. vm_refl. Qed.
Lemma RE_inflate_x21c0 : is_ecall 34019091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21c0 : decode_any 34019091 = Some (ShiftImm ALU_SLL 14 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21c4 *)
Lemma RF_inflate_x21c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21c4)%Z)) : word) = Some 34035091. Proof. vm_refl. Qed.
Lemma RE_inflate_x21c4 : is_ecall 34035091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21c4 : decode_any 34035091 = Some (ShiftImm ALU_SRL 11 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21c8 *)
Lemma RF_inflate_x21c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21c8)%Z)) : word) = Some 13993395. Proof. vm_refl. Qed.
Lemma RE_inflate_x21c8 : is_ecall 13993395 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21c8 : decode_any 13993395 = Some (Op ALU_ADD 11 11 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21cc *)
Lemma RF_inflate_x21cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21cc)%Z)) : word) = Some 47578211. Proof. vm_refl. Qed.
Lemma RE_inflate_x21cc : is_ecall 47578211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21cc : decode_any 47578211 = Some (Branch BC_GEU 11 13 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21d0 *)
Lemma RF_inflate_x21d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21d0)%Z)) : word) = Some 1728053359. Proof. vm_refl. Qed.
Lemma RE_inflate_x21d0 : is_ecall 1728053359 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21d0 : decode_any 1728053359 = Some (Jal 0 1648, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21d4 *)
Lemma RF_inflate_x21d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21d4)%Z)) : word) = Some 4294887191. Proof. vm_refl. Qed.
Lemma RE_inflate_x21d4 : is_ecall 4294887191 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21d4 : decode_any 4294887191 = Some (Auipc 14 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21d8 *)
Lemma RF_inflate_x21d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21d8)%Z)) : word) = Some 3770091283. Proof. vm_refl. Qed.
Lemma RE_inflate_x21d8 : is_ecall 3770091283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21d8 : decode_any 3770091283 = Some (OpImm ALU_ADD 14 14 3595, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21dc *)
Lemma RF_inflate_x21dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21dc)%Z)) : word) = Some 48674851. Proof. vm_refl. Qed.
Lemma RE_inflate_x21dc : is_ecall 48674851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21dc : decode_any 48674851 = Some (Store SZ8 13 14 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21e0 *)
Lemma RF_inflate_x21e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21e0)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x21e0 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21e0 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21e4 *)
Lemma RF_inflate_x21e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21e4)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x21e4 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21e4 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21e8 *)
Lemma RF_inflate_x21e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21e8)%Z)) : word) = Some 4171223151. Proof. vm_refl. Qed.
Lemma RE_inflate_x21e8 : is_ecall 4171223151 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21e8 : decode_any 4171223151 = Some (Jal 0 2088840, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21ec *)
Lemma RF_inflate_x21ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21ec)%Z)) : word) = Some 92550787. Proof. vm_refl. Qed.
Lemma RE_inflate_x21ec : is_ecall 92550787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21ec : decode_any 92550787 = Some (Load SZ8 true 13 8 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21f0 *)
Lemma RF_inflate_x21f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21f0)%Z)) : word) = Some 1086686651. Proof. vm_refl. Qed.
Lemma RE_inflate_x21f0 : is_ecall 1086686651 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21f0 : decode_any 1086686651 = Some (Op32 ALU_SUB 11 11 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21f4 *)
Lemma RF_inflate_x21f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21f4)%Z)) : word) = Some 33920403. Proof. vm_refl. Qed.
Lemma RE_inflate_x21f4 : is_ecall 33920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21f4 : decode_any 33920403 = Some (ShiftImm ALU_SLL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21f8 *)
Lemma RF_inflate_x21f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21f8)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_x21f8 : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21f8 : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x21fc *)
Lemma RF_inflate_x21fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x21fc)%Z)) : word) = Some 11961779. Proof. vm_refl. Qed.
Lemma RE_inflate_x21fc : is_ecall 11961779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x21fc : decode_any 11961779 = Some (Op ALU_ADD 11 13 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2200 *)
Lemma RF_inflate_x2200 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2200)%Z)) : word) = Some 1691738211. Proof. vm_refl. Qed.
Lemma RE_inflate_x2200 : is_ecall 1691738211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2200 : decode_any 1691738211 = Some (Branch BC_LTU 11 13 1600, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2204 *)
Lemma RF_inflate_x2204 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2204)%Z)) : word) = Some 13645491. Proof. vm_refl. Qed.
Lemma RE_inflate_x2204 : is_ecall 13645491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2204 : decode_any 13645491 = Some (Op ALU_SLTU 13 0 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2208 *)
Lemma RF_inflate_x2208 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2208)%Z)) : word) = Some 1423123. Proof. vm_refl. Qed.
Lemma RE_inflate_x2208 : is_ecall 1423123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2208 : decode_any 1423123 = Some (OpImm ALU_SLTU 14 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x220c *)
Lemma RF_inflate_x220c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x220c)%Z)) : word) = Some 15124147. Proof. vm_refl. Qed.
Lemma RE_inflate_x220c : is_ecall 15124147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x220c : decode_any 15124147 = Some (Op ALU_XOR 13 13 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2210 *)
Lemma RF_inflate_x2210 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2210)%Z)) : word) = Some 1644595299. Proof. vm_refl. Qed.
Lemma RE_inflate_x2210 : is_ecall 1644595299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2210 : decode_any 1644595299 = Some (Branch BC_EQ 13 0 1584, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2214 *)
Lemma RF_inflate_x2214 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2214)%Z)) : word) = Some 113518211. Proof. vm_refl. Qed.
Lemma RE_inflate_x2214 : is_ecall 113518211 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2214 : decode_any 113518211 = Some (Load SZ4 true 13 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2218 *)
Lemma RF_inflate_x2218 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2218)%Z)) : word) = Some 14050403. Proof. vm_refl. Qed.
Lemma RE_inflate_x2218 : is_ecall 14050403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2218 : decode_any 14050403 = Some (Branch BC_LTU 12 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x221c *)
Lemma RF_inflate_x221c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x221c)%Z)) : word) = Some 427539. Proof. vm_refl. Qed.
Lemma RE_inflate_x221c : is_ecall 427539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x221c : decode_any 427539 = Some (OpImm ALU_ADD 12 13 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2220 *)
Lemma RF_inflate_x2220 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2220)%Z)) : word) = Some 117520131. Proof. vm_refl. Qed.
Lemma RE_inflate_x2220 : is_ecall 117520131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2220 : decode_any 117520131 = Some (Load SZ8 true 14 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2224 *)
Lemma RF_inflate_x2224 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2224)%Z)) : word) = Some 15098979. Proof. vm_refl. Qed.
Lemma RE_inflate_x2224 : is_ecall 15098979 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2224 : decode_any 15098979 = Some (Branch BC_LTU 12 14 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2228 *)
Lemma RF_inflate_x2228 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2228)%Z)) : word) = Some 460307. Proof. vm_refl. Qed.
Lemma RE_inflate_x2228 : is_ecall 460307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2228 : decode_any 460307 = Some (OpImm ALU_ADD 12 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x222c *)
Lemma RF_inflate_x222c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x222c)%Z)) : word) = Some 1086785339. Proof. vm_refl. Qed.
Lemma RE_inflate_x222c : is_ecall 1086785339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x222c : decode_any 1086785339 = Some (Op32 ALU_SUB 14 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2230 *)
Lemma RF_inflate_x2230 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2230)%Z)) : word) = Some 115423267. Proof. vm_refl. Qed.
Lemma RE_inflate_x2230 : is_ecall 115423267 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2230 : decode_any 115423267 = Some (Store SZ8 2 14 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2234 *)
Lemma RF_inflate_x2234 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2234)%Z)) : word) = Some 1086752443. Proof. vm_refl. Qed.
Lemma RE_inflate_x2234 : is_ecall 1086752443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2234 : decode_any 1086752443 = Some (Op32 ALU_SUB 13 13 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2238 *)
Lemma RF_inflate_x2238 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2238)%Z)) : word) = Some 114566691. Proof. vm_refl. Qed.
Lemma RE_inflate_x2238 : is_ecall 114566691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2238 : decode_any 114566691 = Some (Store SZ4 8 13 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x223c *)
Lemma RF_inflate_x223c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x223c)%Z)) : word) = Some 362131. Proof. vm_refl. Qed.
Lemma RE_inflate_x223c : is_ecall 362131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x223c : decode_any 362131 = Some (OpImm ALU_ADD 13 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2240 *)
Lemma RF_inflate_x2240 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2240)%Z)) : word) = Some 296723. Proof. vm_refl. Qed.
Lemma RE_inflate_x2240 : is_ecall 296723 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2240 : decode_any 296723 = Some (OpImm ALU_ADD 14 9 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2244 *)
Lemma RF_inflate_x2244 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2244)%Z)) : word) = Some 1476243. Proof. vm_refl. Qed.
Lemma RE_inflate_x2244 : is_ecall 1476243 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2244 : decode_any 1476243 = Some (OpImm ALU_ADD 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2248 *)
Lemma RF_inflate_x2248 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2248)%Z)) : word) = Some 2099091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2248 : is_ecall 2099091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2248 : decode_any 2099091 = Some (OpImm ALU_ADD 15 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x224c *)
Lemma RF_inflate_x224c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x224c)%Z)) : word) = Some 1593240163. Proof. vm_refl. Qed.
Lemma RE_inflate_x224c : is_ecall 1593240163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x224c : decode_any 1593240163 = Some (Branch BC_LTU 13 15 1524, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2250 *)
Lemma RF_inflate_x2250 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2250)%Z)) : word) = Some 1509139. Proof. vm_refl. Qed.
Lemma RE_inflate_x2250 : is_ecall 1509139 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2250 : decode_any 1509139 = Some (OpImm ALU_ADD 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2254 *)
Lemma RF_inflate_x2254 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2254)%Z)) : word) = Some 1593271907. Proof. vm_refl. Qed.
Lemma RE_inflate_x2254 : is_ecall 1593271907 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2254 : decode_any 1593271907 = Some (Branch BC_LTU 14 15 1516, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2258 *)
Lemma RF_inflate_x2258 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2258)%Z)) : word) = Some 378883. Proof. vm_refl. Qed.
Lemma RE_inflate_x2258 : is_ecall 378883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2258 : decode_any 378883 = Some (Load SZ1 false 16 11 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x225c *)
Lemma RF_inflate_x225c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x225c)%Z)) : word) = Some 1410451. Proof. vm_refl. Qed.
Lemma RE_inflate_x225c : is_ecall 1410451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x225c : decode_any 1410451 = Some (OpImm ALU_ADD 11 11 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2260 *)
Lemma RF_inflate_x2260 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2260)%Z)) : word) = Some 1345427. Proof. vm_refl. Qed.
Lemma RE_inflate_x2260 : is_ecall 1345427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2260 : decode_any 1345427 = Some (OpImm ALU_ADD 15 9 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2264 *)
Lemma RF_inflate_x2264 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2264)%Z)) : word) = Some 4294313499. Proof. vm_refl. Qed.
Lemma RE_inflate_x2264 : is_ecall 4294313499 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2264 : decode_any 4294313499 = Some (OpImm32 12 12 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2268 *)
Lemma RF_inflate_x2268 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2268)%Z)) : word) = Some 17072163. Proof. vm_refl. Qed.
Lemma RE_inflate_x2268 : is_ecall 17072163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2268 : decode_any 17072163 = Some (Store SZ1 9 16 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x226c *)
Lemma RF_inflate_x226c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x226c)%Z)) : word) = Some 492691. Proof. vm_refl. Qed.
Lemma RE_inflate_x226c : is_ecall 492691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x226c : decode_any 492691 = Some (OpImm ALU_ADD 9 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2270 *)
Lemma RF_inflate_x2270 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2270)%Z)) : word) = Some 4228258531. Proof. vm_refl. Qed.
Lemma RE_inflate_x2270 : is_ecall 4228258531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2270 : decode_any 4228258531 = Some (Branch BC_NE 12 0 8148, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2274 *)
Lemma RF_inflate_x2274 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2274)%Z)) : word) = Some 113518083. Proof. vm_refl. Qed.
Lemma RE_inflate_x2274 : is_ecall 113518083 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2274 : decode_any 113518083 = Some (Load SZ4 true 12 8 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2278 *)
Lemma RF_inflate_x2278 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2278)%Z)) : word) = Some 492691. Proof. vm_refl. Qed.
Lemma RE_inflate_x2278 : is_ecall 492691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2278 : decode_any 492691 = Some (OpImm ALU_ADD 9 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x227c *)
Lemma RF_inflate_x227c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x227c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x227c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x227c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2280 *)
Lemma RF_inflate_x2280 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2280)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x2280 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2280 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2284 *)
Lemma RF_inflate_x2284 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2284)%Z)) : word) = Some 394339. Proof. vm_refl. Qed.
Lemma RE_inflate_x2284 : is_ecall 394339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2284 : decode_any 394339 = Some (Branch BC_EQ 12 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2288 *)
Lemma RF_inflate_x2288 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2288)%Z)) : word) = Some 4003450991. Proof. vm_refl. Qed.
Lemma RE_inflate_x2288 : is_ecall 4003450991 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2288 : decode_any 4003450991 = Some (Jal 0 2088680, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x228c *)
Lemma RF_inflate_x228c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x228c)%Z)) : word) = Some 4285564435. Proof. vm_refl. Qed.
Lemma RE_inflate_x228c : is_ecall 4285564435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x228c : decode_any 4285564435 = Some (OpImm ALU_ADD 12 1 4087, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2290 *)
Lemma RF_inflate_x2290 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2290)%Z)) : word) = Some 12854307. Proof. vm_refl. Qed.
Lemma RE_inflate_x2290 : is_ecall 12854307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2290 : decode_any 12854307 = Some (Store SZ4 8 12 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2294 *)
Lemma RF_inflate_x2294 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2294)%Z)) : word) = Some 492691. Proof. vm_refl. Qed.
Lemma RE_inflate_x2294 : is_ecall 492691 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2294 : decode_any 492691 = Some (OpImm ALU_ADD 9 15 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2298 *)
Lemma RF_inflate_x2298 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2298)%Z)) : word) = Some 3986673775. Proof. vm_refl. Qed.
Lemma RE_inflate_x2298 : is_ecall 3986673775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2298 : decode_any 3986673775 = Some (Jal 0 2088664, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x229c *)
Lemma RF_inflate_x229c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x229c)%Z)) : word) = Some 4290807187. Proof. vm_refl. Qed.
Lemma RE_inflate_x229c : is_ecall 4290807187 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x229c : decode_any 4290807187 = Some (OpImm ALU_ADD 11 1 4092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22a0 *)
Lemma RF_inflate_x22a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22a0)%Z)) : word) = Some 11805731. Proof. vm_refl. Qed.
Lemma RE_inflate_x22a0 : is_ecall 11805731 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22a0 : decode_any 11805731 = Some (Store SZ4 8 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22a4 *)
Lemma RF_inflate_x22a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22a4)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x22a4 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22a4 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22a8 *)
Lemma RF_inflate_x22a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22a8)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x22a8 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22a8 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22ac *)
Lemma RF_inflate_x22ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22ac)%Z)) : word) = Some 3461341295. Proof. vm_refl. Qed.
Lemma RE_inflate_x22ac : is_ecall 3461341295 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22ac : decode_any 3461341295 = Some (Jal 0 2090212, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22b0 *)
Lemma RF_inflate_x22b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22b0)%Z)) : word) = Some 4293920659. Proof. vm_refl. Qed.
Lemma RE_inflate_x22b0 : is_ecall 4293920659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22b0 : decode_any 4293920659 = Some (OpImm ALU_ADD 15 0 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22b4 *)
Lemma RF_inflate_x22b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22b4)%Z)) : word) = Some 4276127763. Proof. vm_refl. Qed.
Lemma RE_inflate_x22b4 : is_ecall 4276127763 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22b4 : decode_any 4276127763 = Some (OpImm ALU_ADD 16 1 4078, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22b8 *)
Lemma RF_inflate_x22b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22b8)%Z)) : word) = Some 17048611. Proof. vm_refl. Qed.
Lemma RE_inflate_x22b8 : is_ecall 17048611 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22b8 : decode_any 17048611 = Some (Store SZ4 8 16 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22bc *)
Lemma RF_inflate_x22bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22bc)%Z)) : word) = Some 58800131. Proof. vm_refl. Qed.
Lemma RE_inflate_x22bc : is_ecall 58800131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22bc : decode_any 58800131 = Some (Load SZ8 true 16 2 56, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22c0 *)
Lemma RF_inflate_x22c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22c0)%Z)) : word) = Some 16261667. Proof. vm_refl. Qed.
Lemma RE_inflate_x22c0 : is_ecall 16261667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22c0 : decode_any 16261667 = Some (Store SZ4 16 15 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22c4 *)
Lemma RF_inflate_x22c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22c4)%Z)) : word) = Some 3101679727. Proof. vm_refl. Qed.
Lemma RE_inflate_x22c4 : is_ecall 3101679727 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22c4 : decode_any 3101679727 = Some (Jal 0 2091916, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22c8 *)
Lemma RF_inflate_x22c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22c8)%Z)) : word) = Some 4294887319. Proof. vm_refl. Qed.
Lemma RE_inflate_x22c8 : is_ecall 4294887319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22c8 : decode_any 4294887319 = Some (Auipc 15 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22cc *)
Lemma RF_inflate_x22cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22cc)%Z)) : word) = Some 989300627. Proof. vm_refl. Qed.
Lemma RE_inflate_x22cc : is_ecall 989300627 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22cc : decode_any 989300627 = Some (OpImm ALU_ADD 15 15 943, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22d0 *)
Lemma RF_inflate_x22d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22d0)%Z)) : word) = Some 3080708207. Proof. vm_refl. Qed.
Lemma RE_inflate_x22d0 : is_ecall 3080708207 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22d0 : decode_any 3080708207 = Some (Jal 0 2091896, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22d4 *)
Lemma RF_inflate_x22d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22d4)%Z)) : word) = Some 16577811. Proof. vm_refl. Qed.
Lemma RE_inflate_x22d4 : is_ecall 16577811 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22d4 : decode_any 16577811 = Some (OpImm ALU_AND 10 25 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22d8 *)
Lemma RF_inflate_x22d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22d8)%Z)) : word) = Some 8390035. Proof. vm_refl. Qed.
Lemma RE_inflate_x22d8 : is_ecall 8390035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22d8 : decode_any 8390035 = Some (OpImm ALU_ADD 11 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22dc *)
Lemma RF_inflate_x22dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22dc)%Z)) : word) = Some 78977123. Proof. vm_refl. Qed.
Lemma RE_inflate_x22dc : is_ecall 78977123 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22dc : decode_any 78977123 = Some (Branch BC_NE 10 11 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22e0 *)
Lemma RF_inflate_x22e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22e0)%Z)) : word) = Some 5035283. Proof. vm_refl. Qed.
Lemma RE_inflate_x22e0 : is_ecall 5035283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22e0 : decode_any 5035283 = Some (ShiftImm ALU_SRL 10 25 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22e4 *)
Lemma RF_inflate_x22e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22e4)%Z)) : word) = Some 16086419. Proof. vm_refl. Qed.
Lemma RE_inflate_x22e4 : is_ecall 16086419 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22e4 : decode_any 16086419 = Some (OpImm ALU_AND 11 10 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22e8 *)
Lemma RF_inflate_x22e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22e8)%Z)) : word) = Some 7341715. Proof. vm_refl. Qed.
Lemma RE_inflate_x22e8 : is_ecall 7341715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22e8 : decode_any 7341715 = Some (OpImm ALU_ADD 13 0 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22ec *)
Lemma RF_inflate_x22ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22ec)%Z)) : word) = Some 11987555. Proof. vm_refl. Qed.
Lemma RE_inflate_x22ec : is_ecall 11987555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22ec : decode_any 11987555 = Some (Branch BC_LTU 13 11 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22f0 *)
Lemma RF_inflate_x22f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22f0)%Z)) : word) = Some 71575299. Proof. vm_refl. Qed.
Lemma RE_inflate_x22f0 : is_ecall 71575299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22f0 : decode_any 71575299 = Some (Load SZ4 true 14 8 68, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22f4 *)
Lemma RF_inflate_x22f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22f4)%Z)) : word) = Some 8750739. Proof. vm_refl. Qed.
Lemma RE_inflate_x22f4 : is_ecall 8750739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22f4 : decode_any 8750739 = Some (OpImm ALU_ADD 13 11 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22f8 *)
Lemma RF_inflate_x22f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22f8)%Z)) : word) = Some 101123171. Proof. vm_refl. Qed.
Lemma RE_inflate_x22f8 : is_ecall 101123171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22f8 : decode_any 101123171 = Some (Branch BC_EQ 14 0 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x22fc *)
Lemma RF_inflate_x22fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x22fc)%Z)) : word) = Some 114782819. Proof. vm_refl. Qed.
Lemma RE_inflate_x22fc : is_ecall 114782819 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x22fc : decode_any 114782819 = Some (Branch BC_GEU 14 13 100, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2300 *)
Lemma RF_inflate_x2300 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2300)%Z)) : word) = Some 4291168667. Proof. vm_refl. Qed.
Lemma RE_inflate_x2300 : is_ecall 4291168667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2300 : decode_any 4291168667 = Some (OpImm32 19 12 4092, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2304 *)
Lemma RF_inflate_x2304 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2304)%Z)) : word) = Some 4294886807. Proof. vm_refl. Qed.
Lemma RE_inflate_x2304 : is_ecall 4294886807 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2304 : decode_any 4294886807 = Some (Auipc 11 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2308 *)
Lemma RF_inflate_x2308 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2308)%Z)) : word) = Some 671450515. Proof. vm_refl. Qed.
Lemma RE_inflate_x2308 : is_ecall 671450515 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2308 : decode_any 671450515 = Some (OpImm ALU_ADD 11 11 640, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x230c *)
Lemma RF_inflate_x230c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x230c)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x230c : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x230c : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2310 *)
Lemma RF_inflate_x2310 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2310)%Z)) : word) = Some 45692963. Proof. vm_refl. Qed.
Lemma RE_inflate_x2310 : is_ecall 45692963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2310 : decode_any 45692963 = Some (Store SZ8 18 11 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2314 *)
Lemma RF_inflate_x2314 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2314)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x2314 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2314 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2318 *)
Lemma RF_inflate_x2318 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2318)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x2318 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2318 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x231c *)
Lemma RF_inflate_x231c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x231c)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x231c : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x231c : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2320 *)
Lemma RF_inflate_x2320 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2320)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_x2320 : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2320 : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2324 *)
Lemma RF_inflate_x2324 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2324)%Z)) : word) = Some 330899. Proof. vm_refl. Qed.
Lemma RE_inflate_x2324 : is_ecall 330899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2324 : decode_any 330899 = Some (OpImm ALU_ADD 25 10 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2328 *)
Lemma RF_inflate_x2328 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2328)%Z)) : word) = Some 3772768367. Proof. vm_refl. Qed.
Lemma RE_inflate_x2328 : is_ecall 3772768367 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2328 : decode_any 3772768367 = Some (Jal 0 2092556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x232c *)
Lemma RF_inflate_x232c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x232c)%Z)) : word) = Some 4294886679. Proof. vm_refl. Qed.
Lemma RE_inflate_x232c : is_ecall 4294886679 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x232c : decode_any 4294886679 = Some (Auipc 10 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2330 *)
Lemma RF_inflate_x2330 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2330)%Z)) : word) = Some 1299514643. Proof. vm_refl. Qed.
Lemma RE_inflate_x2330 : is_ecall 1299514643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2330 : decode_any 1299514643 = Some (OpImm ALU_ADD 10 10 1239, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2334 *)
Lemma RF_inflate_x2334 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2334)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x2334 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2334 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2338 *)
Lemma RF_inflate_x2338 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2338)%Z)) : word) = Some 44644387. Proof. vm_refl. Qed.
Lemma RE_inflate_x2338 : is_ecall 44644387 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2338 : decode_any 44644387 = Some (Store SZ8 18 10 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x233c *)
Lemma RF_inflate_x233c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x233c)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x233c : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x233c : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2340 *)
Lemma RF_inflate_x2340 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2340)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x2340 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2340 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2344 *)
Lemma RF_inflate_x2344 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2344)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x2344 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2344 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2348 *)
Lemma RF_inflate_x2348 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2348)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_x2348 : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2348 : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x234c *)
Lemma RF_inflate_x234c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x234c)%Z)) : word) = Some 395667. Proof. vm_refl. Qed.
Lemma RE_inflate_x234c : is_ecall 395667 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x234c : decode_any 395667 = Some (OpImm ALU_ADD 19 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2350 *)
Lemma RF_inflate_x2350 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2350)%Z)) : word) = Some 3730825327. Proof. vm_refl. Qed.
Lemma RE_inflate_x2350 : is_ecall 3730825327 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2350 : decode_any 3730825327 = Some (Jal 0 2092516, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2354 *)
Lemma RF_inflate_x2354 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2354)%Z)) : word) = Some 4294886807. Proof. vm_refl. Qed.
Lemma RE_inflate_x2354 : is_ecall 4294886807 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2354 : decode_any 4294886807 = Some (Auipc 11 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2358 *)
Lemma RF_inflate_x2358 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2358)%Z)) : word) = Some 2796914067. Proof. vm_refl. Qed.
Lemma RE_inflate_x2358 : is_ecall 2796914067 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2358 : decode_any 2796914067 = Some (OpImm ALU_ADD 11 11 2667, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x235c *)
Lemma RF_inflate_x235c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x235c)%Z)) : word) = Some 130023535. Proof. vm_refl. Qed.
Lemma RE_inflate_x235c : is_ecall 130023535 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x235c : decode_any 130023535 = Some (Jal 0 124, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2360 *)
Lemma RF_inflate_x2360 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2360)%Z)) : word) = Some 463971. Proof. vm_refl. Qed.
Lemma RE_inflate_x2360 : is_ecall 463971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2360 : decode_any 463971 = Some (Branch BC_NE 14 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2364 *)
Lemma RF_inflate_x2364 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2364)%Z)) : word) = Some 81011235. Proof. vm_refl. Qed.
Lemma RE_inflate_x2364 : is_ecall 81011235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2364 : decode_any 81011235 = Some (Store SZ4 8 13 68, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2368 *)
Lemma RF_inflate_x2368 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2368)%Z)) : word) = Some 268436755. Proof. vm_refl. Qed.
Lemma RE_inflate_x2368 : is_ecall 268436755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2368 : decode_any 268436755 = Some (OpImm ALU_ADD 10 0 256, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x236c *)
Lemma RF_inflate_x236c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x236c)%Z)) : word) = Some 11867451. Proof. vm_refl. Qed.
Lemma RE_inflate_x236c : is_ecall 11867451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x236c : decode_any 11867451 = Some (Op32 ALU_SLL 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2370 *)
Lemma RF_inflate_x2370 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2370)%Z)) : word) = Some 273955. Proof. vm_refl. Qed.
Lemma RE_inflate_x2370 : is_ecall 273955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2370 : decode_any 273955 = Some (Store SZ4 8 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2374 *)
Lemma RF_inflate_x2374 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2374)%Z)) : word) = Some 44310563. Proof. vm_refl. Qed.
Lemma RE_inflate_x2374 : is_ecall 44310563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2374 : decode_any 44310563 = Some (Store SZ4 8 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2378 *)
Lemma RF_inflate_x2378 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2378)%Z)) : word) = Some 1299. Proof. vm_refl. Qed.
Lemma RE_inflate_x2378 : is_ecall 1299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2378 : decode_any 1299 = Some (OpImm ALU_ADD 10 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x237c *)
Lemma RF_inflate_x237c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x237c)%Z)) : word) = Some 1427. Proof. vm_refl. Qed.
Lemma RE_inflate_x237c : is_ecall 1427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x237c : decode_any 1427 = Some (OpImm ALU_ADD 11 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2380 *)
Lemma RF_inflate_x2380 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2380)%Z)) : word) = Some 1555. Proof. vm_refl. Qed.
Lemma RE_inflate_x2380 : is_ecall 1555 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2380 : decode_any 1555 = Some (OpImm ALU_ADD 12 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2384 *)
Lemma RF_inflate_x2384 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2384)%Z)) : word) = Some 2676977903. Proof. vm_refl. Qed.
Lemma RE_inflate_x2384 : is_ecall 2676977903 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2384 : decode_any 2676977903 = Some (Jal 1 2060792, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2388 *)
Lemma RF_inflate_x2388 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2388)%Z)) : word) = Some 44315683. Proof. vm_refl. Qed.
Lemma RE_inflate_x2388 : is_ecall 44315683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2388 : decode_any 44315683 = Some (Store SZ8 8 10 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x238c *)
Lemma RF_inflate_x238c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x238c)%Z)) : word) = Some 111751203. Proof. vm_refl. Qed.
Lemma RE_inflate_x238c : is_ecall 111751203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x238c : decode_any 111751203 = Some (Store SZ8 18 10 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2390 *)
Lemma RF_inflate_x2390 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2390)%Z)) : word) = Some 53255315. Proof. vm_refl. Qed.
Lemma RE_inflate_x2390 : is_ecall 53255315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2390 : decode_any 53255315 = Some (ShiftImm ALU_SLL 25 25 50, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2394 *)
Lemma RF_inflate_x2394 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2394)%Z)) : word) = Some 17719. Proof. vm_refl. Qed.
Lemma RE_inflate_x2394 : is_ecall 17719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2394 : decode_any 17719 = Some (Lui 10 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2398 *)
Lemma RF_inflate_x2398 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2398)%Z)) : word) = Some 841315. Proof. vm_refl. Qed.
Lemma RE_inflate_x2398 : is_ecall 841315 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2398 : decode_any 841315 = Some (Branch BC_GE 25 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x239c *)
Lemma RF_inflate_x239c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x239c)%Z)) : word) = Some 4090823955. Proof. vm_refl. Qed.
Lemma RE_inflate_x239c : is_ecall 4090823955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x239c : decode_any 4090823955 = Some (OpImm ALU_ADD 10 10 3901, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23a0 *)
Lemma RF_inflate_x23a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23a0)%Z)) : word) = Some 8388719. Proof. vm_refl. Qed.
Lemma RE_inflate_x23a0 : is_ecall 8388719 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23a0 : decode_any 8388719 = Some (Jal 0 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23a4 *)
Lemma RF_inflate_x23a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23a4)%Z)) : word) = Some 4092921107. Proof. vm_refl. Qed.
Lemma RE_inflate_x23a4 : is_ecall 4092921107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23a4 : decode_any 4092921107 = Some (OpImm ALU_ADD 10 10 3903, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23a8 *)
Lemma RF_inflate_x23a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23a8)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x23a8 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23a8 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23ac *)
Lemma RF_inflate_x23ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23ac)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x23ac : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23ac : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23b0 *)
Lemma RF_inflate_x23b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23b0)%Z)) : word) = Some 10757155. Proof. vm_refl. Qed.
Lemma RE_inflate_x23b0 : is_ecall 10757155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23b0 : decode_any 10757155 = Some (Store SZ4 8 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23b4 *)
Lemma RF_inflate_x23b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23b4)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x23b4 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23b4 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23b8 *)
Lemma RF_inflate_x23b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23b8)%Z)) : word) = Some 887699. Proof. vm_refl. Qed.
Lemma RE_inflate_x23b8 : is_ecall 887699 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23b8 : decode_any 887699 = Some (OpImm ALU_ADD 23 27 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23bc *)
Lemma RF_inflate_x23bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23bc)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x23bc : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23bc : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23c0 *)
Lemma RF_inflate_x23c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23c0)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x23c0 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23c0 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23c4 *)
Lemma RF_inflate_x23c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23c4)%Z)) : word) = Some 4292871443. Proof. vm_refl. Qed.
Lemma RE_inflate_x23c4 : is_ecall 4292871443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23c4 : decode_any 4292871443 = Some (OpImm ALU_ADD 10 0 4094, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23c8 *)
Lemma RF_inflate_x23c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23c8)%Z)) : word) = Some 83964035. Proof. vm_refl. Qed.
Lemma RE_inflate_x23c8 : is_ecall 83964035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23c8 : decode_any 83964035 = Some (Load SZ8 true 1 2 80, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23cc *)
Lemma RF_inflate_x23cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23cc)%Z)) : word) = Some 3663712367. Proof. vm_refl. Qed.
Lemma RE_inflate_x23cc : is_ecall 3663712367 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23cc : decode_any 3663712367 = Some (Jal 0 2088356, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23d0 *)
Lemma RF_inflate_x23d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23d0)%Z)) : word) = Some 4294886807. Proof. vm_refl. Qed.
Lemma RE_inflate_x23d0 : is_ecall 4294886807 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23d0 : decode_any 4294886807 = Some (Auipc 11 1048556, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23d4 *)
Lemma RF_inflate_x23d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23d4)%Z)) : word) = Some 2666890643. Proof. vm_refl. Qed.
Lemma RE_inflate_x23d4 : is_ecall 2666890643 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23d4 : decode_any 2666890643 = Some (OpImm ALU_ADD 11 11 2543, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23d8 *)
Lemma RF_inflate_x23d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23d8)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x23d8 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23d8 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23dc *)
Lemma RF_inflate_x23dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23dc)%Z)) : word) = Some 45692963. Proof. vm_refl. Qed.
Lemma RE_inflate_x23dc : is_ecall 45692963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23dc : decode_any 45692963 = Some (Store SZ8 18 11 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23e0 *)
Lemma RF_inflate_x23e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23e0)%Z)) : word) = Some 1319971. Proof. vm_refl. Qed.
Lemma RE_inflate_x23e0 : is_ecall 1319971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23e0 : decode_any 1319971 = Some (Store SZ4 8 1 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23e4 *)
Lemma RF_inflate_x23e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23e4)%Z)) : word) = Some 560403. Proof. vm_refl. Qed.
Lemma RE_inflate_x23e4 : is_ecall 560403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23e4 : decode_any 560403 = Some (OpImm ALU_ADD 26 17 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23e8 *)
Lemma RF_inflate_x23e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23e8)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x23e8 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23e8 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23ec *)
Lemma RF_inflate_x23ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23ec)%Z)) : word) = Some 3630157935. Proof. vm_refl. Qed.
Lemma RE_inflate_x23ec : is_ecall 3630157935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23ec : decode_any 3630157935 = Some (Jal 0 2088324, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23f0 *)
Lemma RF_inflate_x23f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23f0)%Z)) : word) = Some 8824579. Proof. vm_refl. Qed.
Lemma RE_inflate_x23f0 : is_ecall 8824579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23f0 : decode_any 8824579 = Some (Load SZ4 true 14 13 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23f4 *)
Lemma RF_inflate_x23f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23f4)%Z)) : word) = Some 1040651363. Proof. vm_refl. Qed.
Lemma RE_inflate_x23f4 : is_ecall 1040651363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23f4 : decode_any 1040651363 = Some (Branch BC_NE 14 0 1000, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23f8 *)
Lemma RF_inflate_x23f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23f8)%Z)) : word) = Some 3437219951. Proof. vm_refl. Qed.
Lemma RE_inflate_x23f8 : is_ecall 3437219951 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23f8 : decode_any 3437219951 = Some (Jal 0 2088140, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x23fc *)
Lemma RF_inflate_x23fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x23fc)%Z)) : word) = Some 34313491. Proof. vm_refl. Qed.
Lemma RE_inflate_x23fc : is_ecall 34313491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x23fc : decode_any 34313491 = Some (ShiftImm ALU_SLL 10 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2400 *)
Lemma RF_inflate_x2400 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2400)%Z)) : word) = Some 3906451. Proof. vm_refl. Qed.
Lemma RE_inflate_x2400 : is_ecall 3906451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2400 : decode_any 3906451 = Some (ShiftImm ALU_SLL 23 23 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2404 *)
Lemma RF_inflate_x2404 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2404)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x2404 : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2404 : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2408 *)
Lemma RF_inflate_x2408 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2408)%Z)) : word) = Some 20679091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2408 : is_ecall 20679091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2408 : decode_any 20679091 = Some (Op ALU_ADD 19 23 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x240c *)
Lemma RF_inflate_x240c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x240c)%Z)) : word) = Some 11341107. Proof. vm_refl. Qed.
Lemma RE_inflate_x240c : is_ecall 11341107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x240c : decode_any 11341107 = Some (Op ALU_ADD 26 26 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2410 *)
Lemma RF_inflate_x2410 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2410)%Z)) : word) = Some 113246319. Proof. vm_refl. Qed.
Lemma RE_inflate_x2410 : is_ecall 113246319 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2410 : decode_any 113246319 = Some (Jal 0 108, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2414 *)
Lemma RF_inflate_x2414 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2414)%Z)) : word) = Some 34592019. Proof. vm_refl. Qed.
Lemma RE_inflate_x2414 : is_ecall 34592019 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2414 : decode_any 34592019 = Some (ShiftImm ALU_SRL 10 31 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2418 *)
Lemma RF_inflate_x2418 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2418)%Z)) : word) = Some 92274799. Proof. vm_refl. Qed.
Lemma RE_inflate_x2418 : is_ecall 92274799 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2418 : decode_any 92274799 = Some (Jal 0 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x241c *)
Lemma RF_inflate_x241c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x241c)%Z)) : word) = Some 3609875. Proof. vm_refl. Qed.
Lemma RE_inflate_x241c : is_ecall 3609875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x241c : decode_any 3609875 = Some (ShiftImm ALU_SLL 10 14 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2420 *)
Lemma RF_inflate_x2420 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2420)%Z)) : word) = Some 20253107. Proof. vm_refl. Qed.
Lemma RE_inflate_x2420 : is_ecall 20253107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2420 : decode_any 20253107 = Some (Op ALU_ADD 19 10 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2424 *)
Lemma RF_inflate_x2424 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2424)%Z)) : word) = Some 34019091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2424 : is_ecall 34019091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2424 : decode_any 34019091 = Some (ShiftImm ALU_SLL 14 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2428 *)
Lemma RF_inflate_x2428 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2428)%Z)) : word) = Some 34035475. Proof. vm_refl. Qed.
Lemma RE_inflate_x2428 : is_ecall 34035475 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2428 : decode_any 34035475 = Some (ShiftImm ALU_SRL 14 14 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x242c *)
Lemma RF_inflate_x242c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x242c)%Z)) : word) = Some 15076659. Proof. vm_refl. Qed.
Lemma RE_inflate_x242c : is_ecall 15076659 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x242c : decode_any 15076659 = Some (Op ALU_ADD 26 12 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2430 *)
Lemma RF_inflate_x2430 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2430)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x2430 : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2430 : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2434 *)
Lemma RF_inflate_x2434 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2434)%Z)) : word) = Some 473956463. Proof. vm_refl. Qed.
Lemma RE_inflate_x2434 : is_ecall 473956463 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2434 : decode_any 473956463 = Some (Jal 0 452, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2438 *)
Lemma RF_inflate_x2438 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2438)%Z)) : word) = Some 34313491. Proof. vm_refl. Qed.
Lemma RE_inflate_x2438 : is_ecall 34313491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2438 : decode_any 34313491 = Some (ShiftImm ALU_SLL 10 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x243c *)
Lemma RF_inflate_x243c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x243c)%Z)) : word) = Some 3906451. Proof. vm_refl. Qed.
Lemma RE_inflate_x243c : is_ecall 3906451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x243c : decode_any 3906451 = Some (ShiftImm ALU_SLL 23 23 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2440 *)
Lemma RF_inflate_x2440 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2440)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x2440 : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2440 : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2444 *)
Lemma RF_inflate_x2444 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2444)%Z)) : word) = Some 20679091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2444 : is_ecall 20679091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2444 : decode_any 20679091 = Some (Op ALU_ADD 19 23 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2448 *)
Lemma RF_inflate_x2448 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2448)%Z)) : word) = Some 11341107. Proof. vm_refl. Qed.
Lemma RE_inflate_x2448 : is_ecall 11341107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2448 : decode_any 11341107 = Some (Op ALU_ADD 26 26 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x244c *)
Lemma RF_inflate_x244c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x244c)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x244c : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x244c : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2450 *)
Lemma RF_inflate_x2450 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2450)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_x2450 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2450 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2454 *)
Lemma RF_inflate_x2454 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2454)%Z)) : word) = Some 436207727. Proof. vm_refl. Qed.
Lemma RE_inflate_x2454 : is_ecall 436207727 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2454 : decode_any 436207727 = Some (Jal 0 416, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2458 *)
Lemma RF_inflate_x2458 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2458)%Z)) : word) = Some 34299155. Proof. vm_refl. Qed.
Lemma RE_inflate_x2458 : is_ecall 34299155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2458 : decode_any 34299155 = Some (ShiftImm ALU_SRL 26 22 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x245c *)
Lemma RF_inflate_x245c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x245c)%Z)) : word) = Some 27823411. Proof. vm_refl. Qed.
Lemma RE_inflate_x245c : is_ecall 27823411 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x245c : decode_any 27823411 = Some (Op ALU_ADD 26 17 26, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2460 *)
Lemma RF_inflate_x2460 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2460)%Z)) : word) = Some 4169619. Proof. vm_refl. Qed.
Lemma RE_inflate_x2460 : is_ecall 4169619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2460 : decode_any 4169619 = Some (ShiftImm ALU_SLL 31 31 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2464 *)
Lemma RF_inflate_x2464 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2464)%Z)) : word) = Some 20941235. Proof. vm_refl. Qed.
Lemma RE_inflate_x2464 : is_ecall 20941235 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2464 : decode_any 20941235 = Some (Op ALU_ADD 19 31 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2468 *)
Lemma RF_inflate_x2468 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2468)%Z)) : word) = Some 406847599. Proof. vm_refl. Qed.
Lemma RE_inflate_x2468 : is_ecall 406847599 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2468 : decode_any 406847599 = Some (Jal 0 388, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x246c *)
Lemma RF_inflate_x246c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x246c)%Z)) : word) = Some 34559251. Proof. vm_refl. Qed.
Lemma RE_inflate_x246c : is_ecall 34559251 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x246c : decode_any 34559251 = Some (ShiftImm ALU_SRL 10 30 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2470 *)
Lemma RF_inflate_x2470 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2470)%Z)) : word) = Some 3906451. Proof. vm_refl. Qed.
Lemma RE_inflate_x2470 : is_ecall 3906451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2470 : decode_any 3906451 = Some (ShiftImm ALU_SLL 23 23 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2474 *)
Lemma RF_inflate_x2474 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2474)%Z)) : word) = Some 11341107. Proof. vm_refl. Qed.
Lemma RE_inflate_x2474 : is_ecall 11341107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2474 : decode_any 11341107 = Some (Op ALU_ADD 26 26 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2478 *)
Lemma RF_inflate_x2478 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2478)%Z)) : word) = Some 20679091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2478 : is_ecall 20679091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2478 : decode_any 20679091 = Some (Op ALU_ADD 19 23 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x247c *)
Lemma RF_inflate_x247c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x247c)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x247c : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x247c : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2480 *)
Lemma RF_inflate_x2480 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2480)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_x2480 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2480 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2484 *)
Lemma RF_inflate_x2484 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2484)%Z)) : word) = Some 381681775. Proof. vm_refl. Qed.
Lemma RE_inflate_x2484 : is_ecall 381681775 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2484 : decode_any 381681775 = Some (Jal 0 364, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2488 *)
Lemma RF_inflate_x2488 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2488)%Z)) : word) = Some 3806483. Proof. vm_refl. Qed.
Lemma RE_inflate_x2488 : is_ecall 3806483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2488 : decode_any 3806483 = Some (ShiftImm ALU_SLL 10 20 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x248c *)
Lemma RF_inflate_x248c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x248c)%Z)) : word) = Some 20253107. Proof. vm_refl. Qed.
Lemma RE_inflate_x248c : is_ecall 20253107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x248c : decode_any 20253107 = Some (Op ALU_ADD 19 10 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2490 *)
Lemma RF_inflate_x2490 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2490)%Z)) : word) = Some 34216467. Proof. vm_refl. Qed.
Lemma RE_inflate_x2490 : is_ecall 34216467 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2490 : decode_any 34216467 = Some (ShiftImm ALU_SLL 20 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2494 *)
Lemma RF_inflate_x2494 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2494)%Z)) : word) = Some 34233619. Proof. vm_refl. Qed.
Lemma RE_inflate_x2494 : is_ecall 34233619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2494 : decode_any 34233619 = Some (ShiftImm ALU_SRL 26 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2498 *)
Lemma RF_inflate_x2498 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2498)%Z)) : word) = Some 28151091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2498 : is_ecall 28151091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2498 : decode_any 28151091 = Some (Op ALU_ADD 26 27 26, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x249c *)
Lemma RF_inflate_x249c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x249c)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x249c : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x249c : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24a0 *)
Lemma RF_inflate_x24a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24a0)%Z)) : word) = Some 360710255. Proof. vm_refl. Qed.
Lemma RE_inflate_x24a0 : is_ecall 360710255 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24a0 : decode_any 360710255 = Some (Jal 0 344, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24a4 *)
Lemma RF_inflate_x24a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24a4)%Z)) : word) = Some 34313491. Proof. vm_refl. Qed.
Lemma RE_inflate_x24a4 : is_ecall 34313491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24a4 : decode_any 34313491 = Some (ShiftImm ALU_SLL 10 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24a8 *)
Lemma RF_inflate_x24a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24a8)%Z)) : word) = Some 3906451. Proof. vm_refl. Qed.
Lemma RE_inflate_x24a8 : is_ecall 3906451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24a8 : decode_any 3906451 = Some (ShiftImm ALU_SLL 23 23 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24ac *)
Lemma RF_inflate_x24ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24ac)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x24ac : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24ac : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24b0 *)
Lemma RF_inflate_x24b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24b0)%Z)) : word) = Some 20679091. Proof. vm_refl. Qed.
Lemma RE_inflate_x24b0 : is_ecall 20679091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24b0 : decode_any 20679091 = Some (Op ALU_ADD 19 23 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24b4 *)
Lemma RF_inflate_x24b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24b4)%Z)) : word) = Some 20971631. Proof. vm_refl. Qed.
Lemma RE_inflate_x24b4 : is_ecall 20971631 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24b4 : decode_any 20971631 = Some (Jal 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24b8 *)
Lemma RF_inflate_x24b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24b8)%Z)) : word) = Some 34313491. Proof. vm_refl. Qed.
Lemma RE_inflate_x24b8 : is_ecall 34313491 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24b8 : decode_any 34313491 = Some (ShiftImm ALU_SLL 10 23 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24bc *)
Lemma RF_inflate_x24bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24bc)%Z)) : word) = Some 3905939. Proof. vm_refl. Qed.
Lemma RE_inflate_x24bc : is_ecall 3905939 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24bc : decode_any 3905939 = Some (ShiftImm ALU_SLL 19 23 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24c0 *)
Lemma RF_inflate_x24c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24c0)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x24c0 : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24c0 : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24c4 *)
Lemma RF_inflate_x24c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24c4)%Z)) : word) = Some 16353715. Proof. vm_refl. Qed.
Lemma RE_inflate_x24c4 : is_ecall 16353715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24c4 : decode_any 16353715 = Some (Op ALU_ADD 19 19 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24c8 *)
Lemma RF_inflate_x24c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24c8)%Z)) : word) = Some 11341107. Proof. vm_refl. Qed.
Lemma RE_inflate_x24c8 : is_ecall 11341107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24c8 : decode_any 11341107 = Some (Op ALU_ADD 26 26 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24cc *)
Lemma RF_inflate_x24cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24cc)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x24cc : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24cc : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24d0 *)
Lemma RF_inflate_x24d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24d0)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_x24d0 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24d0 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24d4 *)
Lemma RF_inflate_x24d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24d4)%Z)) : word) = Some 306184303. Proof. vm_refl. Qed.
Lemma RE_inflate_x24d4 : is_ecall 306184303 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24d4 : decode_any 306184303 = Some (Jal 0 292, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24d8 *)
Lemma RF_inflate_x24d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24d8)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_x24d8 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24d8 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24dc *)
Lemma RF_inflate_x24dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24dc)%Z)) : word) = Some 16944435. Proof. vm_refl. Qed.
Lemma RE_inflate_x24dc : is_ecall 16944435 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24dc : decode_any 16944435 = Some (Op ALU_ADD 26 5 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24e0 *)
Lemma RF_inflate_x24e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24e0)%Z)) : word) = Some 16288179. Proof. vm_refl. Qed.
Lemma RE_inflate_x24e0 : is_ecall 16288179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24e0 : decode_any 16288179 = Some (Op ALU_ADD 19 17 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24e4 *)
Lemma RF_inflate_x24e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24e4)%Z)) : word) = Some 276824175. Proof. vm_refl. Qed.
Lemma RE_inflate_x24e4 : is_ecall 276824175 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24e4 : decode_any 276824175 = Some (Jal 0 264, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24e8 *)
Lemma RF_inflate_x24e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24e8)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_x24e8 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24e8 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24ec *)
Lemma RF_inflate_x24ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24ec)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x24ec : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24ec : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24f0 *)
Lemma RF_inflate_x24f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24f0)%Z)) : word) = Some 264241263. Proof. vm_refl. Qed.
Lemma RE_inflate_x24f0 : is_ecall 264241263 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24f0 : decode_any 264241263 = Some (Jal 0 252, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24f4 *)
Lemma RF_inflate_x24f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24f4)%Z)) : word) = Some 3544339. Proof. vm_refl. Qed.
Lemma RE_inflate_x24f4 : is_ecall 3544339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24f4 : decode_any 3544339 = Some (ShiftImm ALU_SLL 10 12 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24f8 *)
Lemma RF_inflate_x24f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24f8)%Z)) : word) = Some 20253107. Proof. vm_refl. Qed.
Lemma RE_inflate_x24f8 : is_ecall 20253107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24f8 : decode_any 20253107 = Some (Op ALU_ADD 19 10 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x24fc *)
Lemma RF_inflate_x24fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x24fc)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflate_x24fc : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x24fc : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2500 *)
Lemma RF_inflate_x2500 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2500)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_x2500 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2500 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2504 *)
Lemma RF_inflate_x2504 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2504)%Z)) : word) = Some 13438259. Proof. vm_refl. Qed.
Lemma RE_inflate_x2504 : is_ecall 13438259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2504 : decode_any 13438259 = Some (Op ALU_ADD 26 26 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2508 *)
Lemma RF_inflate_x2508 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2508)%Z)) : word) = Some 239075439. Proof. vm_refl. Qed.
Lemma RE_inflate_x2508 : is_ecall 239075439 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2508 : decode_any 239075439 = Some (Jal 0 228, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x250c *)
Lemma RF_inflate_x250c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x250c)%Z)) : word) = Some 3544339. Proof. vm_refl. Qed.
Lemma RE_inflate_x250c : is_ecall 3544339 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x250c : decode_any 3544339 = Some (ShiftImm ALU_SLL 10 12 3, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2510 *)
Lemma RF_inflate_x2510 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2510)%Z)) : word) = Some 20253107. Proof. vm_refl. Qed.
Lemma RE_inflate_x2510 : is_ecall 20253107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2510 : decode_any 20253107 = Some (Op ALU_ADD 19 10 19, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2514 *)
Lemma RF_inflate_x2514 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2514)%Z)) : word) = Some 33953299. Proof. vm_refl. Qed.
Lemma RE_inflate_x2514 : is_ecall 33953299 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2514 : decode_any 33953299 = Some (ShiftImm ALU_SLL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2518 *)
Lemma RF_inflate_x2518 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2518)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_x2518 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2518 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x251c *)
Lemma RF_inflate_x251c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x251c)%Z)) : word) = Some 13045043. Proof. vm_refl. Qed.
Lemma RE_inflate_x251c : is_ecall 13045043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x251c : decode_any 13045043 = Some (Op ALU_ADD 26 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2520 *)
Lemma RF_inflate_x2520 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2520)%Z)) : word) = Some 213909615. Proof. vm_refl. Qed.
Lemma RE_inflate_x2520 : is_ecall 213909615 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2520 : decode_any 213909615 = Some (Jal 0 204, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2524 *)
Lemma RF_inflate_x2524 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2524)%Z)) : word) = Some 2963. Proof. vm_refl. Qed.
Lemma RE_inflate_x2524 : is_ecall 2963 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2524 : decode_any 2963 = Some (OpImm ALU_ADD 23 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2528 *)
Lemma RF_inflate_x2528 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2528)%Z)) : word) = Some 18287923. Proof. vm_refl. Qed.
Lemma RE_inflate_x2528 : is_ecall 18287923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2528 : decode_any 18287923 = Some (Op ALU_ADD 26 14 17, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x252c *)
Lemma RF_inflate_x252c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x252c)%Z)) : word) = Some 16943539. Proof. vm_refl. Qed.
Lemma RE_inflate_x252c : is_ecall 16943539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x252c : decode_any 16943539 = Some (Op ALU_ADD 19 5 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2530 *)
Lemma RF_inflate_x2530 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2530)%Z)) : word) = Some 197132399. Proof. vm_refl. Qed.
Lemma RE_inflate_x2530 : is_ecall 197132399 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2530 : decode_any 197132399 = Some (Jal 0 188, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2534 *)
Lemma RF_inflate_x2534 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2534)%Z)) : word) = Some 1102810043. Proof. vm_refl. Qed.
Lemma RE_inflate_x2534 : is_ecall 1102810043 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2534 : decode_any 1102810043 = Some (Op32 ALU_SUB 23 23 27, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2538 *)
Lemma RF_inflate_x2538 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2538)%Z)) : word) = Some 658707. Proof. vm_refl. Qed.
Lemma RE_inflate_x2538 : is_ecall 658707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2538 : decode_any 658707 = Some (OpImm ALU_ADD 26 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x253c *)
Lemma RF_inflate_x253c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x253c)%Z)) : word) = Some 184549487. Proof. vm_refl. Qed.
Lemma RE_inflate_x253c : is_ecall 184549487 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x253c : decode_any 184549487 = Some (Jal 0 176, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2540 *)
Lemma RF_inflate_x2540 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2540)%Z)) : word) = Some 853779. Proof. vm_refl. Qed.
Lemma RE_inflate_x2540 : is_ecall 853779 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2540 : decode_any 853779 = Some (OpImm ALU_ADD 14 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2544 *)
Lemma RF_inflate_x2544 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2544)%Z)) : word) = Some 755219. Proof. vm_refl. Qed.
Lemma RE_inflate_x2544 : is_ecall 755219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2544 : decode_any 755219 = Some (OpImm ALU_ADD 12 23 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2548 *)
Lemma RF_inflate_x2548 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2548)%Z)) : word) = Some 134217839. Proof. vm_refl. Qed.
Lemma RE_inflate_x2548 : is_ecall 134217839 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2548 : decode_any 134217839 = Some (Jal 0 128, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x254c *)
Lemma RF_inflate_x254c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x254c)%Z)) : word) = Some 7146803. Proof. vm_refl. Qed.
Lemma RE_inflate_x254c : is_ecall 7146803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x254c : decode_any 7146803 = Some (Op ALU_ADD 26 26 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2550 *)
Lemma RF_inflate_x2550 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2550)%Z)) : word) = Some 166291. Proof. vm_refl. Qed.
Lemma RE_inflate_x2550 : is_ecall 166291 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2550 : decode_any 166291 = Some (OpImm ALU_ADD 19 5 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2554 *)
Lemma RF_inflate_x2554 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2554)%Z)) : word) = Some 159383663. Proof. vm_refl. Qed.
Lemma RE_inflate_x2554 : is_ecall 159383663 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2554 : decode_any 159383663 = Some (Jal 0 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2558 *)
Lemma RF_inflate_x2558 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2558)%Z)) : word) = Some 100743203. Proof. vm_refl. Qed.
Lemma RE_inflate_x2558 : is_ecall 100743203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2558 : decode_any 100743203 = Some (Store SZ8 2 0 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x255c *)
Lemma RF_inflate_x255c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x255c)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x255c : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x255c : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2560 *)
Lemma RF_inflate_x2560 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2560)%Z)) : word) = Some 159383663. Proof. vm_refl. Qed.
Lemma RE_inflate_x2560 : is_ecall 159383663 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2560 : decode_any 159383663 = Some (Jal 0 152, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2564 *)
Lemma RF_inflate_x2564 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2564)%Z)) : word) = Some 117519619. Proof. vm_refl. Qed.
Lemma RE_inflate_x2564 : is_ecall 117519619 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2564 : decode_any 117519619 = Some (Load SZ8 true 10 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2568 *)
Lemma RF_inflate_x2568 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2568)%Z)) : word) = Some 44474403. Proof. vm_refl. Qed.
Lemma RE_inflate_x2568 : is_ecall 44474403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2568 : decode_any 44474403 = Some (Store SZ4 13 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x256c *)
Lemma RF_inflate_x256c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x256c)%Z)) : word) = Some 127152163. Proof. vm_refl. Qed.
Lemma RE_inflate_x256c : is_ecall 127152163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x256c : decode_any 127152163 = Some (Store SZ8 8 25 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2570 *)
Lemma RF_inflate_x2570 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2570)%Z)) : word) = Some 120857635. Proof. vm_refl. Qed.
Lemma RE_inflate_x2570 : is_ecall 120857635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2570 : decode_any 120857635 = Some (Store SZ4 8 19 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2574 *)
Lemma RF_inflate_x2574 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2574)%Z)) : word) = Some 17216771. Proof. vm_refl. Qed.
Lemma RE_inflate_x2574 : is_ecall 17216771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2574 : decode_any 17216771 = Some (Load SZ8 true 10 13 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2578 *)
Lemma RF_inflate_x2578 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2578)%Z)) : word) = Some 75576707. Proof. vm_refl. Qed.
Lemma RE_inflate_x2578 : is_ecall 75576707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2578 : decode_any 75576707 = Some (Load SZ8 true 11 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x257c *)
Lemma RF_inflate_x257c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x257c)%Z)) : word) = Some 1098220987. Proof. vm_refl. Qed.
Lemma RE_inflate_x257c : is_ecall 1098220987 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x257c : decode_any 1098220987 = Some (Op32 ALU_SUB 11 11 23, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2580 *)
Lemma RF_inflate_x2580 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2580)%Z)) : word) = Some 33920403. Proof. vm_refl. Qed.
Lemma RE_inflate_x2580 : is_ecall 33920403 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2580 : decode_any 33920403 = Some (ShiftImm ALU_SLL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2584 *)
Lemma RF_inflate_x2584 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2584)%Z)) : word) = Some 33936787. Proof. vm_refl. Qed.
Lemma RE_inflate_x2584 : is_ecall 33936787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2584 : decode_any 33936787 = Some (ShiftImm ALU_SRL 11 11 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2588 *)
Lemma RF_inflate_x2588 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2588)%Z)) : word) = Some 11863347. Proof. vm_refl. Qed.
Lemma RE_inflate_x2588 : is_ecall 11863347 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2588 : decode_any 11863347 = Some (Op ALU_ADD 10 10 11, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x258c *)
Lemma RF_inflate_x258c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x258c)%Z)) : word) = Some 27701283. Proof. vm_refl. Qed.
Lemma RE_inflate_x258c : is_ecall 27701283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x258c : decode_any 27701283 = Some (Store SZ8 13 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2590 *)
Lemma RF_inflate_x2590 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2590)%Z)) : word) = Some 24552483. Proof. vm_refl. Qed.
Lemma RE_inflate_x2590 : is_ecall 24552483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2590 : decode_any 24552483 = Some (Store SZ4 13 23 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2594 *)
Lemma RF_inflate_x2594 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2594)%Z)) : word) = Some 10926115. Proof. vm_refl. Qed.
Lemma RE_inflate_x2594 : is_ecall 10926115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2594 : decode_any 10926115 = Some (Store SZ8 13 10 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2598 *)
Lemma RF_inflate_x2598 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2598)%Z)) : word) = Some 9878563. Proof. vm_refl. Qed.
Lemma RE_inflate_x2598 : is_ecall 9878563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2598 : decode_any 9878563 = Some (Store SZ8 13 9 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x259c *)
Lemma RF_inflate_x259c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x259c)%Z)) : word) = Some 2098451. Proof. vm_refl. Qed.
Lemma RE_inflate_x259c : is_ecall 2098451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x259c : decode_any 2098451 = Some (OpImm ALU_ADD 10 0 2, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25a0 *)
Lemma RF_inflate_x25a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25a0)%Z)) : word) = Some 599785583. Proof. vm_refl. Qed.
Lemma RE_inflate_x25a0 : is_ecall 599785583 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25a0 : decode_any 599785583 = Some (Jal 0 572, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25a4 *)
Lemma RF_inflate_x25a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25a4)%Z)) : word) = Some 396563. Proof. vm_refl. Qed.
Lemma RE_inflate_x25a4 : is_ecall 396563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25a4 : decode_any 396563 = Some (OpImm ALU_ADD 26 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25a8 *)
Lemma RF_inflate_x25a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25a8)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x25a8 : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25a8 : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25ac *)
Lemma RF_inflate_x25ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25ac)%Z)) : word) = Some 79691887. Proof. vm_refl. Qed.
Lemma RE_inflate_x25ac : is_ecall 79691887 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25ac : decode_any 79691887 = Some (Jal 0 76, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25b0 *)
Lemma RF_inflate_x25b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25b0)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x25b0 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25b0 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25b4 *)
Lemma RF_inflate_x25b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25b4)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x25b4 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25b4 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25b8 *)
Lemma RF_inflate_x25b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25b8)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x25b8 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25b8 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25bc *)
Lemma RF_inflate_x25bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25bc)%Z)) : word) = Some 12583023. Proof. vm_refl. Qed.
Lemma RE_inflate_x25bc : is_ecall 12583023 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25bc : decode_any 12583023 = Some (Jal 0 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25c0 *)
Lemma RF_inflate_x25c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25c0)%Z)) : word) = Some 3219. Proof. vm_refl. Qed.
Lemma RE_inflate_x25c0 : is_ecall 3219 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25c0 : decode_any 3219 = Some (OpImm ALU_ADD 25 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25c4 *)
Lemma RF_inflate_x25c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25c4)%Z)) : word) = Some 2451. Proof. vm_refl. Qed.
Lemma RE_inflate_x25c4 : is_ecall 2451 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25c4 : decode_any 2451 = Some (OpImm ALU_ADD 19 0 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25c8 *)
Lemma RF_inflate_x25c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25c8)%Z)) : word) = Some 4293952787. Proof. vm_refl. Qed.
Lemma RE_inflate_x25c8 : is_ecall 4293952787 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25c8 : decode_any 4293952787 = Some (OpImm ALU_ADD 10 1 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25cc *)
Lemma RF_inflate_x25cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25cc)%Z)) : word) = Some 10757155. Proof. vm_refl. Qed.
Lemma RE_inflate_x25cc : is_ecall 10757155 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25cc : decode_any 10757155 = Some (Store SZ4 8 10 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25d0 *)
Lemma RF_inflate_x25d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25d0)%Z)) : word) = Some 1052051. Proof. vm_refl. Qed.
Lemma RE_inflate_x25d0 : is_ecall 1052051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25d0 : decode_any 1052051 = Some (OpImm ALU_ADD 27 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25d4 *)
Lemma RF_inflate_x25d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25d4)%Z)) : word) = Some 462099. Proof. vm_refl. Qed.
Lemma RE_inflate_x25d4 : is_ecall 462099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25d4 : decode_any 462099 = Some (OpImm ALU_ADD 26 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25d8 *)
Lemma RF_inflate_x25d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25d8)%Z)) : word) = Some 396179. Proof. vm_refl. Qed.
Lemma RE_inflate_x25d8 : is_ecall 396179 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25d8 : decode_any 396179 = Some (OpImm ALU_ADD 23 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25dc *)
Lemma RF_inflate_x25dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25dc)%Z)) : word) = Some 29360239. Proof. vm_refl. Qed.
Lemma RE_inflate_x25dc : is_ecall 29360239 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25dc : decode_any 29360239 = Some (Jal 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25e0 *)
Lemma RF_inflate_x25e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25e0)%Z)) : word) = Some 1052051. Proof. vm_refl. Qed.
Lemma RE_inflate_x25e0 : is_ecall 1052051 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25e0 : decode_any 1052051 = Some (OpImm ALU_ADD 27 0 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25e4 *)
Lemma RF_inflate_x25e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25e4)%Z)) : word) = Some 20971631. Proof. vm_refl. Qed.
Lemma RE_inflate_x25e4 : is_ecall 20971631 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25e4 : decode_any 20971631 = Some (Jal 0 20, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25e8 *)
Lemma RF_inflate_x25e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25e8)%Z)) : word) = Some 100743203. Proof. vm_refl. Qed.
Lemma RE_inflate_x25e8 : is_ecall 100743203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25e8 : decode_any 100743203 = Some (Store SZ8 2 0 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25ec *)
Lemma RF_inflate_x25ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25ec)%Z)) : word) = Some 67190147. Proof. vm_refl. Qed.
Lemma RE_inflate_x25ec : is_ecall 67190147 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25ec : decode_any 67190147 = Some (Load SZ8 true 27 2 64, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25f0 *)
Lemma RF_inflate_x25f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25f0)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x25f0 : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25f0 : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25f4 *)
Lemma RF_inflate_x25f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25f4)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x25f4 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25f4 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25f8 *)
Lemma RF_inflate_x25f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25f8)%Z)) : word) = Some 117520259. Proof. vm_refl. Qed.
Lemma RE_inflate_x25f8 : is_ecall 117520259 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25f8 : decode_any 117520259 = Some (Load SZ8 true 15 2 112, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x25fc *)
Lemma RF_inflate_x25fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x25fc)%Z)) : word) = Some 92354563. Proof. vm_refl. Qed.
Lemma RE_inflate_x25fc : is_ecall 92354563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x25fc : decode_any 92354563 = Some (Load SZ8 true 16 2 88, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2600 *)
Lemma RF_inflate_x2600 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2600)%Z)) : word) = Some 1089997371. Proof. vm_refl. Qed.
Lemma RE_inflate_x2600 : is_ecall 1089997371 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2600 : decode_any 1089997371 = Some (Op32 ALU_SUB 20 16 15, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2604 *)
Lemma RF_inflate_x2604 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2604)%Z)) : word) = Some 75576579. Proof. vm_refl. Qed.
Lemma RE_inflate_x2604 : is_ecall 75576579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2604 : decode_any 75576579 = Some (Load SZ8 true 10 2 72, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2608 *)
Lemma RF_inflate_x2608 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2608)%Z)) : word) = Some 1098188091. Proof. vm_refl. Qed.
Lemma RE_inflate_x2608 : is_ecall 1098188091 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2608 : decode_any 1098188091 = Some (Op32 ALU_SUB 10 10 23, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x260c *)
Lemma RF_inflate_x260c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x260c)%Z)) : word) = Some 17217027. Proof. vm_refl. Qed.
Lemma RE_inflate_x260c : is_ecall 17217027 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x260c : decode_any 17217027 = Some (Load SZ8 true 12 13 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2610 *)
Lemma RF_inflate_x2610 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2610)%Z)) : word) = Some 42383107. Proof. vm_refl. Qed.
Lemma RE_inflate_x2610 : is_ecall 42383107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2610 : decode_any 42383107 = Some (Load SZ8 true 14 13 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2614 *)
Lemma RF_inflate_x2614 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2614)%Z)) : word) = Some 33887507. Proof. vm_refl. Qed.
Lemma RE_inflate_x2614 : is_ecall 33887507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2614 : decode_any 33887507 = Some (ShiftImm ALU_SLL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2618 *)
Lemma RF_inflate_x2618 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2618)%Z)) : word) = Some 33903891. Proof. vm_refl. Qed.
Lemma RE_inflate_x2618 : is_ecall 33903891 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2618 : decode_any 33903891 = Some (ShiftImm ALU_SRL 10 10 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x261c *)
Lemma RF_inflate_x261c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x261c)%Z)) : word) = Some 10880307. Proof. vm_refl. Qed.
Lemma RE_inflate_x261c : is_ecall 10880307 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x261c : decode_any 10880307 = Some (Op ALU_ADD 10 12 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2620 *)
Lemma RF_inflate_x2620 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2620)%Z)) : word) = Some 34215443. Proof. vm_refl. Qed.
Lemma RE_inflate_x2620 : is_ecall 34215443 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2620 : decode_any 34215443 = Some (ShiftImm ALU_SLL 12 20 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2624 *)
Lemma RF_inflate_x2624 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2624)%Z)) : word) = Some 33969683. Proof. vm_refl. Qed.
Lemma RE_inflate_x2624 : is_ecall 33969683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2624 : decode_any 33969683 = Some (ShiftImm ALU_SRL 12 12 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2628 *)
Lemma RF_inflate_x2628 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2628)%Z)) : word) = Some 13043507. Proof. vm_refl. Qed.
Lemma RE_inflate_x2628 : is_ecall 13043507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2628 : decode_any 13043507 = Some (Op ALU_ADD 14 14 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x262c *)
Lemma RF_inflate_x262c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x262c)%Z)) : word) = Some 27701283. Proof. vm_refl. Qed.
Lemma RE_inflate_x262c : is_ecall 27701283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x262c : decode_any 27701283 = Some (Store SZ8 13 26 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2630 *)
Lemma RF_inflate_x2630 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2630)%Z)) : word) = Some 24552483. Proof. vm_refl. Qed.
Lemma RE_inflate_x2630 : is_ecall 24552483 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2630 : decode_any 24552483 = Some (Store SZ4 13 23 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2634 *)
Lemma RF_inflate_x2634 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2634)%Z)) : word) = Some 10926115. Proof. vm_refl. Qed.
Lemma RE_inflate_x2634 : is_ecall 10926115 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2634 : decode_any 10926115 = Some (Store SZ8 13 10 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2638 *)
Lemma RF_inflate_x2638 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2638)%Z)) : word) = Some 9878563. Proof. vm_refl. Qed.
Lemma RE_inflate_x2638 : is_ecall 9878563 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2638 : decode_any 9878563 = Some (Store SZ8 13 9 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x263c *)
Lemma RF_inflate_x263c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x263c)%Z)) : word) = Some 49717283. Proof. vm_refl. Qed.
Lemma RE_inflate_x263c : is_ecall 49717283 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x263c : decode_any 49717283 = Some (Store SZ4 13 15 32, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2640 *)
Lemma RF_inflate_x2640 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2640)%Z)) : word) = Some 48673827. Proof. vm_refl. Qed.
Lemma RE_inflate_x2640 : is_ecall 48673827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2640 : decode_any 48673827 = Some (Store SZ8 13 14 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2644 *)
Lemma RF_inflate_x2644 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2644)%Z)) : word) = Some 50607363. Proof. vm_refl. Qed.
Lemma RE_inflate_x2644 : is_ecall 50607363 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2644 : decode_any 50607363 = Some (Load SZ8 true 10 8 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2648 *)
Lemma RF_inflate_x2648 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2648)%Z)) : word) = Some 17057539. Proof. vm_refl. Qed.
Lemma RE_inflate_x2648 : is_ecall 17057539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2648 : decode_any 17057539 = Some (Load SZ1 false 14 8 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x264c *)
Lemma RF_inflate_x264c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x264c)%Z)) : word) = Some 12911923. Proof. vm_refl. Qed.
Lemma RE_inflate_x264c : is_ecall 12911923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x264c : decode_any 12911923 = Some (Op ALU_ADD 10 10 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2650 *)
Lemma RF_inflate_x2650 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2650)%Z)) : word) = Some 4683539. Proof. vm_refl. Qed.
Lemma RE_inflate_x2650 : is_ecall 4683539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2650 : decode_any 4683539 = Some (OpImm ALU_AND 14 14 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2654 *)
Lemma RF_inflate_x2654 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2654)%Z)) : word) = Some 44316707. Proof. vm_refl. Qed.
Lemma RE_inflate_x2654 : is_ecall 44316707 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2654 : decode_any 44316707 = Some (Store SZ8 8 10 48, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2658 *)
Lemma RF_inflate_x2658 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2658)%Z)) : word) = Some 127152163. Proof. vm_refl. Qed.
Lemma RE_inflate_x2658 : is_ecall 127152163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2658 : decode_any 127152163 = Some (Store SZ8 8 25 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x265c *)
Lemma RF_inflate_x265c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x265c)%Z)) : word) = Some 120857635. Proof. vm_refl. Qed.
Lemma RE_inflate_x265c : is_ecall 120857635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x265c : decode_any 120857635 = Some (Store SZ4 8 19 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2660 *)
Lemma RF_inflate_x2660 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2660)%Z)) : word) = Some 101123171. Proof. vm_refl. Qed.
Lemma RE_inflate_x2660 : is_ecall 101123171 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2660 : decode_any 101123171 = Some (Branch BC_EQ 14 0 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2664 *)
Lemma RF_inflate_x2664 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2664)%Z)) : word) = Some 116916835. Proof. vm_refl. Qed.
Lemma RE_inflate_x2664 : is_ecall 116916835 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2664 : decode_any 116916835 = Some (Branch BC_EQ 16 15 100, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2668 *)
Lemma RF_inflate_x2668 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2668)%Z)) : word) = Some 29631875. Proof. vm_refl. Qed.
Lemma RE_inflate_x2668 : is_ecall 29631875 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2668 : decode_any 29631875 = Some (Load SZ4 true 11 8 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x266c *)
Lemma RF_inflate_x266c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x266c)%Z)) : word) = Some 9450803. Proof. vm_refl. Qed.
Lemma RE_inflate_x266c : is_ecall 9450803 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x266c : decode_any 9450803 = Some (Op ALU_SLTU 10 0 9, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2670 *)
Lemma RF_inflate_x2670 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2670)%Z)) : word) = Some 12895923. Proof. vm_refl. Qed.
Lemma RE_inflate_x2670 : is_ecall 12895923 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2670 : decode_any 12895923 = Some (Op ALU_XOR 13 9 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2674 *)
Lemma RF_inflate_x2674 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2674)%Z)) : word) = Some 1488531. Proof. vm_refl. Qed.
Lemma RE_inflate_x2674 : is_ecall 1488531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2674 : decode_any 1488531 = Some (OpImm ALU_SLTU 13 13 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2678 *)
Lemma RF_inflate_x2678 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2678)%Z)) : word) = Some 13976883. Proof. vm_refl. Qed.
Lemma RE_inflate_x2678 : is_ecall 13976883 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2678 : decode_any 13976883 = Some (Op ALU_XOR 10 10 13, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x267c *)
Lemma RF_inflate_x267c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x267c)%Z)) : word) = Some 12891827. Proof. vm_refl. Qed.
Lemma RE_inflate_x267c : is_ecall 12891827 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x267c : decode_any 12891827 = Some (Op ALU_SLTU 13 9 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2680 *)
Lemma RF_inflate_x2680 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2680)%Z)) : word) = Some 4294362771. Proof. vm_refl. Qed.
Lemma RE_inflate_x2680 : is_ecall 4294362771 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2680 : decode_any 4294362771 = Some (OpImm ALU_XOR 13 13 4095, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2684 *)
Lemma RF_inflate_x2684 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2684)%Z)) : word) = Some 10941747. Proof. vm_refl. Qed.
Lemma RE_inflate_x2684 : is_ecall 10941747 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2684 : decode_any 10941747 = Some (Op ALU_AND 10 13 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2688 *)
Lemma RF_inflate_x2688 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2688)%Z)) : word) = Some 364131. Proof. vm_refl. Qed.
Lemma RE_inflate_x2688 : is_ecall 364131 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2688 : decode_any 364131 = Some (Branch BC_EQ 11 0 28, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x268c *)
Lemma RF_inflate_x268c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x268c)%Z)) : word) = Some 436537955. Proof. vm_refl. Qed.
Lemma RE_inflate_x268c : is_ecall 436537955 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x268c : decode_any 436537955 = Some (Branch BC_EQ 10 0 436, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2690 *)
Lemma RF_inflate_x2690 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2690)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x2690 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2690 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2694 *)
Lemma RF_inflate_x2694 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2694)%Z)) : word) = Some 1086621107. Proof. vm_refl. Qed.
Lemma RE_inflate_x2694 : is_ecall 1086621107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2694 : decode_any 1086621107 = Some (Op ALU_SUB 11 9 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2698 *)
Lemma RF_inflate_x2698 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2698)%Z)) : word) = Some 656915. Proof. vm_refl. Qed.
Lemma RE_inflate_x2698 : is_ecall 656915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2698 : decode_any 656915 = Some (OpImm ALU_ADD 12 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x269c *)
Lemma RF_inflate_x269c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x269c)%Z)) : word) = Some 2568974575. Proof. vm_refl. Qed.
Lemma RE_inflate_x269c : is_ecall 2568974575 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x269c : decode_any 2568974575 = Some (Jal 1 2062736, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26a0 *)
Lemma RF_inflate_x26a0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26a0)%Z)) : word) = Some 25165935. Proof. vm_refl. Qed.
Lemma RE_inflate_x26a0 : is_ecall 25165935 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26a0 : decode_any 25165935 = Some (Jal 0 24, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26a4 *)
Lemma RF_inflate_x26a4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26a4)%Z)) : word) = Some 402984547. Proof. vm_refl. Qed.
Lemma RE_inflate_x26a4 : is_ecall 402984547 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26a4 : decode_any 402984547 = Some (Branch BC_EQ 10 0 412, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26a8 *)
Lemma RF_inflate_x26a8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26a8)%Z)) : word) = Some 42218755. Proof. vm_refl. Qed.
Lemma RE_inflate_x26a8 : is_ecall 42218755 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26a8 : decode_any 42218755 = Some (Load SZ8 true 10 8 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26ac *)
Lemma RF_inflate_x26ac : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26ac)%Z)) : word) = Some 1086621107. Proof. vm_refl. Qed.
Lemma RE_inflate_x26ac : is_ecall 1086621107 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26ac : decode_any 1086621107 = Some (Op ALU_SUB 11 9 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26b0 *)
Lemma RF_inflate_x26b0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26b0)%Z)) : word) = Some 656915. Proof. vm_refl. Qed.
Lemma RE_inflate_x26b0 : is_ecall 656915 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26b0 : decode_any 656915 = Some (OpImm ALU_ADD 12 20 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26b4 *)
Lemma RF_inflate_x26b4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26b4)%Z)) : word) = Some 3969868015. Proof. vm_refl. Qed.
Lemma RE_inflate_x26b4 : is_ecall 3969868015 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26b4 : decode_any 3969868015 = Some (Jal 1 2059976, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26b8 *)
Lemma RF_inflate_x26b8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26b8)%Z)) : word) = Some 44315683. Proof. vm_refl. Qed.
Lemma RE_inflate_x26b8 : is_ecall 44315683 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26b8 : decode_any 44315683 = Some (Store SZ8 8 10 40, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26bc *)
Lemma RF_inflate_x26bc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26bc)%Z)) : word) = Some 591507. Proof. vm_refl. Qed.
Lemma RE_inflate_x26bc : is_ecall 591507 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26bc : decode_any 591507 = Some (OpImm ALU_ADD 13 18 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26c0 *)
Lemma RF_inflate_x26c0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26c0)%Z)) : word) = Some 111751203. Proof. vm_refl. Qed.
Lemma RE_inflate_x26c0 : is_ecall 111751203 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26c0 : decode_any 111751203 = Some (Store SZ8 18 10 96, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26c4 *)
Lemma RF_inflate_x26c4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26c4)%Z)) : word) = Some 142685571. Proof. vm_refl. Qed.
Lemma RE_inflate_x26c4 : is_ecall 142685571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26c4 : decode_any 142685571 = Some (Load SZ8 true 11 2 136, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26c8 *)
Lemma RF_inflate_x26c8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26c8)%Z)) : word) = Some 12854531. Proof. vm_refl. Qed.
Lemma RE_inflate_x26c8 : is_ecall 12854531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26c8 : decode_any 12854531 = Some (Load SZ4 true 10 8 12, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26cc *)
Lemma RF_inflate_x26cc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26cc)%Z)) : word) = Some 109324035. Proof. vm_refl. Qed.
Lemma RE_inflate_x26cc : is_ecall 109324035 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26cc : decode_any 109324035 = Some (Load SZ4 true 14 8 104, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26d0 *)
Lemma RF_inflate_x26d0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26d0)%Z)) : word) = Some 10499379. Proof. vm_refl. Qed.
Lemma RE_inflate_x26d0 : is_ecall 10499379 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26d0 : decode_any 10499379 = Some (Op ALU_SLTU 10 0 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26d4 *)
Lemma RF_inflate_x26d4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26d4)%Z)) : word) = Some 6624531. Proof. vm_refl. Qed.
Lemma RE_inflate_x26d4 : is_ecall 6624531 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26d4 : decode_any 6624531 = Some (ShiftImm ALU_SLL 10 10 6, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26d8 *)
Lemma RF_inflate_x26d8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26d8)%Z)) : word) = Some 10946099. Proof. vm_refl. Qed.
Lemma RE_inflate_x26d8 : is_ecall 10946099 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26d8 : decode_any 10946099 = Some (Op ALU_ADD 12 14 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26dc *)
Lemma RF_inflate_x26dc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26dc)%Z)) : word) = Some 10945851. Proof. vm_refl. Qed.
Lemma RE_inflate_x26dc : is_ecall 10945851 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26dc : decode_any 10945851 = Some (Op32 ALU_ADD 10 14 10, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26e0 *)
Lemma RF_inflate_x26e0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26e0)%Z)) : word) = Some 382013539. Proof. vm_refl. Qed.
Lemma RE_inflate_x26e0 : is_ecall 382013539 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26e0 : decode_any 382013539 = Some (Branch BC_NE 10 12 352, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26e4 *)
Lemma RF_inflate_x26e4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26e4)%Z)) : word) = Some 8660227. Proof. vm_refl. Qed.
Lemma RE_inflate_x26e4 : is_ecall 8660227 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26e4 : decode_any 8660227 = Some (Load SZ4 true 10 8 8, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26e8 *)
Lemma RF_inflate_x26e8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26e8)%Z)) : word) = Some 395163. Proof. vm_refl. Qed.
Lemma RE_inflate_x26e8 : is_ecall 395163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26e8 : decode_any 395163 = Some (OpImm32 15 12 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26ec *)
Lemma RF_inflate_x26ec : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26ec)%Z)) : word) = Some 17975. Proof. vm_refl. Qed.
Lemma RE_inflate_x26ec : is_ecall 17975 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26ec : decode_any 17975 = Some (Lui 12 4, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26f0 *)
Lemma RF_inflate_x26f0 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26f0)%Z)) : word) = Some 4092987163. Proof. vm_refl. Qed.
Lemma RE_inflate_x26f0 : is_ecall 4092987163 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26f0 : decode_any 4092987163 = Some (OpImm32 14 12 3903, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26f4 *)
Lemma RF_inflate_x26f4 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26f4)%Z)) : word) = Some 15025971. Proof. vm_refl. Qed.
Lemma RE_inflate_x26f4 : is_ecall 15025971 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26f4 : decode_any 15025971 = Some (Op ALU_XOR 14 10 14, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26f8 *)
Lemma RF_inflate_x26f8 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26f8)%Z)) : word) = Some 1521427. Proof. vm_refl. Qed.
Lemma RE_inflate_x26f8 : is_ecall 1521427 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26f8 : decode_any 1521427 = Some (OpImm ALU_SLTU 14 14 1, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x26fc *)
Lemma RF_inflate_x26fc : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x26fc)%Z)) : word) = Some 7804947. Proof. vm_refl. Qed.
Lemma RE_inflate_x26fc : is_ecall 7804947 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x26fc : decode_any 7804947 = Some (ShiftImm ALU_SLL 16 14 7, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2700 *)
Lemma RF_inflate_x2700 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2700)%Z)) : word) = Some 17270579. Proof. vm_refl. Qed.
Lemma RE_inflate_x2700 : is_ecall 17270579 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2700 : decode_any 17270579 = Some (Op ALU_ADD 14 15 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2704 *)
Lemma RF_inflate_x2704 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2704)%Z)) : word) = Some 17270715. Proof. vm_refl. Qed.
Lemma RE_inflate_x2704 : is_ecall 17270715 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2704 : decode_any 17270715 = Some (Op32 ALU_ADD 15 15 16, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2708 *)
Lemma RF_inflate_x2708 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2708)%Z)) : word) = Some 317168739. Proof. vm_refl. Qed.
Lemma RE_inflate_x2708 : is_ecall 317168739 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2708 : decode_any 317168739 = Some (Branch BC_NE 15 14 312, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x270c *)
Lemma RF_inflate_x270c : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x270c)%Z)) : word) = Some 460571. Proof. vm_refl. Qed.
Lemma RE_inflate_x270c : is_ecall 460571 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x270c : decode_any 460571 = Some (OpImm32 14 14 0, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2710 *)
Lemma RF_inflate_x2710 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2710)%Z)) : word) = Some 4101375899. Proof. vm_refl. Qed.
Lemma RE_inflate_x2710 : is_ecall 4101375899 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2710 : decode_any 4101375899 = Some (OpImm32 15 12 3911, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2714 *)
Lemma RF_inflate_x2714 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2714)%Z)) : word) = Some 4096132635. Proof. vm_refl. Qed.
Lemma RE_inflate_x2714 : is_ecall 4096132635 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2714 : decode_any 4096132635 = Some (OpImm32 12 12 3906, 4%Z). Proof. vm_refl. Qed.
(* inflate+0x2718 *)
Lemma RF_inflate_x2718 : fetch_word R_segs ((symaddr ((SymR2U.s_inflate + 0x2718)%Z)) : word) = Some 16074675. Proof. vm_refl. Qed.
Lemma RE_inflate_x2718 : is_ecall 16074675 = false. Proof. reflexivity. Qed.
Lemma RD_inflate_x2718 : decode_any 16074675 = Some (Op ALU_XOR 15 10 15, 4%Z). Proof. vm_refl. Qed.
End FXG.
