(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by KAI-YUE, 2026-12: made from parts of projects/libtasn1/asn1_get_length_der_fuzzer/proofs/lib/H/GldHarness.v at commit theorem-labs/oss-verify-proofs@2f21ce7a9: the tactic setup and the two rw_cells_app lemmas; the program table and the rest are new. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt.
Import OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNotJ. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require Import RProgNot. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib Require Import NElim. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RegFold. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require RProgAt. From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc Require JunkAbs.


From OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.H Require Import LenPlain.
Import ListNotations.
Open Scope bv_scope.

(* The code only BER has, with the harness: offsets are from the harness entry 0x12ae0.
   0 LLVMFuzzerTestOneInput; 264 asn1_get_tag_der; 468 asn1_get_length_ber;
   572 _asn1_get_indefinite_length_string.  asn1_get_length_der (offset 40) is in LenPlain. *)
Definition ber_prog : RStep.ptree :=
  (PNode 548%Z
    (PNode 384%Z
      (PNode 304%Z
        (PNode 264%Z
          (PNode 20%Z
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 0 12 0 512 4
              (PJ_Branch_BC_LTU_nnn 4 12 11 28 4
              (PJ_OpImm_ALU_ADD_nnn 8 2 2 4080 4
              (PJ_Store_SZ8_nnn 12 2 1 8 4
              (PJ_OpImm_ALU_ADD_nnn 16 12 2 4 4 nil))))))
            (PLeaf
              (PJ_Jal_nn 20 1 448 4
              (PJ_Load_SZ8_true_nnn 24 1 2 8 4
              (PJ_OpImm_ALU_ADD_nnn 28 2 2 16 4
              (PJ_OpImm_ALU_ADD_nnn 32 10 0 0 4
              (PJ_Jalr_nnn 36 0 1 0 4 nil)))))))
          (PNode 284%Z
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 264 15 10 0 4
              (PJ_OpImm_ALU_ADD_nnn 268 10 0 4 4
              (PJ_Branch_BC_EQ_nnn 272 15 0 112 4
              (PJ_OpImm_ALU_ADD_nnn 276 16 0 2 4
              (PJ_Branch_BC_LT_nnn 280 11 16 104 4 nil))))))
            (PLeaf
              (PJ_Branch_BC_EQ_nnn 284 13 0 100 4
              (PJ_Load_SZ1_false_nnn 288 16 15 0 4
              (PJ_OpImm_ALU_AND_nnn 292 16 16 224 4
              (PJ_Store_SZ1_nnn 296 12 16 0 4
              (PJ_Load_SZ1_false_nnn 300 12 15 0 4 nil))))))))
        (PNode 344%Z
          (PNode 324%Z
            (PLeaf
              (PJ_OpImm_ALU_AND_nnn 304 12 12 31 4
              (PJ_OpImm_ALU_ADD_nnn 308 16 0 31 4
              (PJ_Branch_BC_NE_nnn 312 12 16 76 4
              (PJ_OpImm_ALU_ADD_nnn 316 16 0 0 4
              (PJ_ShiftImm_ALU_SLL_nnn 320 12 11 32 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 324 15 15 1 4
              (PJ_ShiftImm_ALU_SRL_nnn 328 12 12 32 4
              (PJ_OpImm_ALU_ADD_nnn 332 17 12 4095 4
              (PJ_OpImm_ALU_ADD_nnn 336 12 0 1 4
              (PJ_Load_SZ1_true_nnn 340 5 15 0 4 nil)))))))
          (PNode 364%Z
            (PLeaf
              (PJ_Branch_BC_GE_nnn 344 5 0 84 4
              (PJ_ShiftImm32_ALU_SRL_nnn 348 6 16 25 4
              (PJ_Branch_BC_NE_nnn 352 6 0 32 4
              (PJ_ShiftImm_ALU_SLL_nnn 356 16 16 7 4
              (PJ_OpImm_ALU_AND_nnn 360 5 5 127 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 364 15 15 1 4
              (PJ_OpImm_ALU_ADD_nnn 368 17 17 4095 4
              (PJ_Op_ALU_OR_nnn 372 16 16 5 4
              (PJ_OpImm32_nnn 376 12 12 1 4
              (PJ_Branch_BC_NE_nnn 380 17 0 8152 4 nil)))))))))
      (PNode 464%Z
        (PNode 424%Z
          (PNode 404%Z
            (PLeaf
              (PJ_Jalr_nnn 384 0 1 0 4
              (PJ_OpImm_ALU_ADD_nnn 388 10 0 1 4
              (PJ_Store_SZ4_nnn 392 13 10 0 4
              (PJ_Load_SZ1_false_nnn 396 11 15 0 4
              (PJ_OpImm_ALU_AND_nnn 400 11 11 31 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 404 10 0 0 4
              (PJ_Branch_BC_EQ_nnn 408 14 0 8168 4
              (PJ_ShiftImm_ALU_SLL_nnn 412 11 11 32 4
              (PJ_ShiftImm_ALU_SRL_nnn 416 11 11 32 4
              (PJ_Store_SZ8_nnn 420 14 11 0 4 nil)))))))
          (PNode 444%Z
            (PLeaf
              (PJ_Jalr_nnn 424 0 1 0 4
              (PJ_Branch_BC_GE_nnn 428 12 11 8148 4
              (PJ_ShiftImm32_ALU_SRL_nnn 432 11 16 25 4
              (PJ_Branch_BC_NE_nnn 436 11 0 8140 4
              (PJ_Load_SZ1_false_nnn 440 10 15 0 4 nil))))))
            (PLeaf
              (PJ_ShiftImm_ALU_SLL_nnn 444 16 16 7 4
              (PJ_OpImm_ALU_ADD_nnn 448 12 12 1 4
              (PJ_OpImm_ALU_AND_nnn 452 10 10 127 4
              (PJ_Op_ALU_OR_nnn 456 11 16 10 4
              (PJ_Store_SZ4_nnn 460 13 12 0 4 nil))))))))
        (PNode 504%Z
          (PNode 484%Z
            (PLeaf
              (PJ_Jal_nn 464 0 2097092 4
              (PJ_OpImm_ALU_ADD_nnn 468 2 2 4064 4
              (PJ_Store_SZ8_nnn 472 2 1 24 4
              (PJ_Store_SZ8_nnn 476 2 8 16 4
              (PJ_Store_SZ8_nnn 480 2 9 8 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 484 8 11 0 4
              (PJ_OpImm_ALU_ADD_nnn 488 9 10 0 4
              (PJ_Jal_nn 492 1 2096700 4
              (PJ_OpImm_ALU_ADD_nnn 496 11 0 2 4
              (PJ_Store_SZ4_nnn 500 2 10 4 4 nil)))))))
          (PNode 524%Z
            (PLeaf
              (PJ_Branch_BC_LT_nnn 504 8 11 44 4
              (PJ_OpImm_ALU_ADD_nnn 508 11 0 4095 4
              (PJ_Branch_BC_NE_nnn 512 10 11 36 4
              (PJ_OpImm_ALU_ADD_nnn 516 10 9 1 4
              (PJ_OpImm32_nnn 520 11 8 4095 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 524 12 2 4 4
              (PJ_Jal_nn 528 1 44 4
              (PJ_Branch_BC_EQ_nnn 532 10 0 12 4
              (PJ_OpImm_ALU_ADD_nnn 536 10 0 4093 4
              (PJ_Jal_nn 540 0 12 4
              (PJ_Load_SZ4_true_nnn 544 10 2 4 4 nil)))))))))))
    (PNode 708%Z
      (PNode 628%Z
        (PNode 588%Z
          (PNode 568%Z
            (PLeaf
              (PJ_OpImm32_nnn 548 10 10 0 4
              (PJ_Load_SZ8_true_nnn 552 1 2 24 4
              (PJ_Load_SZ8_true_nnn 556 8 2 16 4
              (PJ_Load_SZ8_true_nnn 560 9 2 8 4
              (PJ_OpImm_ALU_ADD_nnn 564 2 2 32 4 nil))))))
            (PLeaf
              (PJ_Jalr_nnn 568 0 1 0 4
              (PJ_OpImm_ALU_ADD_nnn 572 2 2 3984 4
              (PJ_Store_SZ8_nnn 576 2 1 104 4
              (PJ_Store_SZ8_nnn 580 2 8 96 4
              (PJ_Store_SZ8_nnn 584 2 9 88 4 nil)))))))
          (PNode 608%Z
            (PLeaf
              (PJ_Store_SZ8_nnn 588 2 18 80 4
              (PJ_Store_SZ8_nnn 592 2 19 72 4
              (PJ_Store_SZ8_nnn 596 2 20 64 4
              (PJ_Store_SZ8_nnn 600 2 21 56 4
              (PJ_Store_SZ8_nnn 604 2 22 48 4 nil))))))
            (PLeaf
              (PJ_Store_SZ8_nnn 608 2 23 40 4
              (PJ_Store_SZ8_nnn 612 2 24 32 4
              (PJ_Store_SZ8_nnn 616 2 25 24 4
              (PJ_OpImm_ALU_ADD_nnn 620 8 12 0 4
              (PJ_OpImm_ALU_ADD_nnn 624 9 10 0 4 nil))))))))
        (PNode 668%Z
          (PNode 648%Z
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 628 23 0 0 4
              (PJ_OpImm_ALU_ADD_nnn 632 10 0 0 4
              (PJ_OpImm_ALU_ADD_nnn 636 21 0 2 4
              (PJ_OpImm_ALU_ADD_nnn 640 22 0 4095 4
              (PJ_OpImm_ALU_ADD_nnn 644 24 10 0 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 648 18 11 0 4
              (PJ_Op_ALU_ADD_nnn 652 10 9 23 4
              (PJ_Branch_BC_LT_nnn 656 18 21 20 4
              (PJ_Load_SZ1_false_nnn 660 11 10 0 4
              (PJ_Branch_BC_NE_nnn 664 11 0 12 4 nil)))))))
          (PNode 688%Z
            (PLeaf
              (PJ_Load_SZ1_false_nnn 668 11 10 1 4
              (PJ_Branch_BC_EQ_nnn 672 11 0 120 4
              (PJ_OpImm_ALU_ADD_nnn 676 12 2 7 4
              (PJ_OpImm_ALU_ADD_nnn 680 13 2 20 4
              (PJ_OpImm_ALU_ADD_nnn 684 14 2 8 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 688 11 18 0 4
              (PJ_Jal_nn 692 1 2096724 4
              (PJ_OpImm_ALU_ADD_nnn 696 19 0 4 4
              (PJ_Branch_BC_NE_nnn 700 10 0 116 4
              (PJ_Load_SZ4_true_nnn 704 25 2 20 4 nil)))))))))
      (PNode 788%Z
        (PNode 748%Z
          (PNode 728%Z
            (PLeaf
              (PJ_Op32_ALU_SUB_nnn 708 20 18 25 4
              (PJ_Branch_BC_LT_nnn 712 20 0 104 4
              (PJ_Op32_ALU_ADD_nnn 716 23 25 23 4
              (PJ_Op_ALU_ADD_nnn 720 10 9 23 4
              (PJ_OpImm_ALU_ADD_nnn 724 12 2 16 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 728 11 20 0 4
              (PJ_Jal_nn 732 1 2096460 4
              (PJ_Store_SZ4_nnn 736 2 10 20 4
              (PJ_Branch_BC_LT_nnn 740 10 22 76 4
              (PJ_Branch_BC_EQ_nnn 744 10 22 28 4 nil)))))))
          (PNode 768%Z
            (PLeaf
              (PJ_Load_SZ4_true_nnn 748 11 2 16 4
              (PJ_Op_ALU_ADD_nnn 752 10 11 10 4
              (PJ_Op32_ALU_SUB_nnn 756 18 20 10 4
              (PJ_Op32_ALU_ADD_nnn 760 23 10 23 4
              (PJ_Branch_BC_GE_nnn 764 18 0 8080 4 nil))))))
            (PLeaf
              (PJ_Jal_nn 768 0 48 4
              (PJ_OpImm32_nnn 772 10 24 1 4
              (PJ_OpImm32_nnn 776 23 23 1 4
              (PJ_OpImm32_nnn 780 11 20 4095 4
              (PJ_Branch_BC_NE_nnn 784 18 25 8052 4 nil))))))))
        (PNode 828%Z
          (PNode 808%Z
            (PLeaf
              (PJ_Jal_nn 788 0 28 4
              (PJ_OpImm32_nnn 792 23 23 2 4
              (PJ_OpImm32_nnn 796 11 18 4094 4
              (PJ_OpImm32_nnn 800 10 24 4095 4
              (PJ_Branch_BC_GE_nnn 804 24 21 8032 4 nil))))))
            (PLeaf
              (PJ_OpImm_ALU_ADD_nnn 808 19 0 0 4
              (PJ_Store_SZ4_nnn 812 8 23 0 4
              (PJ_OpImm_ALU_ADD_nnn 816 10 19 0 4
              (PJ_Load_SZ8_true_nnn 820 1 2 104 4
              (PJ_Load_SZ8_true_nnn 824 8 2 96 4 nil)))))))
          (PNode 848%Z
            (PLeaf
              (PJ_Load_SZ8_true_nnn 828 9 2 88 4
              (PJ_Load_SZ8_true_nnn 832 18 2 80 4
              (PJ_Load_SZ8_true_nnn 836 19 2 72 4
              (PJ_Load_SZ8_true_nnn 840 20 2 64 4
              (PJ_Load_SZ8_true_nnn 844 21 2 56 4 nil))))))
            (PLeaf
              (PJ_Load_SZ8_true_nnn 848 22 2 48 4
              (PJ_Load_SZ8_true_nnn 852 23 2 40 4
              (PJ_Load_SZ8_true_nnn 856 24 2 32 4
              (PJ_Load_SZ8_true_nnn 860 25 2 24 4
              (PJ_OpImm_ALU_ADD_nnn 864 2 2 112 4
              (PJ_Jalr_nnn 868 0 1 0 4 nil)))))))))))).

Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.step2_with rp rpm vh ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2_with rp rpm vh.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.SysStep.step_ecall ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep_ecall.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.solve_load ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asolve_load.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.solve_cond ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asolve_cond.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.step ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.stepz ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.stepz_fast ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.astep2_fast.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.SysStep.sys_nret ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.asys_nret.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Tac.post_call segs m ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.apost_call segs m.

(* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.simp_regs ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RegFold.simp_regs_f.
(* [comment removed for export] *)
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.RTac.find_t_eval k t ::= OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.RProgAt.find_t_eval_at k t.
Local Ltac OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.Lib.Step.split_for_access H segs m A cs kn n ::=
  OSSVerify.Proofs.libtasn1.asn1_get_length_ber_fuzzer.lib.J.RL.Reloc.JunkAbs.split_for_access_abs H segs m A cs kn n.

Section Segs.
  Variable segs : list Segment.
  Lemma rw_cells_app_split : forall m A cs1 cs2,
    rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
  Proof.
    intros m A cs1 cs2 [[Hwf HB] (W0 & W1 & W)].
    apply cells_wf_app in Hwf. destruct Hwf as [H1 H2].
    rewrite cells_bytes_app in HB. apply bytes_at_app in HB. destruct HB as [B1 B2].
    rewrite (cells_bytes_length cs1 H1) in B2. rewrite cells_size_app, Nat2Z.inj_add in W1, W.
    pose proof (bytes_at_bound _ _ _ _ B1) as BB1.
    split; (split; [split; assumption|]); (split; [lia|]); (split; [lia|]); intros i Hi.
    - apply W. lia.
    - replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply W. lia.
  Qed.
  Lemma rw_cells_app_join : forall m A cs1 cs2,
    rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
  Proof.
    intros m A cs1 cs2 [[H1 B1] (W0 & W1 & W)] [[H2 B2] (V0 & V1 & V)].
    split; [split|].
    - apply cells_wf_app. split; assumption.
    - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 H1). exact B2.
    - rewrite cells_size_app, Nat2Z.inj_add. split; [lia|]. split; [lia|]. intros i Hi.
      destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))); [apply W; lia|].
      replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply V. lia.
  Qed.
End Segs.

Ltac sw32 := repeat match goal with |- context [bv_swrap 32 ?e] => rewrite (bv_swrap_small 32 e) by (change (bv_half_modulus 32) with (2^31)%Z; lia) end.

Lemma le1_byte : forall w : word, le1 w = [Z_to_bv 8 (bv_unsigned w)].
Proof. intros w. unfold le1. reflexivity. Qed.

Section Img.
  Context {IMG : RImg}.
  Context {CODE_ber : CodeAtT img_segs (sym 0x12ae0) ber_prog}.
  Context {RB_ber : RelCode (sym 0x12ae0) 872}.

  (* asn1_get_length_der, at offset 40, with addresses as integers. *)
  Definition len_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (P Q : Z) (der : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' v',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom img_segs)
      /\ munch [(Q, Q + 4)%Z] m m' /\ wmono img_segs m m'
      /\ bytes_at img_segs m' P der /\ rw_cells img_segs m' Q [C4 v']
      /\ gld_res (Z.of_nat (length der)) r v'.
  Definition len_contract : Prop := forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (der : list byte) (bs : list byte) (P Q N : Z),
    bytes_at img_segs m P der -> (0 <= P < 2^64)%Z -> (0 <= Q < 2^64)%Z ->
    N = Z.of_nat (length der) -> (N <= 512)%Z ->
    rw_cells img_segs m Q [CB 4 bs] ->
    (Q + 4 <= P \/ P + N <= Q)%Z ->
    evt img_segs (len_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P Q der m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 N) (Z_to_bv 64 Q) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (sym 0x12ae0 + 40)) fc None m (seg_rom img_segs)).
  Context {SPEC_len : len_contract}.

(* ---- asn1_get_tag_der: S is the caller's frame; the tag class goes to S + 7, the
   tag to S + 8, the length of the tag to S + 20. ---- *)
Definition tag_res (n : Z) (r : word) (cs : list cell) : Prop :=
  (r = Z_to_bv 64 4 /\ cells_size cs = 24%nat)
  \/ (r = Z_to_bv 64 0 /\ exists j V, cs = [CB 20 j; C4 (Z_to_bv 64 V)] /\ (1 <= V <= n)%Z).
Definition tag_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P S : Z) (der : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 r a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' cs,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom img_segs)
    /\ munch [(S, S + 24)%Z] m m' /\ wmono img_segs m m'
    /\ bytes_at img_segs m' P der /\ rw_cells img_segs m' S cs
    /\ tag_res (Z.of_nat (length der)) r cs.

Section Tag.
  Variables (ra sp gp tp t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (P S : Z) (der : list byte) (m : word -> option byte).
  Hypothesis LEN : (length der <= 512)%nat.
  Hypothesis PR : (0 < P < 2^64)%Z.
  Hypothesis SR : (0 < S /\ S + 24 < 2^64)%Z.
  Hypothesis DISJ : (P + Z.of_nat (length der) <= S)%Z.
  Abbreviation n := (Z.of_nat (length der)).
  Abbreviation W := [(S, S + 24)%Z].
  Abbreviation POST := (tag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P S der m).
  Abbreviation ST off t0 t1 a0 a1 a2 a5 a6 a7 mm :=
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 (S + 20)) (Z_to_bv 64 (S + 8)) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (sym 0x12ae0 + off)) fc None mm (seg_rom img_segs)).

  (* 0x12c74: store the tag and return 0. *)
  Lemma tag_tail : forall mm j c k V t0 t1 a0 a1 a2 a5 a6 a7,
    bytes_at img_segs mm P der -> rw_cells img_segs mm S [CB 7 j; C1 c; CB 12 k; C4 (Z_to_bv 64 V)] ->
    munch W m mm -> wmono img_segs m mm -> (1 <= V <= n)%Z ->
    evt img_segs POST (ST 404 t0 t1 a0 a1 a2 a5 a6 a7 mm).
  Proof.
    intros mm j c k V t0 t1 a0 a1 a2 a5 a6 a7 DER FR MU WM HV.
    zstep. zstep. brk K. { exfalso. lia. }
    zstep. zstep. zstep. zstep.
    match goal with H : rw_cells _ ?mm S [?x1; ?x2; ?x3; ?x4; ?x5] |- _ =>
      pose proof (rw_cells_merge img_segs mm S [] [x1; x2; x3; x4] [x5] H) as FM end.
    cbn [app cells_size csize Nat.add] in FM.
    finish; [exact FM|]. right. split; [reflexivity|]. eexists. exists V. split; [reflexivity|lia].
  Qed.

  (* 0x12c34: the long form; i bytes are behind us, n - i are left. *)
  Lemma tag_loop : forall (k : nat) (i : Z) mm j c jj (Acc T0 T1 : word),
    k = Z.to_nat (n - i) -> (1 <= i < n)%Z ->
    bytes_at img_segs mm P der -> rw_cells img_segs mm S [CB 7 j; C1 c; CB 16 jj] ->
    munch W m mm -> wmono img_segs m mm ->
    evt img_segs POST (ST 340 T0 T1 (Z_to_bv 64 4) (Z_to_bv 64 n) (Z_to_bv 64 i)
                          (Z_to_bv 64 (P + i)) Acc (Z_to_bv 64 (n - i)) mm).
  Proof.
    induction k as [|k IH]; intros i mm j c jj Acc T0 T1 Hk Hi DER FR MU WM; [lia|].
    destruct (nth_error der (Z.to_nat i)) as [b|] eqn:Nb; [|apply nth_error_None in Nb; lia].
    pose proof (u8ro_read img_segs mm P der i b (Z_to_bv 64 (P + i)) DER Nb ltac:(lia) ltac:(reflexivity)) as RD.
    zstep. zstep. brk K.
    - (* the last byte of the tag *)
      zstep. brk K1; sgn K1. { exfalso. lia. }
      zstep. zstep. brk K2. { zstep. finish; [eassumption|]. left. split; reflexivity. }
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply tag_tail; eauto; lia.
    - zstep. zstep. brk K1. { zstep. finish; [eassumption|]. left. split; reflexivity. }
      zstep. zstep. zstep. zstep. zstep. zstep. sw32. zstep. brk K2.
      + replace (P + i + 1)%Z with (P + (i + 1))%Z by lia.
        replace (n - i + -1)%Z with (n - (i + 1))%Z by lia.
        eapply (IH (i + 1)%Z); eauto; lia.
      + zstep. finish; [eassumption|]. left. split; reflexivity.
  Qed.
End Tag.

Lemma tag_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (der : list byte) (jk : list byte) (P S N : Z),
  bytes_at img_segs m P der -> (0 < P < 2^64)%Z -> (0 < S /\ S + 24 < 2^64)%Z ->
  N = Z.of_nat (length der) -> (N <= 512)%Z ->
  rw_cells img_segs m S [CB 24 jk] -> (P + N <= S)%Z ->
  evt img_segs (tag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P S der m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 N) (Z_to_bv 64 (S + 7)) (Z_to_bv 64 (S + 20)) (Z_to_bv 64 (S + 8)) a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (sym 0x12ae0 + 264)) fc None m (seg_rom img_segs)).
Proof.
  intros until N. intros DER PR SR -> LEN FR DISJ.
  pose proof (munch_refl [(S, S + 24)%Z] m) as MU. pose proof (wmono_refl img_segs m) as WM.
  zstep. zstep. zstep. brk K. { exfalso. lia. }
  zstep. zstep. brk K1; sgn K1. { zstep. finish; [eassumption|]. left. split; reflexivity. }
  zstep. brk K2. { exfalso. lia. }
  destruct (nth_error der 0) as [b0|] eqn:N0; [|apply nth_error_None in N0; lia].
  pose proof (u8ro_read img_segs m P der 0 b0 (Z_to_bv 64 P) DER N0 ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD.
  apply (rw_cells_split_CB _ _ _ [] 24 jk [] [7; 1; 16]%nat) in FR; [|reflexivity].
  cbn [app mk_CB_cells] in FR.
  zstep. zstep. zstep. rewrite le1_byte. mem_after_store. clear RD.
  match goal with D : bytes_at _ ?mm P der |- _ =>
    pose proof (u8ro_read img_segs mm P der 0 b0 (Z_to_bv 64 P) D N0 ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD end.
  zstep. zstep. zstep.

  zstep. brk K3.
  - (* short form: one byte *)
    zstep. zstep. clear RD.
    match goal with D : bytes_at _ ?mm P der |- _ =>
      pose proof (u8ro_read img_segs mm P der 0 b0 (Z_to_bv 64 P) D N0 ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD end.
    zstep. zstep. eapply tag_tail; eauto; lia.
  - zstep. zstep. zstep. zstep. zstep. zstep.
    replace (Z.of_nat (length der) mod 4294967296 + -1)%Z with (Z.of_nat (length der) - 1)%Z by (rewrite Z.mod_small by lia; lia).
    eapply (tag_loop) with (i := 1%Z); eauto; lia.
Qed.
End Img.
