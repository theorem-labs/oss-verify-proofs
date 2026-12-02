(*                   (api r2          UBSAN pin         , lps         ):                               the UBSan twin of the
   dsl_report walk lemma tr_report that       's DP A_reportGO takes from (      's) D17b/DP/Tr2/Sp/P_mut_lib.v:251, in the same
   continuation form, proved from       's r2 UBSan walk D17b/DU/Tr2/Sp/H_report.report_head (the 11-15 UBSan dsl_report walk on
   r2). Two differences from the plain statement, both the r2 UBSan code's:
   - the payload pointer premise is 0 < pA (the UBSan pointer check of dsl_report traps on a NULL or wrapping byte pointer;
                                         has the same premise);
   - the UBSan dsl_report also writes t1, t2 and t3 (x6, x7, x28) before it jumps to dsl_note, so the continuation takes those
     three registers free as well (plain: x5 and x17 only).
   P_DSL_REPORT / P_FMT_REPORT / P_DSL_NOTE' are P_mut_lib's names over the r2 UBSan table. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_pieces.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote H_report.
Import ListNotations.
Open Scope Z_scope.

Definition P_DSL_REPORT : Z := AddrU.f_dsl_report.     (** P_mut_lib.v:27's name *)
Definition P_FMT_REPORT : Z := AddrU.a_dsl_report_2.   (** "%s rc=%d n=%lu h=%016llx\n" *)
Definition P_DSL_NOTE' : Z := AddrU.f_dsl_note.        (** = DU Tr2/Sp/P_vnote.P_DSL_NOTE *)

Lemma tr_report : forall (Q : machine_state -> Prop) (vA wA rcv pA : Z) (bs : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  u8ro psegs m pA (F_fmt_fp_lib.zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < pA -> pA + zlength bs < 2^64 -> 0 <= rcv < 2^64 -> mem_inv psegs m ->
  (forall y5 y6 y7 y17 y28 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_REPORT) (Z_to_bv 64 wA) (Z_to_bv 64 rcv) (Z_to_bv 64 (zlength bs))
                          (Z_to_bv 64 (DslBytes.fnv64 bs)) (Z_to_bv 64 rcv) y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
                     F (Z_to_bv 64 P_DSL_NOTE') fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 wA) (Z_to_bv 64 rcv) (Z_to_bv 64 pA) (Z_to_bv 64 (zlength bs)) x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PB BY A0 AB RB MI K.
  assert (LB : Z.of_nat (length (F_fmt_fp_lib.zb bs)) = zlength bs) by (unfold zlength; rewrite F_fmt_fp_lib.zb_length; reflexivity).
  assert (MB : map bv_unsigned (F_fmt_fp_lib.zb bs) = bs) by (apply U_vnote.map_unsigned_zb; exact BY).
  rewrite <- LB.
  eapply evt_cut.
  { eapply H_report.report_head with (Q := fun ms => evt psegs Q ms) (vA := vA) (W := wA) (rc := rcv) (P := pA)
      (rcw := Z_to_bv 64 rcv) (pb := F_fmt_fp_lib.zb bs); [exact PB| exact A0| exact MI|].
    intros y5 y6 y7 y17 y28. rewrite MB, LB. exact (K y5 y6 y7 y17 y28). }
  intros ms' H'. exact H'.
Qed.
