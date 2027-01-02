(*                       arm 27 (mutate) on r2 UBSAN, walk parts D-R: the straight lines between the arm's library calls
   and the reload block. D: return of dsl_note target_run+0x28f4 -> the call of dsl_report (ra target_run+0x2910);
   E: target_run+0x2910 -> the call of dsl_hput (ra target_run+0x2924); F: target_run+0x2924 (li s10,0) -> the join
   target_run+0x2928; R: the reload block target_run+0x2928 .. +0x2940 -> the accounting tail target_run+0x2944 (P_ACCT).
   Route: 11-15 plain D17b/DP/Sp/P_tr_M.v tr_M6 / tr_M7 / tr_M8 / tr_SKIP (w2 source), r2 UBSan code. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition P27_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x28f4)).
Definition P27_RA_REPORT : Z := (addr! (AddrU.f_target_run + 0x2910)).
Definition P27_RA_HPUT : Z := (addr! (AddrU.f_target_run + 0x2924)).
Definition U_DSL_REPORT27 : Z := AddrU.f_dsl_report.
Definition U_DSL_HPUT27 : Z := AddrU.f_dsl_hput.
Definition P27_STR_OUT : Z := AddrU.a_target_run_20.   (** "  out" *)

(** D: auipc ; addi a1 ("  out") ; addi a0,sp,504 ; li a2,0 ; mv a3,s10 ; mv a4,s0 ; jal dsl_report *)
Lemma tr_D : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= SPF -> SPF + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_REPORT) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) (Z_to_bv 64 P27_STR_OUT)
                       (Z_to_bv 64 0) x26 x8 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 U_DSL_REPORT27) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                       x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P27_RET_NOTE, P27_RA_REPORT, P27_STR_OUT, U_DSL_REPORT27 in *.
  do 7 zstep. exact K.
Qed.

(** E: addi a0,sp,504 ; mv a1,s11 ; mv a2,s10 ; mv a3,s0 ; jal dsl_hput *)
Lemma tr_E : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= SPF -> SPF + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_HPUT) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 504)) x27 x26 x8
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 U_DSL_HPUT27) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                       x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P27_RA_REPORT, P27_RA_HPUT, U_DSL_HPUT27 in *.
  do 5 zstep. exact K.
Qed.

(** F: li s10,0 (DSL_OK) -> the join *)
Lemma tr_F : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27
                       x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_SKIP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                       x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P27_RA_HPUT, P27_SKIP in *.
  zstep. exact K.
Qed.

(** R: the reload block: ld s8,136(sp) (statics) ; li s11,1 ; addi s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) (FNV basis) ;
    ld s5,144(sp) (the op index saved at the arm entry) -> the accounting tail with the loop registers in place *)
Lemma tr_R : forall (Q : machine_state -> Prop) (SPF af rep : Z) (k : pconst) (opw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  0 <= SPF -> SPF + 1312 <= 2^64 -> PCONSTS m SPF k af rep -> rw_cells psegs m (SPF + 144) [C8 opw] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                       (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) opw (Z_to_bv 64 (SPF + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                       (Z_to_bv 64 (SPF + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                       (Z_to_bv 64 (SPF + P_VH_END)) x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BD OPC K.
  unfold PCONSTS, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in BD. destruct BD as (BDC & BDA & BDB).
  unfold P27_SKIP, P_ACCT, P_VH_OFF, P_VH_END, P_FNV_BASIS, PDSL_STATICS in *.
  do 7 zstep. exact K.
Qed.
