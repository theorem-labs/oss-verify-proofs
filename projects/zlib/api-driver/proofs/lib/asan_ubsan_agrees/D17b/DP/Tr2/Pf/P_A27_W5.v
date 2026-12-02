(*                       arm 27 (mutate) on r2 PLAIN, walk part 5.                                       (w2 source) tr_M6
   (l.768), tr_M7 (l.788), tr_M8 (l.801). r2 offsets: back from the note target_run+0x34c4: dsl_report(V, "  out", 0, copy,
   newn) at +0x34dc (ra +0x34e0); dsl_hput(V, kind, copy, newn) at +0x34f0 (ra +0x34f4); li s11,0 ; j reload block.
   Difference to 11-15: tr_M6_r2 stops at dsl_report's ENTRY (the 11-15 tr_M6 went on through P_mut_lib.tr_report, the
   dsl_report walk; on r2 that walk is       's D17b/DP/Tr2/Sp/P_mut_lib.tr_report, composed in the glue). r2 registers:
   copy in s5 (x21), newn in s2 (x18), kind in s3 (x19). String "  out" = r2 AddrP a_target_run_54. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_A27_W1 P_A27_W4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition P27_RA_REPORT : Z := (addr! (AddrP.f_target_run + 0x34e0)).   (** ra of [jal dsl_report] *)
Definition P27_RA_HPUT : Z := (addr! (AddrP.f_target_run + 0x34f4)).     (** ra of [jal dsl_hput] *)
Definition P_DSL_REPORT' : Z := AddrP.f_dsl_report.
Definition P_DSL_HPUT' : Z := AddrP.f_dsl_hput.
Definition P_STR_OUT : Z := AddrP.a_target_run_54.   (** "  out" *)

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VH_OFF, P_VH_END, P27_RA_NOTE, P27_RA_REPORT, P27_RA_HPUT, P27_SKIP,
                         P_DSL_REPORT', P_DSL_HPUT', P_STR_OUT in *.

(* ====================================================================== *)
(** ** M6: back from the note: dsl_report(V, "  out", 0, copy, newn) -> at dsl_report's entry *)
(* ====================================================================== *)
Lemma tr_M6_r2 : forall (Q : machine_state -> Prop) (SPF C n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_REPORT) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_STR_OUT) (Z_to_bv 64 0) (Z_to_bv 64 C)
                       (Z_to_bv 64 n) x15 x16 x17 (Z_to_bv 64 n) x19 x20 (Z_to_bv 64 C) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 P_DSL_REPORT') fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20 (Z_to_bv 64 C) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unf.
  (* auipc ; addi a1 = "  out" ; addi a0 ; li a2,0 ; mv a3,s5 ; mv a4,s2 ; jal report *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** M7: back from the report: dsl_hput(V, kind, copy, newn) -> at dsl_hput's entry *)
(* ====================================================================== *)
Lemma tr_M7_r2 : forall (Q : machine_state -> Prop) (SPF : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P27_RA_HPUT) (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) x19 x21 x18 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 P_DSL_HPUT') fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unf. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ====================================================================== *)
(** ** M8: back from hput: li s11,0 and the reload block (s11 = 0 = DSL_OK) *)
(* ====================================================================== *)
Lemma tr_M8_r2 : forall (Q : machine_state -> Prop) (SPF af rep : Z) (k : pconst) (kw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> PCONSTS m SPF k af rep -> rw_cells psegs m (SPF + 264) [C8 kw] ->
  evt psegs Q (MS (plregs SPF (pk_cfg k) (pk_cfg_len k) x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 kw (Z_to_bv 64 0) x28 x29 x30 x31)
                 F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 (SPF + 1096)) x24 (Z_to_bv 64 P_FNV_BASIS)
                       x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P27_RA_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BD KW K. unf. zstep. zstep.
  eapply tr_SKIP_r2; [exact SP0| exact SPB| exact BD| exact KW| exact K].
Qed.
