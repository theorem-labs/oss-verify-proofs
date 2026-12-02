(*                           (api r2          UBSAN, pin                     , lps         ): D17b/DU/Tr2/Sp/H_wantinfPT.v = the
   r2 UBSan twin (            same base name, same lemma names) of the 11-15 w2                          (the machine pieces of
   want_inf's create tail after inflateInit2_ returns: wiP_ai l.32, wiP_noted_ok l.56, wiP_noted_fail l.73, wiP_put0 l.89,
   wiP_putN l.103), for the proof of du/want_inf_tail_stmtO_r2 (                           ). Shape as              's DU
   H_wantdefPT. The r2 UBSan want_inf (          dis/want_inf_u.dis): registers s0 = hn, s1 = the stream, s2 = V, s3 = wb,
   s4 = rc;
     want_inf+0xf4   mv s4,a0 ; a1 = "want_inf wb=%d rc=%d\n" (AddrU.a_want_inf_2) ; a0 = s2 ; a2 = s3 ; a3 = s4 ;
                     jal dsl_note (ra want_inf+0x110)
     want_inf+0x110  beqz s4 -> +0x13c ; li s1,0 ; (falls into the exit +0x118)
     want_inf+0x13c  add s3,s3,64 ; li a1,4 ; a0 = s2 ; a2 = s1 ; a3 = s3 ; jal dsl_hput (ra want_inf+0x154)
     want_inf+0x154  beqz s0 -> +0x118 ; and a0,s0,7 ; beqz a0 -> +0x4c (sd s3,0(s0) ; j +0x118) ; +0x160 unimp (UBSan
                     alignment guard: never reached, hn is 8-aligned)
   The exit (+0x118) and the shared store (+0x4c) are the head's walk pieces (         ). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f, land7_mod8 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WI_RET_INIT_U : Z := (addr! (AddrU.f_want_inf + 0xf4)).  (** = sites/du/want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2 *)
Definition P_WI_NOTED : Z := (addr! (AddrU.f_want_inf + 0x110)).   (** ra of want_inf's [jal dsl_note] *)
Definition P_WI_PUT : Z := (addr! (AddrU.f_want_inf + 0x154)).     (** ra of want_inf's [jal dsl_hput] *)
Definition P_WI_EXIT_U : Z := (addr! (AddrU.f_want_inf + 0x118)).  (** a0 := s1 ; epilogue ; ret *)
Definition P_WI_STORE_U : Z := (addr! (AddrU.f_want_inf + 0x4c)).  (** sd s3,0(s0) ; j exit (shared with the hget hit) *)
Definition P_FMT_WI : Z := AddrU.a_want_inf_2.                      (** "want_inf wb=%d rc=%d\n" *)
Definition P_DSL_NOTE_U : Z := AddrU.f_dsl_note.
Definition P_DSL_HPUT_U : Z := AddrU.f_dsl_hput.

(** [wiP_ai]: back from inflateInit2_ (a0 = rc): s4 = rc, then the note "want_inf wb=%d rc=%d\n"(wb, rc) *)
Lemma wiP_ai : forall (Q : machine_state -> Prop) (SP vA wb : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WI_NOTED) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_WI) (Z_to_bv 64 wb) rc
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 wb) rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_NOTE_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_RET_INIT_U) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WI_NOTED, P_WI_RET_INIT_U, P_DSL_NOTE_U, P_FMT_WI in *.
  (* mv s4,a0 ; auipc a0 ; add a1,a0,fmt ; mv a0,s2 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(** [wiP_noted_ok]: back from the note, rc = 0: dsl_hput(V, K_INF = 4, s, wb + 64) *)
Lemma wiP_noted_ok : forall (Q : machine_state -> Prop) (SP vA wb pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WI_PUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 vA) (Z_to_bv 64 4) (Z_to_bv 64 pv)
                   (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 (wb + 64)) (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27
                   x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_HPUT_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WI_NOTED, P_WI_PUT, P_DSL_HPUT_U in *.
  (* beqz s4 (taken) -> +0x13c: add s3,s3,64 ; li a1,4 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal dsl_hput *)
  zstep. br_t B0. try clear B0. do 6 zstep.
  exact K.
Qed.

(** [wiP_noted_fail]: back from the note, rc <> 0: s1 = 0, then the common exit *)
Lemma wiP_noted_fail : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_EXIT_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_WI_NOTED, P_WI_EXIT_U in *.
  (* beqz s4 (not taken) ; li s1,0 ; (the exit follows) *)
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

(** [wiP_put0]: back from dsl_hput, hn = NULL: beqz s0 (taken) -> the exit *)
Lemma wiP_put0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_EXIT_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WI_PUT, P_WI_EXIT_U in *.
  zstep. br_t B0. try clear B0. exact K.
Qed.

(** [wiP_putN]: back from dsl_hput, hn a caller cell (8-aligned): beqz s0 (not taken) ; and a0,s0,7 ; beqz a0 (taken) -> +0x4c *)
Lemma wiP_putN : forall (Q : machine_state -> Prop) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= hn < 2^64 -> hn mod 8 = 0 ->
  (forall y10 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_WI_STORE_U) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HN A8 K. unfold P_WI_PUT, P_WI_STORE_U in *.
  zstep. br_f B0. try clear B0.
  zstep. rewrite (land7_mod8 hn) by lia.
  zstep. br_t B1. try clear B1. apply K.
Qed.
