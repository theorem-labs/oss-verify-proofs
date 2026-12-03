(*                          (api r2          UBSAN, pin                     , lps         ): D17b/DU/Tr2/Sp/H_wantdefPT.v = the
   r2 UBSan twin (            same base name, same lemma names) of               's plain                              (the
   11-15 machine pieces of want_def's create tail after deflateInit2_ returns; w2 D17b/DP/Sp/H_wantdefPT.v, U's
   H_wantdef.wd_after_init / wd_ok / wd_fail / wd_fin0 / wd_finN). The r2 UBSan want_def (                                ):
   registers s0 = hn, s1 = the stream, s2 = V, s3 = wb, s4 = level (plain: s3 = level, s4 = wb), s5 = ml, s6 = st, s7 = rc;
     want_def+0x190  mv s7,a0 ; a1 = "want_def lvl=..." (AddrU.a_want_def_3) ; a0 = s2 ; a2 = s4 ; a3 = s3 ; a4 = s5 ; a5 = s6 ;
                     a6 = s7 ; jal dsl_note (ra want_def+0x1b8)
     want_def+0x1b8  beqz s7 -> +0x1f0 ; li s1,0 ; (falls into the exit +0x1c0)
     want_def+0x1f0  add s3,s3,64 ; li a1,3 ; a0 = s2 ; a2 = s1 ; a3 = s3 ; jal dsl_hput (ra want_def+0x208)
     want_def+0x208  beqz s0 -> +0x1c0 ; and a0,s0,7 ; beqz a0 -> +0x58 (sd s3,0(s0) ; j +0x1c0) ; +0x214 unimp (UBSan
                     alignment guard: never reached, hn is 8-aligned)
   The exit (+0x1c0) and the shared store (+0x58) are the head's walk pieces (wdp_ret / wdp_store_ret). Symbol plus offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WD_RET_INIT_U : Z := (addr! (AddrU.f_want_def + 0x190)).  (** = sites/du/want_def_tail_stmtO_r2.P_WD_RET_INIT_r2 *)
Definition P_WD_NOTED : Z := (addr! (AddrU.f_want_def + 0x1b8)).   (** ra of want_def's [jal dsl_note] *)
Definition P_WD_PUT : Z := (addr! (AddrU.f_want_def + 0x208)).     (** ra of want_def's [jal dsl_hput] *)
Definition P_WD_EXIT_U : Z := (addr! (AddrU.f_want_def + 0x1c0)).  (** a0 := s1 ; epilogue ; ret *)
Definition P_WD_STORE_U : Z := (addr! (AddrU.f_want_def + 0x58)).  (** sd s3,0(s0) ; j exit (shared with the hget hit) *)
Definition P_FMT_WD : Z := AddrU.a_want_def_3.                      (** "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n" *)
Definition P_DSL_NOTE_U : Z := AddrU.f_dsl_note.
Definition P_DSL_HPUT_U : Z := AddrU.f_dsl_hput.

(** [wdP_ai]: back from deflateInit2_ (rc in a0): s7 = rc, dsl_note(V, fmt, level, wb, ml, st, rc) *)
Lemma wdP_ai : forall (Q : machine_state -> Prop) (SP vA level wb ml st0 : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WD_NOTED) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_WD) (Z_to_bv 64 level) (Z_to_bv 64 wb)
                   (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc x17 (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_NOTE_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 level) (Z_to_bv 64 ml) (Z_to_bv 64 st0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_RET_INIT_U) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, P_WD_RET_INIT_U, P_DSL_NOTE_U, P_FMT_WD in *.
  (* mv s7,a0 ; auipc a0 ; add a1,a0,fmt ; mv a0,s2 ; mv a2,s4 ; mv a3,s3 ; mv a4,s5 ; mv a5,s6 ; mv a6,s7 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** [wdP_noted_ok]: back from the note, rc = 0: s3 = wb + 64, dsl_hput(V, K_DEF, s, s3) *)
Lemma wdP_noted_ok : forall (Q : machine_state -> Prop) (SP vA wb pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WD_PUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 vA) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64))
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 (wb + 64)) x20 x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_DSL_HPUT_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) x20 x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, P_WD_PUT, P_DSL_HPUT_U in *.
  (* beqz s7 (taken) -> +0x1f0: add s3,s3,64 ; li a1,3 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal dsl_hput *)
  zstep. br_t B0. try clear B0. do 6 zstep.
  exact K.
Qed.

(** [wdP_noted_fail]: back from the note, rc <> 0: s1 = 0, then the common exit *)
Lemma wdP_noted_fail : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_EXIT_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_WD_NOTED, P_WD_EXIT_U in *.
  (* beqz s7 (not taken) ; li s1,0 ; (the exit follows) *)
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

(** [wdP_put0]: back from dsl_hput, hn = NULL: beqz s0 (taken) -> the exit *)
Lemma wdP_put0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_EXIT_U) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WD_PUT, P_WD_EXIT_U in *.
  zstep. br_t B0. try clear B0. exact K.
Qed.

(** [wdP_putN]: back from dsl_hput, hn a caller cell (8-aligned): beqz s0 (not taken) ; and a0,s0,7 ; beqz a0 (taken) -> +0x58 *)
Lemma wdP_putN : forall (Q : machine_state -> Prop) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= hn < 2^64 -> hn mod 8 = 0 ->
  (forall y10 : word,
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_WD_STORE_U) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HN A8 K. unfold P_WD_PUT, P_WD_STORE_U in *.
  zstep. br_f B0. try clear B0.
  zstep. rewrite (land7_mod8 hn) by lia.
  zstep. br_t B1. try clear B1. apply K.
Qed.
