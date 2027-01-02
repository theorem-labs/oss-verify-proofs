(*                           (api r2          PLAIN, pin                     , lps         ): D17b/DP/Tr2/Sp/H_wantdefPT.v =
   the r2 port (RULING      same base name, same lemma names) of w2 D17b/DP/Sp/H_wantdefPT.v (the 11-15 machine pieces of plain
   want_def's create tail after deflateInit2_ returns), by                   with                             (every rule's count
   checked). want_def on r2 has the 11-15 offsets (                  +0x23c ra of jal deflateInit2_, +0x264 ra of jal dsl_note,
   +0x29c the hput arguments, +0x2b4 ra of jal dsl_hput, +0x50 the hn store, +0x26c the exit; the note format AddrP.a_want_def_2),
   so only the imports change: Tr2/PSpFrame, Tr2/Sp/{P_aflag, H_wantdefP, P_vnote, P_mut_lib}, and P_WD_RET_INIT from its r2
   home sites/want_def_tail_stmtO_r2.P_WD_RET_INIT_r2. No proof line changed. *)
(*                    (G2 ORIG_S, want_def family): the mover's twin with its Require of A_wantdefP_stmt mapped to my
   Orig/ A_wantdefO_stmt (the want_def statements of the inlined design; every name it reads keeps its name there but
   want_def_tail_stmtP, now want_def_tail_stmtO). By                       and orig/drafts/rules/H_wantdefP(T)           ;
   no proof line otherwise changed. *)
(*         (Part D,           ): the machine pieces of plain want_def's CREATE tail, after deflateInit2_ returns (U's
   H_wantdef.wd_after_init / wd_ok / wd_fail / wd_fin0 / wd_finN, U -> P, as H_wantinfPT for want_inf). Registers as
          's H_wantdefP: s0 = hn, s1 = the stream, s2 = V, s3 = level, s4 = wb, s5 = ml, s6 = st, s7 = rc. Offsets from the
   b021314 plain disassembly (                        ); addresses only through AddrP. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require H_wantdefP P_vnote P_mut_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_def_tail_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WD_NOTED : Z := (addr! (AddrP.f_want_def + 0x264)).   (** ra of want_def's [jal dsl_note] *)
Definition P_WD_PUT : Z := (addr! (AddrP.f_want_def + 0x2b4)).     (** ra of want_def's [jal dsl_hput] *)
Definition P_FMT_WD : Z := AddrP.a_want_def_2.                      (** "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n" *)

(** [wdP_ai]: back from deflateInit2_ (rc in a0): s7 = rc, dsl_note(V, fmt, level, wb, ml, st, rc) *)
Lemma wdP_ai : forall (Q : machine_state -> Prop) (SP vA level wb ml st0 : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WD_NOTED) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_WD) (Z_to_bv 64 level) (Z_to_bv 64 wb)
                   (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc x17 (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0) rc
                   x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 want_def_tail_stmtO_r2.P_WD_RET_INIT_r2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, want_def_tail_stmtO_r2.P_WD_RET_INIT_r2, P_vnote.P_DSL_NOTE, P_FMT_WD in *.
  (* mv s7,a0 ; auipc a0 ; add a1,a0,fmt ; mv a0,s2 ; mv a2,s3 ; mv a3,s4 ; mv a4,s5 ; mv a5,s6 ; mv a6,s7 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** [wdP_noted_ok]: back from the note, rc = 0: s3 = wb + 64, dsl_hput(V, K_DEF, s, s3) *)
Lemma wdP_noted_ok : forall (Q : machine_state -> Prop) (SP vA wb pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WD_PUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 vA) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64))
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 (wb + 64)) (Z_to_bv 64 wb) x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_mut_lib.P_DSL_HPUT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) x19 (Z_to_bv 64 wb) x21 x22 (Z_to_bv 64 0) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WD_NOTED, P_WD_PUT, P_mut_lib.P_DSL_HPUT in *.
  (* beqz s7 (taken) -> +0x29c: add s3,s4,64 ; li a1,3 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal dsl_hput *)
  zstep. br_t B0. try clear B0. do 6 zstep.
  exact K.
Qed.

(** [wdP_noted_fail]: back from the note, rc <> 0: s1 = 0, then the common exit *)
Lemma wdP_noted_fail : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantdefP.P_WD_EXIT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 rc x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_WD_NOTED, H_wantdefP.P_WD_EXIT in *.
  (* beqz s7 (not taken) ; li s1,0 ; -> +0x26c *)
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

(** [wdP_put0]: back from dsl_hput, hn = NULL: bnez s0 (not taken) ; j +0x26c *)
Lemma wdP_put0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantdefP.P_WD_EXIT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WD_PUT, H_wantdefP.P_WD_EXIT in *.
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

(** [wdP_putN]: back from dsl_hput, hn a caller cell: bnez s0 (taken) -> +0x50 ( *hn = s3 ) *)
Lemma wdP_putN : forall (Q : machine_state -> Prop) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= hn < 2^64 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantdefP.P_WD_STORE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WD_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HN K. unfold P_WD_PUT, H_wantdefP.P_WD_STORE in *.
  zstep. br_t B0. try clear B0. exact K.
Qed.
