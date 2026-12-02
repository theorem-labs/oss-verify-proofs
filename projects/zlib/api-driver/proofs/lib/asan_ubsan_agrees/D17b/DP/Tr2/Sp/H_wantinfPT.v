(*                      (api r2          PLAIN, pin            , lps         ): D17b/DP/Tr2/Sp/H_wantinfPT.v = the r2 port
   (RULING      same base name, same lemma names) of w2 D17b/DP/Sp/H_wantinfPT.v (the 11-15 machine pieces of plain want_inf's
   create tail after inflateInit2_ returns), by                     with                             (every rule's count
   checked). want_inf on r2 has the 11-15 offsets (                  +0x120 ra of jal inflateInit2_, +0x13c ra of jal
   dsl_note, +0x168 the hput arguments, +0x180 ra of jal dsl_hput, +0x44 the hn store, +0x144 the exit; the note format
   AddrP.a_want_inf_3), so only the imports change: Tr2/PSpFrame, Tr2/Sp/{P_u16_u64, P_aflag, H_wantinfP, P_vnote, P_mut_lib},
   and P_WI_RET_INIT from its r2 home sites/want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2. No proof line changed. *)
(*         (Part D,           ): the machine pieces of plain want_inf's CREATE tail, after inflateInit2_ returns (U_tr_W's
   tr_W3 / tr_W4ok / tr_W4fail / tr_W5 / A_wantinfT.tr_W5N, U -> P). Registers as H_wantinfP: s0 = hn, s1 = the stream,
   s2 = V, s3 = wb, s4 = rc. Offsets from the b021314 plain disassembly; addresses only through AddrP. *)
(* unit-d            (G2 ORIG_S, the want_inf site family): Orig/ edition r1 of the mover's twin (        ): ONE change, the
   statement text it names: A_wantinfP_stmt -> A_wantinfO_stmt (r1 a7d52b64, same P_WI_RET_INIT body). Frame-generic
   (SP, vA are arguments). NOT COMPILED. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require H_wantinfP P_vnote P_mut_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require want_inf_tail_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WI_NOTED : Z := (addr! (AddrP.f_want_inf + 0x13c)).   (** ra of want_inf's [jal dsl_note] *)
Definition P_WI_PUT : Z := (addr! (AddrP.f_want_inf + 0x180)).     (** ra of want_inf's [jal dsl_hput] *)
Definition P_FMT_WI : Z := AddrP.a_want_inf_3.                      (** "want_inf wb=%d rc=%d\n" *)

(** [wiP_ai]: back from inflateInit2_ (rc in a0): s4 = rc, dsl_note(V, fmt, wb, rc) *)
Lemma wiP_ai : forall (Q : machine_state -> Prop) (SP vA wb : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WI_NOTED) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 P_FMT_WI) (Z_to_bv 64 wb) rc
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 wb) rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_vnote.P_DSL_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rc x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WI_NOTED, want_inf_tail_stmtO_r2.P_WI_RET_INIT_r2, P_vnote.P_DSL_NOTE, P_FMT_WI in *.
  (* mv s4,a0 ; auipc a0 ; add a1,a0,fmt ; mv a0,s2 ; mv a2,s3 ; mv a3,s4 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(** [addw s3,s3,64] as the stepper renders it, for want_inf's windowBits range *)
Lemma addw64P : forall wb, -64 <= wb < 2^31 - 64 -> bv_swrap 32 (Z.land wb 18446744073709551615 + 64) = wb + 64.
Proof.
  intros wb H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

(** [wiP_noted_ok]: back from the note, rc = 0: s3 = wb + 64 (addw), dsl_hput(V, K_INF, s, s3) *)
Lemma wiP_noted_ok : forall (Q : machine_state -> Prop) (SP vA wb pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -64 <= wb < 2^31 - 64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_WI_PUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 vA) (Z_to_bv 64 4) (Z_to_bv 64 pv) (Z_to_bv 64 (wb + 64))
                   x14 x15 x16 x17 (Z_to_bv 64 vA) (Z_to_bv 64 (wb + 64)) (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_mut_lib.P_DSL_HPUT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 vA) (Z_to_bv 64 wb) (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros WB K. unfold P_WI_NOTED, P_WI_PUT, P_mut_lib.P_DSL_HPUT in *.
  (* beqz s4 (taken) -> +0x168: addw s3,s3,64 ; li a1,4 ; mv a0,s2 ; mv a2,s1 ; mv a3,s3 ; jal dsl_hput *)
  zstep. br_t B0. try clear B0. do 6 zstep.
  rewrite (addw64P wb WB). exact K.
Qed.

(** [wiP_noted_fail]: back from the note, rc <> 0: s1 = 0, then the common exit *)
Lemma wiP_noted_fail : forall (Q : machine_state -> Prop) (SP : Z) (rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bv_unsigned rc <> 0 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantinfP.P_WI_EXIT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_NOTED) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_WI_NOTED, H_wantinfP.P_WI_EXIT in *.
  (* beqz s4 (not taken) ; li s1,0 ; -> +0x144 *)
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

(** [wiP_put0]: back from dsl_hput, hn = NULL: bnez s0 (not taken) ; j +0x144 *)
Lemma wiP_put0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantinfP.P_WI_EXIT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_WI_PUT, H_wantinfP.P_WI_EXIT in *.
  zstep. br_f B0. try clear B0. zstep. exact K.
Qed.

(** [wiP_putN]: back from dsl_hput, hn a caller cell: bnez s0 (taken) -> +0x44 ( *hn = s3 ) *)
Lemma wiP_putN : forall (Q : machine_state -> Prop) (hn : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  1 <= hn < 2^64 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 H_wantinfP.P_WI_STORE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_WI_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HN K. unfold P_WI_PUT, H_wantinfP.P_WI_STORE in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. br_t B0. try clear B0. exact K.
Qed.
