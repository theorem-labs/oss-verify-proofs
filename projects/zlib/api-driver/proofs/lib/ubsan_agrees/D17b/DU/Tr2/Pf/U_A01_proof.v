(*                       SEGMENT U_A01 = UBSan arm 1 (OP_COMPRESS) of target_run, r2 UBSan build (api         ,            
   ubsan         , lps         ; built from zero against                         alone).
   TOP: Theorem U_A01_proof : U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp (the fixed statement
   D17b/DU/Tr2/Seg/U_A01.v: arm_stmtPxB .. 1), in Section U_A01_top (PART D).
   PARTS, in build order (each with its own import block):
   A. the machine walk (target_run+0xdc8 .. +0x23d8, cut at every call; the generic tail +0x2944 .. +0x29a0);
   B. the call chains u1_head / u1_mid (Section Chain: dsl_flag_spec_r2, compressBound_seg_r2);
   C. the core compress_U : arm_stmtP .. 1 (the D-side of the 11-15 route w2 D17b/DP/Sp/P_compressO.v), its two library-call
      branches as the lemmas u1_c2_br (compress2) / u1_c1_br (compress) (     step 4,                 );
   D. the budget lift (   ) U_A01_of_core and the TOP.
   HYPOTHESES of the TOP (Section U_A01_top; 11-15 sources): LR_FRAME LR_FRAME_S LR_VM (pkg D17b/DU/Sp/A1.v:63-79, the r2
   arm_machP fields lr_frame / lr_frame_s / lr_vm,    ); ZC : zc_libDU (A1.v:81; sites/du/zc_libDP_r2); KEEP (A1.v:83;
   sites/du/keep_siteO_stmt_r2); STAGE (A_stageO.stage_siteP_stmt; sites/du/stage_siteP_stmt_r2); TW : towrite_stmt (A1.v:85,
      ); Z1 : zstepD 1 = ZArmsGen.op_compress .. (A1.v:87; R4); BK1 BKK1 (   ); the R3 sites note_siteG_r2 (A_noteGO.note_siteG),
   report_siteGP_r2 (A_reportGO.report_siteGP), dsl_flag_spec_r2 (H_flag.dsl_flag_spec), compressBound_seg_r2
   (U_zmisc.compressBound_seg), tail_generic_r2 and acct_from_tailK_r2 (P_tails.tail_generic, P_infO_lib.acct_from_tailK).
   Section laws the TOP does not use (LR_BYTES LR_KINDS LR_HP_NONE) drop out at End Section. *)

(* ===================================== PART A: the machine walk ===================================== *)
(*                       the MACHINE WALK of ARM 1 (OP_COMPRESS) of target_run on the r2 UBSan pin (api         ,
               ubsan         , lps         ), dsl_step INLINED: entry target_run+0xdc8 (P_ARM_ENTRY 1), exit
   target_run+0x29a0 (P_ARM_EXIT) through the shared accounting tail target_run+0x2944 (P_ACCT). The arm's own
   instructions only, cut at every call (stage_bytes, compressBound, dsl_flag x2, dsl_u8 x3, compress / compress2,
   dsl_note x2, dsl_report, keep); each callee is applied by the arm's top proof from its contract.
   THE ROUTE: the 11-15 plain arm-1 head (w2 D17b/DP/Sp/P_compressO_head.v, oc1_s0 .. oc1_s5k) and tail
   (D17b/DP/Sp/P_tails.v, tail_generic), the same steps with the r2 UBSan offsets, frame (D17b/DU/Tr2/PSpFrame: V at
   SPF+504, statics in s8, rc in s10, op index in s5, the dlen word at SPF+264) and the out-of-line dsl_flag / dsl_u8
   calls of the UBSan build (11-15 UBSan arm 1: D17b/DU/Sp/A1_head, A1_mid statements).
   Symbol plus offset only. Every lemma is closed by Qed; nothing is assumed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Cells Step MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U1_ENTRY : Z := (addr! (AddrU.f_target_run + 0xdc8)).       (** = P_ARM_ENTRY 1 *)
Definition U1_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0xdf4)).   (** ra of the jal stage_bytes *)
Definition U1_RET_CB : Z := (addr! (AddrU.f_target_run + 0xdfc)).      (** ra of the jal compressBound *)
Definition U1_RET_F1 : Z := (addr! (AddrU.f_target_run + 0xe08)).      (** ra of the first jal dsl_flag *)
Definition U1_U16 : Z := (addr! (AddrU.f_target_run + 0x2294)).        (** dsl_bounded(SC_OUT) inlined: two dsl_u8 *)
Definition U1_RET_LO : Z := (addr! (AddrU.f_target_run + 0x229c)).     (** ra of the low byte's jal dsl_u8 *)
Definition U1_RET_HI : Z := (addr! (AddrU.f_target_run + 0x22a8)).     (** ra of the high byte's jal dsl_u8 *)
Definition U1_MID : Z := (addr! (AddrU.f_target_run + 0x22d8)).        (** `sd s1,264(sp)`: dlen in s1 *)
Definition U1_RET_CH : Z := (addr! (AddrU.f_target_run + 0x22e4)).     (** ra of dsl_choice(11)'s jal dsl_u8 *)
Definition U1_RET_F2 : Z := (addr! (AddrU.f_target_run + 0x22f0)).     (** ra of the second jal dsl_flag *)
Definition U1_RET_C2 : Z := (addr! (AddrU.f_target_run + 0x2344)).     (** ra of the jal compress2 *)
Definition U1_RET_C : Z := (addr! (AddrU.f_target_run + 0x2360)).      (** ra of the jal compress *)
Definition U1_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2380)).   (** ra of the first jal dsl_note *)
Definition U1_RET_REP : Z := (addr! (AddrU.f_target_run + 0x23a8)).    (** ra of the jal dsl_report *)
Definition U1_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x23bc)).   (** ra of the jal keep = `j + 0x23d8` *)
Definition U1_RET_NOTE2 : Z := (addr! (AddrU.f_target_run + 0x23d8)).  (** ra of the second jal dsl_note = the snez *)
Definition U1_FMT : Z := AddrU.a_target_run_69.                         (** "compress lvl=%d in=%lu\n" *)
Definition U1_FMT2 : Z := AddrU.a_target_run_70.                        (** "  rc=%d dlen=%lu\n" *)
Definition U1_OUT : Z := AddrU.a_target_run_20.                         (** "  out" *)

Lemma U1_ENTRY_arm : U1_ENTRY = P_ARM_ENTRY 1.
Proof. vm_compute. reflexivity. Qed.

(**      a small pure lemma with no built r2 twin, proved here under its 11-15 name
    (11-15                                               , text unchanged) *)
Lemma land64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r R NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. exact NZ.
Qed.

Lemma mod64_nz2 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> r mod 18446744073709551616 <> 0.
Proof.
  intros r R NZ. pose proof (land64_nz2 r R NZ) as L. change 18446744073709551615 with (Z.ones 64) in L.
  rewrite Z.land_ones in L by lia. exact L.
Qed.

Lemma snez64 : forall r, -2^63 <= r < 2^63 ->
  Z.b2z (0 <? r mod 18446744073709551616) = (if r =? 0 then 0 else 1) /\
  Z.b2z (0 <? Z.land r 18446744073709551615) = (if r =? 0 then 0 else 1).
Proof.
  intros r R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec r 0) as [->|NE]; [split; reflexivity|].
  pose proof (mod64_nz2 r R NE) as L.
  pose proof (Z.mod_pos_bound r 18446744073709551616 ltac:(lia)).
  replace (0 <? r mod 18446744073709551616) with true by (symmetry; apply Z.ltb_lt; lia). split; reflexivity.
Qed.

(** the two pure answers the inlined arithmetic computes *)
Definition cbound16 (cb : Z) : Z := if 16384 <? cb then 16384 else cb.
Definition lvl11 (b : Z) : Z := b mod 11 - 1.

(* ===================================================================== *)
(** ** + 0x0dc8: the two NULL tests, stage_bytes(V, sc_in, 8192, K_RAW)  *)
(* ===================================================================== *)
Lemma u1_s0 : forall (Q : machine_state -> Prop) (SP sin sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* sc_in = NULL: skip *)
  (sin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_out = NULL: skip *)
  (sin <> 0 -> sout = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 sout) (Z_to_bv 64 sin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (sin <> 0 -> sout <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI SI SO K0 K1 KC.
  unfold U1_ENTRY, U1_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a1,8(s8) ; li s10,2 ; bnez a1 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec sin 0) as [Z0|NZ0].
  - subst sin. br_f B0. try clear B0. (* j + 0x2944 *) zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a0,16(s8) ; bnez a0 *)
    zstep. zstep.
    destruct (Z.eq_dec sout 0) as [Z1|NZ1].
    + subst sout. br_f B1. try clear B1. (* j + 0x2944 *) zstep. exact (K1 NZ0 eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,504 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC NZ0 NZ1).
Qed.

(* ===================================================================== *)
(** ** + 0x0df4: back from stage_bytes: s0 = n ; jal compressBound(n)     *)
(* ===================================================================== *)
Lemma u1_s1 : forall (Q : machine_state -> Prop) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_CB) x2 x3 x4 x5 x6 x7 n x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_compressBound) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 n x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_STAGE, U1_RET_CB in *.
  (* mv s0,a0 ; jal compressBound *)
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x0dfc: back from compressBound: s1 = bound ; jal dsl_flag(V)    *)
(* ===================================================================== *)
Lemma u1_s2 : forall (Q : machine_state -> Prop) (SP : Z) (cb : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_F1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 cb (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 cb x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_CB) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_CB, U1_RET_F1 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x0e08: the first flag: the bound (capped) or the bounded u16     *)
(* ===================================================================== *)
Lemma u1_s3 : forall (Q : machine_state -> Prop) (SP f cb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  (f = 0 \/ f = 1) -> 0 <= cb < 2^63 ->
  (* flag set: dlen = min(bound, SC_OUT) in s1, at + 0x22d8 *)
  (f = 1 -> forall (z10 : word),
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (cbound16 cb)) z10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs))) ->
  (* flag clear: dsl_bounded(SC_OUT) inlined: the low byte's dsl_u8(V) *)
  (f = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_LO) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 cb) (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 cb) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_F1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros FR CBR K1 K0. unfold U1_RET_F1, U1_MID, U1_RET_LO in *.
  (* bnez a0 *)
  zstep.
  destruct FR as [-> | ->].
  - (* flag clear: j + 0x2294 ; add a0,sp,504 ; jal dsl_u8 *)
    br_f B0. try clear B0. zstep. zstep. zstep. exact (K0 eq_refl).
  - br_t B0. try clear B0.
    (* + 0xe10: lui a0,0x4 ; bgeu s1,a0 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases cb 16384) as [CL|CL].
    + br_f B1. try clear B1. (* j + 0x22d8 *) zstep.
      replace (Z_to_bv 64 cb) with (Z_to_bv 64 (cbound16 cb))
        by (unfold cbound16; destruct (Z.ltb_spec 16384 cb); [exfalso; lia| reflexivity]).
      exact (K1 eq_refl _).
    + br_t B1. try clear B1. (* + 0xe1c: lui s1,0x4 ; j + 0x22d8 *) zstep. zstep.
      replace (Z_to_bv 64 16384) with (Z_to_bv 64 (cbound16 cb))
        by (unfold cbound16; destruct (Z.ltb_spec 16384 cb); [reflexivity| f_equal; lia]).
      exact (K1 eq_refl _).
Qed.

(* ===================================================================== *)
(** ** + 0x229c: back from the low byte: s1 = it ; the high byte's dsl_u8 *)
(* ===================================================================== *)
Lemma u1_s4 : forall (Q : machine_state -> Prop) (SP : Z) (b1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_HI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 b1 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 b1 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_LO) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_LO, U1_RET_HI in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x22a8: the u16 (lo | hi << 8) mod 16385 (the 65533 reciprocal) *)
(* ===================================================================== *)
(** clang's reciprocal for x mod 16385 on [0, 65536): q = (65533 x) >> 30 *)
Lemma u16mod_core : forall X, 0 <= X < 65536 ->
  0 <= X * 65533 / 1073741824 <= 3
  /\ Z.lor (X * 65533 / 1073741824 * 16384) (X * 65533 / 1073741824) = X * 65533 / 1073741824 * 16385
  /\ X - X * 65533 / 1073741824 * 16385 = X mod 16385
  /\ 0 <= X - X * 65533 / 1073741824 * 16385 < 16385.
Proof.
  intros X XR.
  pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as DM.
  pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as MB.
  set (q := X * 65533 / 1073741824) in *.
  assert (QR : 0 <= q <= 3) by lia.
  assert (QX : q * 16385 <= X < q * 16385 + 16385).
  { assert (q = 0 \/ q = 1 \/ q = 2 \/ q = 3) as [E|[E|[E|E]]] by lia; rewrite E in DM |- *; lia. }
  assert (XD : X / 16385 = q).
  { symmetry. apply (Z.div_unique X 16385 q (X - q * 16385)); lia. }
  split; [exact QR|]. split.
  { assert (q = 0 \/ q = 1 \/ q = 2 \/ q = 3) as [E|[E|[E|E]]] by lia; rewrite E; reflexivity. }
  split; [| lia].
  rewrite Z.mod_eq by lia. rewrite XD. lia.
Qed.

Lemma bv_wrap32_small : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof. intros z H. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). apply Z.mod_small. exact H. Qed.

(** the register s1 at + 0x22d8 as zstep leaves it, rewritten step by step (each sentence small) *)
Ltac u16mod_solve x y :=
  let Y8 := fresh "Y8" in let XR := fresh "XR" in let QR := fresh "QR" in let LQ := fresh "LQ" in
  let QX := fresh "QX" in let QB := fresh "QB" in let X := fresh "X" in let q := fresh "q" in
  assert (Y8 : Z.shiftl y 8 = 256 * y) by (rewrite Z.shiftl_mul_pow2 by lia; lia);
  rewrite Y8;
  rewrite (swrap32_id (256 * y)) by lia;
  rewrite (Z.mod_small (256 * y) 18446744073709551616) by lia;
  replace (Z.lor (256 * y) x) with (x + 256 * y)
    by (rewrite Z.lor_comm, <- (lor_shiftl8_add x y) by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia);
  assert (XR : 0 <= x + 256 * y < 65536) by lia;
  pose proof (u16mod_core (x + 256 * y) XR) as (QR & LQ & QX & QB);
  set (X := x + 256 * y) in *;
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia;
  rewrite (bv_wrap32_small (X * 65533)) by lia;
  rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 30) with 1073741824;
  set (q := X * 65533 / 1073741824) in *;
  rewrite (swrap32_id q) by lia; rewrite (Z.mod_small q 18446744073709551616) by lia;
  rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 14) with 16384;
  rewrite (Z.mod_small (q * 16384) 18446744073709551616) by lia;
  rewrite LQ;
  rewrite (swrap32_id (X - q * 16385)) by lia;
  rewrite (Z.mod_small (X - q * 16385) 18446744073709551616) by lia;
  rewrite (Z.mod_small (X - q * 16385) 65536) by lia;
  exact QX.

Lemma u1_s5 : forall (Q : machine_state -> Prop) (b1 b2 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= b1 < 256 -> 0 <= b2 < 256 ->
  (forall (z10 z11 z12 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 ((b1 + 256 * b2) mod 16385)) z10 z11 z12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 b1) (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_HI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros R1 R2 K. unfold U1_RET_HI, U1_MID in *.
  (* sllw ; lui ; or ; addw ; mul ; srlw ; srl ; sll ; or ; subw ; sll ; srl *)
  do 6 zstep. do 6 zstep.
  (* the register s1 holds a closed function of the two bytes: shown equal to the u16 mod 16385 SYMBOLICALLY (     no
     sentence over 2 s): X = lo | hi << 8; q = (65533 X) >> 30 is 0..3 and equals X / 16385 on [0, 65536);
     (q << 14) | q = 16385 q; s1 = zext16 (X - 16385 q) *)
  lazymatch goal with
  | |- context [Z_to_bv 64 (?e mod 65536)] =>
      let fe := eval pattern b1, b2 in e in
      lazymatch fe with
      | ?g _ _ =>
          let E := fresh "E" in
          assert (E : forall x y, 0 <= x < 256 -> 0 <= y < 256 -> g x y mod 65536 = (x + 256 * y) mod 16385);
          [ intros x y Hx Hy; cbv beta; u16mod_solve x y
          | rewrite (E b1 b2 R1 R2); clear E ]
      end
  end.
  exact (K _ _ _).
Qed.

(* ===================================================================== *)
(** ** + 0x22d8: dlen stored at SPF+264 ; dsl_choice(11)'s dsl_u8(V)      *)
(* ===================================================================== *)
Lemma u1_s6 : forall (Q : machine_state -> Prop) (SP dl : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 dl)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_CH) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 dl) (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 dl) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DLR MI W K. unfold U1_MID, U1_RET_CH in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s1,264(sp) *)
  zstep.
  (* add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep.
  eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** + 0x22e4: back from the choice byte: s1 = it ; the second dsl_flag *)
(* ===================================================================== *)
Lemma u1_s7 : forall (Q : machine_state -> Prop) (SP : Z) (bch : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_F2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bch (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 bch x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_CH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_CH, U1_RET_F2 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x22f0: the second flag: compress2(.., level) or compress(..)     *)
(* ===================================================================== *)
Lemma u1_s8 : forall (Q : machine_state -> Prop) (SP f bch sin sout : Z) (n : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 -> mem_inv psegs m ->
  (f = 0 \/ f = 1) -> 0 <= bch < 256 ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
  (f = 1 -> forall (z9 z15 z16 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n z9
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) n (Z_to_bv 64 (lvl11 bch)) z15 z16 x17
                      (Z_to_bv 64 (lvl11 bch)) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_compress2) fc None m (seg_rom psegs))) ->
  (* flag clear: compress(sc_out, &dlen, sc_in, n) *)
  (f = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n (Z_to_bv 64 bch)
                      (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) n x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_compress) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n (Z_to_bv 64 bch) (Z_to_bv 64 f) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_F2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SIR SOR MI FR BR SI SO K1 K0.
  unfold U1_RET_F2, U1_RET_C2, U1_RET_C, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* beqz a0 *)
  zstep.
  destruct FR as [-> | ->].
  - (* + 0x234c: ld a2,8(s8) ; ld a0,16(s8) ; add a1,sp,264 ; mv a3,s0 ; jal compress *)
    br_t B0. try clear B0. zstep. zstep. zstep. zstep. zstep. exact (K0 eq_refl).
  - br_f B0. try clear B0.
    (* zext.b ; li 117 ; li 11 ; mul ; srl 8 ; subw ; sll 56 ; srl 57 ; add ; srl 3 ; mul ; ld a2 ; ld a0 ; subw s1 ;
       zext.b s2 ; add s2,-1 ; add a1,sp,264 ; mv a3,s0 ; mv a4,s2 ; jal compress2 *)
    do 20 zstep.
    (* s2 = a4 = the byte mod 11 (the mul-117 reciprocal), minus 1: checked on the 256 bytes *)
    lazymatch goal with
    | |- context [Z_to_bv 64 (Z.land ?e 255 + -1)] =>
        let fe := eval pattern bch in (Z.land e 255 + -1) in
        lazymatch fe with
        | ?g _ =>
            let E := fresh "E" in
            assert (E : g bch = lvl11 bch)
              by (pose proof (zforallb_spec 256 0 (fun x => Z.eqb (g x) (lvl11 x)) ltac:(vm_compute; reflexivity) bch
                                ltac:(change (0 + Z.of_nat 256) with 256; lia)) as E1;
                  cbv beta in E1; apply Z.eqb_eq in E1; exact E1);
            cbv beta in E; rewrite E; clear E
        end
    end.
    exact (K1 eq_refl _ _ _).
Qed.

(* ===================================================================== *)
(** ** back from the library call: the first note                         *)
(* ===================================================================== *)
(** + 0x2344: back from compress2 (a0 = rc; s2 = the level): s1 = rc ; j + 0x2368 ; the fmt ; a0 = V ; a2 = s2 ;
    a3 = n ; jal dsl_note *)
Lemma u1_s9c2 : forall (Q : machine_state -> Prop) (SP : Z) (n lvw rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 U1_FMT) lvw n x14 x15 x16 x17
                   lvw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   lvw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_C2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_C2, U1_RET_NOTE, U1_FMT in *.
  (* mv s1,a0 ; j ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** + 0x2360: back from compress (a0 = rc): s1 = rc ; s2 = -1 ; the fmt ; a0 = V ; a2 = s2 ; a3 = n ; jal dsl_note *)
Lemma u1_s9c : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n rc (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 U1_FMT) (Z_to_bv 64 (-1)) n x14 x15 x16 x17
                   (Z_to_bv 64 (-1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 n x9 rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U1_RET_C, U1_RET_NOTE, U1_FMT in *.
  (* mv s1,a0 ; li s2,-1 ; auipc ; add a1 ; add a0,sp,504 ; mv a2,s2 ; mv a3,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x2380: the rc and dlen' tests: the report, or the second note   *)
(* ===================================================================== *)
Lemma u1_s10 : forall (Q : machine_state -> Prop) (SP rcz dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (* rc <> Z_OK or dlen' > SC_OUT: the second note *)
  (~ (rcz = 0 /\ dl <= 16384) ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_NOTE2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 U1_FMT2) (Z_to_bv 64 rcz) (Z_to_bv 64 dl) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs))) ->
  (* rc = Z_OK and dlen' <= SC_OUT: the report *)
  (rcz = 0 -> dl <= 16384 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504))
                      (Z_to_bv 64 U1_OUT) (Z_to_bv 64 0) (Z_to_bv 64 sout) (Z_to_bv 64 dl) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_report) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SOR MI DLC SO KF KR.
  unfold U1_RET_NOTE, U1_RET_REP, U1_RET_NOTE2, U1_OUT, U1_FMT2, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a4,264(sp) ; bnez s1 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* lui a0,0x4 ; bltu a0,a4 *)
    zstep. zstep.
    destruct (Z.lt_ge_cases 16384 dl) as [GT|LE].
    + br_t B1. try clear B1.
      (* + 0x23c0: auipc ; add a1 ; add a0,sp,504 ; mv a2,s1 ; mv a3,a4 ; jal dsl_note *)
      do 6 zstep. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,16(s8) ; auipc a0 ; add a1,"  out" ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(first [ apply (mod64_nz2 rcz); [lia| exact RNZ| exact B0]
                           | apply (land64_nz2 rcz); [lia| exact RNZ| exact B0] ]). all: try clear B0.
    (* + 0x23c0: auipc ; add a1 ; add a0,sp,504 ; mv a2,s1 ; mv a3,a4 ; jal dsl_note *)
    do 6 zstep. apply KF. lia.
Qed.

(* ===================================================================== *)
(** ** + 0x23a8: keep(V, K_ZBUF, sc_out, dlen')                           *)
(* ===================================================================== *)
Lemma u1_s11 : forall (Q : machine_state -> Prop) (SP dl sout : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 dl)] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) (Z_to_bv 64 dl) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_keep) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_REP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SOR MI DLC SO K.
  unfold U1_RET_REP, U1_RET_KEEP, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; ld a3,264(sp) ; add a0,sp,504 ; li a1,2 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** + 0x23d8: snez s10,s1 ; j + 0x2944 (and + 0x23bc: j + 0x23d8)       *)
(* ===================================================================== *)
Lemma u1_s12 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_NOTE2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U1_RET_NOTE2, P_ACCT in *.
  (* snez s10,s1 *)
  zstep.
  pose proof (snez64 rcz ltac:(lia)) as [S1 S2]. rewrite ?S1, ?S2.
  (* j + 0x2944 *) zstep. exact K.
Qed.

Lemma u1_s12k : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U1_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U1_RET_KEEP in *.
  (* j + 0x23d8 *)
  zstep.
  eapply (u1_s12 _ rcz); [exact RC| exact K].
Qed.

(* ===================================================================== *)
(** ** + 0x2944 .. + 0x29a0: the shared accounting tail (P_tails.tail_generic's r2 UBSan twin)  *)
(* ===================================================================== *)
(** the V bytes the tail writes: n_ok .. last_rc ([V+88, V+120)) and digest ([V+160, V+168)) *)
Definition tail_fpU (SPF : Z) : list (Z * Z) := [(SPF + 592, SPF + 624); (SPF + 664, SPF + 672)].

Lemma u_tail_generic : forall (Q : machine_state -> Prop) (SPF : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (op rc : Z) (k : pconst) (af rep : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 -> vmc_wf v ->
  mv_n_ok v + 1 < 2^64 -> mv_n_liberr v + 1 < 2^64 -> mv_n_skip v + 1 < 2^64 ->
  0 <= op < 256 -> 0 <= rc <= 2 -> VAT psegs m (SPF + 504) v -> PCONSTS m SPF k af rep -> mem_inv psegs m ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SPF + 504) (acct_vmc v op rc) -> munch (tail_fpU SPF) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB WF B1 B2 B3 OB RB V PC MI K. unfold P_ACCT, P_ARM_EXIT in *.
  pose proof (munch_refl (tail_fpU SPF) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold tail_fpU in MU.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (wf_n_ok v WF) as R1. pose proof (wf_n_liberr v WF) as R2. pose proof (wf_n_skip v WF) as R3. unfold zu64 in R1, R2, R3.
  destruct PC as (PCC & PCA & PCB). unfold const_cellsB, P_BANDB_OFF, P_FNV_PRIME in PCB.
  vat_open V.
  (* ld digest ; xor op ; li 1 ; ld prime ; mul ; xor rc ; mul ; sw last_rc ; sd digest *)
  do 9 zstep.
  (* beq s10,a0 (a0 = 1) -> + 0x2980 (liberr) ; bnez s10 -> + 0x2994 (skip) ; else ok *)
  zstep. destruct (Z.eq_dec rc 1) as [E1|N1].
  { br_t Br1. clear Br1. subst rc.
    (* + 0x2980: ld a1,600(sp) ; add a1,a1,1 ; sd a1,600(sp) ; sw a0,616(sp) ; j + 0x29a0 *)
    do 5 zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold acct_vmc, acct_digest, P_FNV_PRIME. cbn [Z.eqb orb]. vat_close. rewrite ?Z_to_bv_mod64'. exact V. }
  br_f Br1. clear Br1.
  zstep. destruct (Z.eq_dec rc 0) as [E0|N0].
  { br_f Br0. clear Br0. subst rc.
    (* ld a0,592(sp) ; add a0,a0,1 ; sd a0,592(sp) ; j + 0x29a0 *)
    do 4 zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold acct_vmc, acct_digest, P_FNV_PRIME. cbn [Z.eqb orb]. vat_close. rewrite ?Z_to_bv_mod64'. exact V. }
  br_t Br0. clear Br0. assert (E2 : rc = 2) by lia. subst rc.
  (* + 0x2994: ld a0,608(sp) ; add a0,a0,1 ; sd a0,608(sp) *)
  do 3 zstep.
  eapply K; [| exact MU| exact WM| exact MI].
  unfold acct_vmc, acct_digest, P_FNV_PRIME. cbn [Z.eqb orb]. vat_close. rewrite ?Z_to_bv_mod64'. exact V.
Qed.

(* ===================================== PART B: the call chains ===================================== *)
(*                              the MACHINE CALL CHAINS of UBSan arm 1 (r2         ,             ubsan         ; built against
                           read only): the walk pieces of src/U_A01_walk.v composed with the callees' machine contracts, so
   the top (the D-side) applies one lemma per stretch, as the 11-15 plain arm 1 applies oc1_s1 / oc1_s1b
   (w2 D17b/DP/Sp/P_compressO_head.v:339, :480) and the 11-15 UBSan arm 1 its a1_head_seg / a1_mid_seg
   (pkg D17b/DU/Sp/A1_head.v:71, A1_mid.v:60).
   u1_head: target_run+0xdf4 (back from stage_bytes, a0 = n) .. target_run+0x22d8 (dlen in s1): compressBound, the first
   dsl_flag, and on a clear flag the two dsl_u8 of the inlined dsl_bounded(SC_OUT).
   Section hypotheses: the R3 sites dsl_flag_spec_r2 (sites/du/dsl_flag_spec_r2.v) and compressBound_seg_r2
   (sites/du/compressBound_seg_r2.v); dsl_u8_spec is BUILT (D17b/DU/Sp/U_u8,    ). Local pure lemmas (   ):
   land1_cases (11-15 w2 D17b/DP/Sp/P_uncompressO_head.v:195), flag_pre_next (11-15 pkg D17b/DU/Sp/H_flag.v:48, its
   statement; the 11-15 proof is replay text, so this proof is new). Every proof is closed by Qed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Cells Step MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2 compressBound_seg_r2 compressBound_seg_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(**      11-15 w2 D17b/DP/Sp/P_uncompressO_head.v:195, text unchanged *)
Lemma land1_cases : forall x, Z.land x 1 = 0 \/ Z.land x 1 = 1.
Proof.
  intros x. rewrite Z.land_ones with (n := 1) by lia. change (2 ^ 1) with 2.
  pose proof (Z.mod_pos_bound x 2 ltac:(lia)). lia.
Qed.

Lemma flag_val_cases : forall v P, flag_val v P = 0 \/ flag_val v P = 1.
Proof. intros v P. unfold flag_val. apply land1_cases. Qed.

(* flag_pre_next / flag_ok_next: from the BUILT DU twin                        (     switched to it once built) *)

(** the inlined dsl_bounded's two dsl_u8 reads ARE the u16 of D17b/DU/Sp/H_u16 (value and cursor), so the clear branch of
    u1_head meets the model's boundedD (bounded_val = u16_val mod (cap_clamp cap + 1), H_bounded) *)
Lemma set_pc_set_pc : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

Lemma u8_twice_u16 : forall v P,
  u8_val v P + 256 * u8_val (set_pc v (u8_pc v)) P = u16_val v P
  /\ set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v))) = set_pc v (u16_pc v P).
Proof.
  intros v P. rewrite set_pc_set_pc.
  rewrite (u8_val_obyte v P), (u8_pc_obyte v P), (u8_val_obyte (set_pc v _) P), (u8_pc_obyte (set_pc v _) P).
  unfold u16_val, u16_pc, u16_fun. vmcbn.
  destruct (obyte (mv_frame_end v) P (mv_pc v)) as [a pc1]. cbn [fst snd].
  destruct (obyte (mv_frame_end v) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
Qed.

Section Chain.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.

  (** + 0x0df4 .. + 0x22d8 (dlen in s1): compressBound, the first dsl_flag, and on a clear flag the two dsl_u8 *)
  Lemma u1_head : forall (Q : machine_state -> Prop) (SP lo n : Z) (v : vmc) (P : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= n < 2^20 ->
    VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P -> flag_ok v ->
    stk psegs m lo SP -> lo + 16 <= SP -> mv_prog v + mv_prog_len v <= lo ->
    (* the flag set: dlen = min(compressBound(n), SC_OUT) *)
    (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
       flag_val v P = 1 ->
       VAT psegs m' (SP + 504) (flag_vmc v P) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo SP ->
       munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (cbound16 (Deflate.compressBound_m n)))
                        z10 z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U1_MID) fc None m' (seg_rom psegs))) ->
    (* the flag clear: dlen = (lo + 256 hi) mod 16385, the two bytes at the cursor after the flag *)
    (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
       flag_val v P = 0 ->
       VAT psegs m' (SP + 504) (set_pc (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))) (u8_pc (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))))) ->
       u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> stk psegs m' lo SP ->
       munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n)
                        (Z_to_bv 64 ((u8_val (flag_vmc v P) P + 256 * u8_val (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))) P) mod 16385))
                        z10 z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U1_MID) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U1_RET_STAGE) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB NR V PB MI PRE FOK ST LOSP PLO K1 K0.
    pose proof (compressBound_small n NR) as [_ CBR].
    (* mv s0,a0 ; jal compressBound *)
    eapply u1_s1.
    eapply compressBound_seg_r2; [exact NR|]. intros y11 y12 y13.
    rewrite (MState.ret_pc_even U1_RET_CB) by (unfold U1_RET_CB; cbn; lia).
    (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
    eapply u1_s2.
    eapply evt_cut.
    { eapply dsl_flag_spec_r2; [exact V| exact PB| exact MI| exact PRE| exact FOK| exact ST| lia| lia| exact PLO]. }
    intros ms1 (w1 & w11 & w12 & w13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
    rewrite (MState.ret_pc_even U1_RET_F1) by (unfold U1_RET_F1; cbn; lia).
    pose proof (flag_pre_next _ v P PRE) as PRE1.
    eapply (u1_s3 _ SP (flag_val v P) (Deflate.compressBound_m n)); [exact (flag_val_cases v P)| lia| |].
    - intros F1 z10. eapply K1; [exact F1| exact V1| exact PB1| exact MI1| exact ST1| exact MU1| exact WM1].
    - intros F0.
      set (v1 := flag_vmc v P) in *.
      assert (PB1' : u8ro psegs m1 (mv_prog v1) P) by (subst v1; unfold flag_vmc; vmcbn; exact PB1).
      (* the low byte: dsl_u8(V) *)
      eapply evt_cut.
      { eapply dsl_u8_spec; [exact V1| exact PB1'| exact MI1| exact PRE1]. }
      intros ms2 (q11 & q12 & q13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
      rewrite (MState.ret_pc_even U1_RET_LO) by (unfold U1_RET_LO; cbn; lia).
      eapply u1_s4.
      set (v2 := set_pc v1 (u8_pc v1)) in *.
      pose proof (u8_pre_next _ v1 P PRE1) as PRE2. fold v2 in PRE2.
      assert (PB2' : u8ro psegs m2 (mv_prog v2) P) by (subst v2; vmcbn; exact PB2).
      (* the high byte: dsl_u8(V) *)
      eapply evt_cut.
      { eapply dsl_u8_spec; [exact V2| exact PB2'| exact MI2| exact PRE2]. }
      intros ms3 (r11 & r12 & r13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
      rewrite (MState.ret_pc_even U1_RET_HI) by (unfold U1_RET_HI; cbn; lia).
      eapply (u1_s5 _ (u8_val v1 P) (u8_val v2 P)); [apply u8_val_range| apply u8_val_range|].
      intros z10 z11 z12.
      assert (MU13 : munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m1 m3).
      { eapply munch_trans; eapply munch_weaken; try eassumption; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (ST3 : stk psegs m3 lo SP).
      { eapply stk_transport_disjoint; [| eapply munch_trans; [eapply munch_weaken; [| exact MU2]| exact MU3]|
          eapply wmono_trans; [exact WM2| exact WM3]|].
        - exact ST1.
        - unfold sub_fp; cbn [outside]; intros; lia.
        - cbn; lia. }
      eapply K0; [exact F0| | | exact MI3| exact ST3| | ].
      + exact V3.
      + subst v2 v1. revert PB3. unfold flag_vmc. vmcbn. exact (fun H => H).
      + eapply munch_trans; [exact MU1| exact MU13].
      + eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]].
  Qed.

  (** the footprint of the middle stretch: V's cursor and reservoir words, dsl_flag's 16 stack bytes, the dlen word *)
  Definition u1_midW (SP : Z) : list (Z * Z) :=
    [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP); (SP + 264, SP + 272)].

  (** + 0x22d8 (dlen in s1) .. the call of compress2 / compress: dlen stored, dsl_choice(11)'s dsl_u8, the second dsl_flag *)
  Lemma u1_mid : forall (Q : machine_state -> Prop) (SP lo dl sin sout : Z) (c : vmc) (P : list byte) (w0 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dl < 2^64 -> 0 <= sin < 2^64 -> 0 <= sout < 2^64 ->
    VAT psegs m (SP + 504) c -> u8ro psegs m (mv_prog c) P -> mem_inv psegs m -> u8_pre (SP + 504) c P -> flag_ok c ->
    stk psegs m lo SP -> lo + 16 <= SP -> mv_prog c + mv_prog_len c <= lo ->
    rw_cells psegs m (SP + 264) [C8 w0] ->
    rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
    (* the flag set: compress2(sc_out, &dlen, sc_in, n, level) *)
    (forall (m' : word -> option byte) (z9 z15 z16 : word),
       flag_val (set_pc c (u8_pc c)) P = 1 ->
       VAT psegs m' (SP + 504) (flag_vmc (set_pc c (u8_pc c)) P) -> u8ro psegs m' (mv_prog c) P -> mem_inv psegs m' ->
       stk psegs m' lo SP -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 dl)] ->
       rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
       munch (u1_midW SP) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 z9
                        (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) x8 (Z_to_bv 64 (lvl11 (u8_val c P))) z15 z16 x17
                        (Z_to_bv 64 (lvl11 (u8_val c P))) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrU.f_compress2) fc None m' (seg_rom psegs))) ->
    (* the flag clear: compress(sc_out, &dlen, sc_in, n) *)
    (forall (m' : word -> option byte),
       flag_val (set_pc c (u8_pc c)) P = 0 ->
       VAT psegs m' (SP + 504) (flag_vmc (set_pc c (u8_pc c)) P) -> u8ro psegs m' (mv_prog c) P -> mem_inv psegs m' ->
       stk psegs m' lo SP -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 dl)] ->
       rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
       munch (u1_midW SP) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U1_RET_C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (u8_val c P))
                        (Z_to_bv 64 sout) (Z_to_bv 64 (SP + 264)) (Z_to_bv 64 sin) x8 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrU.f_compress) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 dl) x10 x11 x12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U1_MID) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB DLR SIR SOR V PB MI PRE FOK ST LOSP PLO W0 SI SO K1 K0.
    assert (STB : PDSL_STATICS + 24 <= SP - 16) by (unfold PDSL_STATICS; cbn; lia).
    (* sd s1,264(sp) ; add a0,sp,504 ; jal dsl_u8 *)
    eapply (u1_s6 _ SP dl w0); [exact SP0| exact SPB| exact DLR| exact MI| exact W0|].
    intros m1 DL1 MU1 WM1 MI1.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (SP + 504) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. unfold VSIZE. cbn. lia. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU1|]. cbn. lia. }
    assert (ST1 : stk psegs m1 lo SP) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (SI1 : rw_cells psegs m1 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)]) by (eapply rw_cells_transport; [exact SI| exact MU1| exact WM1| cbn; lia]).
    assert (SO1 : rw_cells psegs m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]) by (eapply rw_cells_transport; [exact SO| exact MU1| exact WM1| cbn; lia]).
    (* dsl_choice(11)'s byte: dsl_u8(V) *)
    eapply evt_cut.
    { eapply dsl_u8_spec; [exact V1| exact PB1| exact MI1| exact PRE]. }
    intros ms2 (q11 & q12 & q13 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
    rewrite (MState.ret_pc_even U1_RET_CH) by (unfold U1_RET_CH; cbn; lia).
    assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    assert (DL2 : rw_cells psegs m2 (SP + 264) [C8 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact DL1| exact MU2| exact WM2| cbn; lia]).
    assert (SI2 : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)]) by (eapply rw_cells_transport; [exact SI1| exact MU2| exact WM2| cbn; lia]).
    assert (SO2 : rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]) by (eapply rw_cells_transport; [exact SO1| exact MU2| exact WM2| cbn; lia]).
    (* mv s1,a0 ; add a0,sp,504 ; jal dsl_flag *)
    eapply u1_s7.
    set (c2 := set_pc c (u8_pc c)) in *.
    pose proof (u8_pre_next _ c P PRE) as PRE2. fold c2 in PRE2.
    assert (FOK2 : flag_ok c2) by (subst c2; unfold flag_ok in *; vmcbn; exact FOK).
    assert (PB2' : u8ro psegs m2 (mv_prog c2) P) by (subst c2; vmcbn; exact PB2).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= lo) by (subst c2; vmcbn; exact PLO).
    eapply evt_cut.
    { eapply dsl_flag_spec_r2; [exact V2| exact PB2'| exact MI2| exact PRE2| exact FOK2| exact ST2| lia| lia| exact PLO2]. }
    intros ms3 (w1 & w11 & w12 & w13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3).
    rewrite (MState.ret_pc_even U1_RET_F2) by (unfold U1_RET_F2; cbn; lia).
    assert (DL3 : rw_cells psegs m3 (SP + 264) [C8 (Z_to_bv 64 dl)]) by (eapply rw_cells_transport; [exact DL2| exact MU3| exact WM3| cbn; lia]).
    assert (SI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)]) by (eapply rw_cells_transport; [exact SI2| exact MU3| exact WM3| cbn; lia]).
    assert (SO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)]) by (eapply rw_cells_transport; [exact SO2| exact MU3| exact WM3| cbn; lia]).
    assert (PB3' : u8ro psegs m3 (mv_prog c) P) by (revert PB3; subst c2; vmcbn; exact (fun H => H)).
    assert (MU03 : munch (u1_midW SP) m m3).
    { unfold u1_midW. eapply munch_trans; [eapply munch_weaken; [| exact MU1]|].
      - unfold sub_fp; cbn [outside]; intros; lia.
      - eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]];
          unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM03 : wmono psegs m m3) by (eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]).
    eapply (u1_s8 _ SP (flag_val c2 P) (u8_val c P) sin sout x8);
      [exact SP0| exact SPB| exact SIR| exact SOR| exact MI3| exact (flag_val_cases c2 P)| apply u8_val_range| exact SI3| exact SO3| |].
    - intros F1 z9 z15 z16. eapply K1; [exact F1| exact V3| exact PB3'| exact MI3| exact ST3| exact DL3| exact SI3| exact SO3| exact MU03| exact WM03].
    - intros F0. eapply K0; [exact F0| exact V3| exact PB3'| exact MI3| exact ST3| exact DL3| exact SI3| exact SO3| exact MU03| exact WM03].
  Qed.
End Chain.

(* ===================================== PART C: the core ===================================== *)
(*                       the CORE of segment U_A01 (UBSan arm 1, OP_COMPRESS): arm_stmtP .. 1 over the r2 UBSan vocabulary,
   the D-side of the 11-15 route w2 D17b/DP/Sp/P_compressO.v (Theorem compress_O, l.110-1117) over the machine walk
   (PART A) and the call chains (PART B).
   Section hypotheses: as src/U_A01_top.v (same names, same 11-15 sources) plus STAGE (sites/du/stage_siteP_stmt_r2). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs Printf_zlines12.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D A12D.   (* before DU Tr2/Sp: PA_model's flagD must win *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib PA_model PA_minvR PA_minvRS P_aflag PA_hnO PA_a26.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zc_libDP_r2 keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2
     dsl_flag_spec_r2 compressBound_seg_r2 compressBound_seg_r2_proof acct_tailK_r2 stage_consts_r2 stage_siteP_stmt_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(**      small pure monad lemmas with no built DU twin, under their 11-15 names, texts unchanged over the DU image:
    implMD_bind_cps (w2 D17b/DP/Sp/P_arm_lib.v:76), implMD_ret_bind17 / implMD_bind_assoc17 (w2 D17b/DP/Sp/P_infO_lib.v:125-136) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(**      11-15 w2 D17b/DP/Sp/A_stageO.v:61-90 (a little-endian encoding read back; a word cell determines its value),
    text unchanged *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.
Lemma rw_cells_C8_lit_eq : forall m A x y, rw_cells psegs m A [C8 (Z_to_bv 64 x)] -> rw_cells psegs m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y H1 H2 Rx Ry.
  pose proof (rw_cells_bytes_at _ _ _ _ H1) as (_ & _ & B1). pose proof (rw_cells_bytes_at _ _ _ _ H2) as (_ & _ & B2).
  cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  assert (E : le8 (Z_to_bv 64 x) = le8 (Z_to_bv 64 y)).
  { apply nth_error_ext. intros k. destruct (Nat.lt_ge_cases k 8) as [Hk|Hk].
    - rewrite <- (B1 k ltac:(rewrite length_le8; exact Hk)), <- (B2 k ltac:(rewrite length_le8; exact Hk)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 x)) k)) by (rewrite length_le8; exact Hk).
      rewrite (proj2 (nth_error_None (le8 (Z_to_bv 64 y)) k)) by (rewrite length_le8; exact Hk). reflexivity. }
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** an address the library call may write (zcX at slc = 0): the destination, the dlen word, the tick counter
    (11-15 w2 D17b/DP/Sp/P_compressO.v:72, text unchanged) *)
Ltac zcx_outC := unfold zcX, PAEF_BLOCK; intros aZ HaZ HXZ; destruct HXZ as [HXZ|[HXZ|[[HXZ0 HXZ]|HXZ]]];
  [ | | exfalso; exact (HXZ0 eq_refl) | ].

(** the size of a 16384-byte run, without cbn walking the unary nat (11-15 PA_minvRS's cs16384O,    ) *)
Lemma cs16384U : forall j, Z.of_nat (cells_size [CB 16384 j]) = 16384.
Proof. intros j. reflexivity. Qed.
Lemma cs8192U : forall j, Z.of_nat (cells_size [CB 8192 j]) = 8192.
Proof. intros j. reflexivity. Qed.
Lemma cs32768U : forall j, Z.of_nat (cells_size [CB 32768 j]) = 32768.
Proof. intros j. reflexivity. Qed.

(**      small pure pieces of 11-15 w2 D17b/DP/Sp/P_infO_lib.v (l.101, 111, 119, 139-140; DU Tr2/Sp/P_infO_lib not built),
    texts unchanged over the DU image *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_out_bytes (vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].

(** three adjacent byte runs read as one, over VARIABLE sizes (the merge kept out of the big proof: its 16384-byte cast
    cost ~80 s of Qed per branch;          's rw_cells_merge3 idea,             's note) *)
Lemma rw_cells_merge3 : forall m A (a b c : nat) (xs ys zs : list byte),
  rw_cells psegs m A [CB a xs; CB b ys; CB c zs] -> rw_cells psegs m A [CB (a + (b + c)) (xs ++ ys ++ zs)].
Proof.
  intros m A a b c xs ys zs H.
  pose proof (rw_cells_merge psegs m A [] [CB a xs; CB b ys; CB c zs] [] ltac:(cbn [app]; exact H)) as X.
  cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes app] in X.
  rewrite !app_nil_r, Nat.add_0_r in X. exact X.
Qed.

(** the split of sc_out's 16384 bytes at dl, as a closed fact (its vm_compute cast checked once, not in the big proof) *)
Lemma e16384U : forall dl, 0 <= dl <= 16384 -> sum_nat [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] = 16384%nat.
Proof. intros dl H. cbn [sum_nat]. transitivity (Z.to_nat 16384); [lia| vm_compute; reflexivity]. Qed.

(** sc_out's 16384-byte payload after the call: the output, its junk, the untouched rest (the size by an equation) *)
Lemma sc_out_merge : forall m A (out : list Z) (dl : Z) (junk rest : list byte),
  0 <= zlength out <= dl -> dl <= 16384 ->
  rw_cells psegs m A [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk; CB (Z.to_nat 16384 - Z.to_nat dl) rest] ->
  rw_cells psegs m A [CB 16384 (to_bytes out ++ junk ++ rest)].
Proof.
  intros m A out dl junk rest R1 R2 H.
  pose proof (rw_cells_merge3 _ _ _ _ _ _ _ _ H) as X.
  assert (E : (length out + (Z.to_nat (dl - zlength out) + (Z.to_nat 16384 - Z.to_nat dl)))%nat = 16384%nat).
  { transitivity (Z.to_nat 16384); [zlen; lia| vm_compute; reflexivity]. }
  rewrite E in X. exact X.
Qed.

Section U_A01_core.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis ZC : zc_libDU.
  Hypothesis KEEP : keep_siteO_stmt_r2_stmt librep hp.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (*      step 4: the compress2 (flag set) branch of compress_U as its own lemma (statement = the local context at the
     branch bullet, from a Show dump by                 ; AL AH ALO B5 G5 B5' G5' re-derived below) *)
  Lemma u1_c2_br :
      forall (F : actxP),
      forall (d : DS),
      forall (st : PState),
      forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : mem),
      forall (AOK : pactx_ok F),
      forall (c : vmc),
      forall (MI : MINVC F d st m c),
      forall (scr : list byte),
      forall (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr]),
      forall (sc2 : list byte),
      forall (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
      forall (sc3 : list byte),
      forall (SB2 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
      forall (hl : list byte),
      forall (SB3 : rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl]),
      forall (loc : list byte),
      forall (SB4 : rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc]),
      forall (DI : dinv d),
      forall (ROOM : arm_room d),
      forall (NOK : d_n_ok d < d_budget d),
      forall (NLE : d_n_liberr d < d_budget d),
      forall (NSK : d_n_skip d < d_budget d),
      forall (NB0 : d_nbits d = 0),
      forall (FRM : frm0 fc),
      forall (LA LBL : list block),
      forall (errv : word),
      forall (V : VATU m (ac_sp F + P_V_OFF) c),
      forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : vm_wf d),
      forall (BAND : PCONSTS_any F m),
      forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
      forall (SCR : scratch_ok m d LA),
      forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
      forall (LR : librep m d (pws c) LA LBL),
      forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (ps_so st)),
      let P : list byte := to_bytes (d_prog d) in
      forall (PAY : bytes_at psegs m (ac_pay F) P),
      forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
      forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
      forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
      forall (UP : stdout_ptr_cells m),
      forall (UR : prelro_cells0 m),
      forall (MEMI : mem_inv psegs m),
      forall (ST : stk psegs m (ac_lo F) (ac_sp F)),
      forall (AUX : rauxv_ok m (ac_ab F)),
      forall (A16 : ac_sp F mod 16 = 0),
      forall (CE : ATOP <= ac_lo F),
      forall (AAB : ac_sp F + 1312 <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (INB : In (ac_buf F) (ac_lb F)),
      forall (WFC : vmc_wf c),
      forall (PRE : u8_pre (ac_sp F + P_V_OFF) c P),
      forall (PPOS : 0 < ac_pay F),
      forall (PTOP : ac_pay F + zlength (d_prog d) <= ATOP),
      forall (RM1 : d_pc d <= d_fe d),
      forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
      forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
      forall (T1 : zt_in_ok (d_t d) = true),
      forall (T2 : zt_out_ok (d_t d) = true),
      forall (T3 : zt_dict_ok (d_t d) = true),
      forall (T4 : zt_win_ok (d_t d) = true),
      forall (LA0 : list block),
      forall (p1 p2 p3 p4 : bptr),
      forall (A1 A2 A3 A4 : Z),
      forall (j1 j2 j3 : list byte),
      forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
      forall (SCC : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
      forall (J1 : rw_cells psegs m (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
      forall (J2 : rw_cells psegs m (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
      forall (J3 : rw_cells psegs m (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
      forall (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)),
      forall (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)),
      forall (B1 : 0 < A1),
      forall (B2 : A1 mod 16 = 0),
      forall (B3 : 0 <= 8208),
      forall (B4 : A1 + 8208 <= ATOP),
      forall (G1 : 0 < A2),
      forall (G2 : A2 mod 16 = 0),
      forall (G3 : 0 <= 16400),
      forall (G4 : A2 + 16400 <= ATOP),
      forall (SI0 : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SO0 : rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (inb : list Z),
      forall (d3 : DS),
      forall (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (m3 : mem),
      forall (c3 : vmc),
      forall (MC3 : MINVC F d3 st m3 c3),
      forall (EH3 : mv_h c3 = mv_h c),
      forall (EA3 : mv_arena c3 = mv_arena c),
      forall (K03 : PA_model.dkeep d d3),
      forall (MF03 : mf 0 d d3),
      forall (DI3 : dinv d3),
      let n : Z := zlength inb in
      forall (ILEN : n <= 8192),
      forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (SRCB3 : bytes_at psegs m3 (A1 + 16) (to_bytes inb)),
      forall (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3),
      forall (WM3 : wmono psegs m m3),
      forall (PR03 : presP F (winVP F) m m3),
      forall (NR : 0 <= n <= 8192),
      forall (J3P : d_prog d3 = d_prog d),
      forall (J3C : d_cfg d3 = d_cfg d),
      forall (J3F : d_fe d3 = d_fe d),
      forall (J3H : d_h d3 = d_h d),
      forall (J3T : d_t d3 = d_t d),
      forall (J3A : d_arena d3 = d_arena d),
      forall (J3B : d_blocks d3 = d_blocks d),
      forall (J3S : d_sched32 d3 = d_sched32 d),
      forall (J3N : d_alloc_n d3 = d_alloc_n d),
      forall (J3OB : d_out_bytes d3 = d_out_bytes d),
      forall (J3OW : d_out_written d3 = d_out_written d),
      forall (J3DG : d_digest d3 = d_digest d),
      forall (J3TE : d_terse d3 = d_terse d),
      forall (LA3 LBL3 : list block),
      forall (errv3 : word),
      forall (V3 : VATU m3 (ac_sp F + P_V_OFF) c3),
      forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
      forall (WF3 : vm_wf d3),
      forall (BAND3 : PCONSTS_any F m3),
      forall (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3),
      forall (SCR3 : scratch_ok m3 d3 LA3),
      forall (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3),
      forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d3),
      forall (SO3 : stdout_file m3 (ps_so st)),
      forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3))),
      forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3))),
      forall (IB13 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
      forall (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
      forall (UP3 : stdout_ptr_cells m3),
      forall (UR3 : prelro_cells0 m3),
      forall (MEMI3 : mem_inv psegs m3),
      forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
      forall (AUX3 : rauxv_ok m3 (ac_ab F)),
      forall (WFC3 : vmc_wf c3),
      forall (PRE3 : u8_pre (ac_sp F + P_V_OFF) c3 (to_bytes (d_prog d3))),
      forall (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP),
      forall (F31 : mv_prog c3 = ac_pay F),
      forall (F32 : mv_prog_len c3 = zlength (d_prog d3)),
      forall (F33 : mv_pc c3 = d_pc d3),
      forall (F34 : mv_op_off c3 = d_op_off d3),
      forall (F35 : mv_frame_end c3 = d_fe d3),
      forall (F3rest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
      forall (PB3 : u8ro psegs m3 (mv_prog c3) P),
      forall (PRE3' : u8_pre (ac_sp F + 504) c3 P),
      forall (PC3 : d_pc d3 <= d_fe d3),
      forall (FOK3 : flag_ok c3),
      forall (PCLE3 : mv_pc c3 <= mv_frame_end c3),
      let h0 : list byte := firstn 8 hl in
      let h2 : list byte := firstn 232 (skipn 8 hl) in
      let w264 : Z := zjunk (firstn 8 h0) in
      forall (DLW : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2]),
      forall (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (LOC3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]),
      forall (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (T13 : zt_in_ok (d_t d3) = true),
      forall (T23 : zt_out_ok (d_t d3) = true),
      forall (T33 : zt_dict_ok (d_t d3) = true),
      forall (T43 : zt_win_ok (d_t d3) = true),
      forall (LA03 : list block),
      forall (p1' p2' p3' p4' : bptr),
      forall (A3' A4' : Z),
      forall (j1' j2' j3' : list byte),
      forall (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1']),
      forall (J23 : rw_cells psegs m3 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2']),
      forall (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]),
      forall (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]),
      forall (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3']),
      forall (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3)),
      forall (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3)),
      forall (B2' : A1 mod 16 = 0),
      forall (B1' : 0 < A1),
      forall (B3' : 0 <= 8208),
      forall (B4' : A1 + 8208 <= ATOP),
      forall (G2' : A2 mod 16 = 0),
      forall (G1' : 0 < A2),
      forall (G3' : 0 <= 16400),
      forall (G4' : A2 + 16400 <= ATOP),
      forall (D12 : A2 + 16400 <= A1 ∨ A1 + 8208 <= A2),
      forall (f1 : bool),
      forall (df1 : DS),
      forall (EF4 : flagD d3 = (f1, df1)),
      forall (KF4 : Z.b2z f1 = flag_val c3 P),
      let cf1 : vmc := flag_vmc c3 P in
      forall (RELf : vm_rel hp (ac_pay F) (ac_cfg F) df1 cf1),
      forall (WFf : vm_wf df1),
      forall (K3f : PA_model.dkeep d3 df1),
      forall (MF3f : mf 0 d3 df1),
      forall (DIf : dinv df1),
      forall (PCf : d_pc df1 <= d_fe df1),
      forall (PREf : u8_pre (ac_sp F + 504) cf1 P),
      forall (FOKf : flag_ok cf1),
      forall (dl : Z),
      forall (d4 : DS),
      forall (c4 : vmc),
      forall (m4 : mem),
      forall (z1' z10' z11' z12' z13' : word),
      forall (DLR : 0 <= dl <= 16384),
      forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
      forall (WF4 : vm_wf d4),
      forall (K34 : dkeep d3 d4),
      forall (MF34 : mf 0 d3 d4),
      forall (DI4 : dinv d4),
      forall (V4 : VATU m4 (ac_sp F + 504) c4),
      forall (PB4 : u8ro psegs m4 (mv_prog c3) P),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
      forall (MU34 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m3 m4),
      forall (WM34 : wmono psegs m3 m4),
      forall (PRE4 : u8_pre (ac_sp F + 504) c4 P),
      forall (FOK4 : flag_ok c4),
      forall (EPG4 : mv_prog c4 = mv_prog c3),
      forall (EPL4 : mv_prog_len c4 = mv_prog_len c3),
      forall (EAR4 : mv_arena c4 = mv_arena c3),
      forall (EHV4 : mv_h c4 = mv_h c3),
      forall (PC4 : d_pc d4 <= d_fe d4),
      forall (K4P : d_prog d4 = d_prog d3),
      forall (bch : Z),
      forall (d4c : DS),
      forall (EU8 : u8D d4 = (bch, d4c)),
      forall (UBV : bch = u8_val c4 P),
      let c4c : vmc := set_pc c4 (u8_pc c4) in
      forall (REL4c : vm_rel hp (ac_pay F) (ac_cfg F) d4c c4c),
      forall (WF4c : vm_wf d4c),
      forall (K44c : dkeep d4 d4c),
      forall (PS4c : prstep d4 d4c),
      let lv : N := (Z.to_N bch mod 11)%N in
      forall (BCH : 0 <= bch < 256),
      forall (ELV : -1 + Z.of_N lv = lvl11 (u8_val c4 P)),
      forall (MF44c : mf 0 d4 d4c),
      forall (DI4c : dinv d4c),
      forall (PC4c : d_pc d4c <= d_fe d4c),
      forall (K4cP : d_prog d4c = d_prog d4),
      forall (f2 : bool),
      forall (d5 : DS),
      forall (EF5 : flagD d4c = (f2, d5)),
      forall (KF5 : Z.b2z f2 = flag_val c4c P),
      let c5 : vmc := flag_vmc c4c P in
      forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
      forall (WF5 : vm_wf d5),
      forall (K4c5 : PA_model.dkeep d4c d5),
      forall (MF4c5 : mf 0 d4c d5),
      forall (DI5 : dinv d5),
      forall (K45 : dkeep d4 d5),
      forall (MF45 : mf 0 d4 d5),
      forall (DLW4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      ∀ (m' : mem) (z9 z0 z1 : word), flag_val (set_pc c4 (u8_pc c4)) P = 1 → VATU m' (ac_sp F + 504) (flag_vmc (set_pc c4 (u8_pc c4)) P) → u8ro psegs m' (mv_prog c4) P → mem_inv psegs m' → stk psegs m' (ac_lo F) (ac_sp F) → rw_cells psegs m' (ac_sp F + 264) [C8 (Z_to_bv 64 dl)] → rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] → rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] → munch (u1_midW (ac_sp F)) m4 m' → wmono psegs m4 m' → evt psegs (λ ms' : machine_state, implM psegs ((' (rc0, out, dlen') <- ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0 (λ hk : zhooks ZHooksD.zghost, if f2 then Deflate.compress2_m hk dl inb (-1 + Z.of_N lv) else Deflate.compress_m hk dl inb);; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) ++ sdecZ (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ n ++ nl);;; (if (rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString)))))) rc0 out;;; ZArmsD.keepD raw_malloc raw_free K_ZBUF out else znote ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rc0 ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ udecZ dlen' ++ nl));;; ret (ZArmsD.rc_okZ rc0)) d5) st (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 1) r.1 r.2) st' (arm_postP librep hp F 1 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 U1_RET_C2) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 n) z9 (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (ac_sp F + 264)) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 n) (Z_to_bv 64 (lvl11 (u8_val c4 P))) z0 z1 z17 (Z_to_bv 64 (lvl11 (u8_val c4 P))) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 1)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) z28 z29 z30 z31) FR (Z_to_bv 64 AddrU.f_compress2) fc None m' (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO P PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 n ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 h0 h2 w264 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 cf1 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV c4c REL4c WF4c K44c PS4c lv BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 c5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (_ & _ & ALO & _ & _ & _). unfold P_TR_FRAME, ARM_STACK_P in ALO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (_ & _ & _ & _ & B5). cbn in B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (_ & _ & _ & _ & G5). cbn in G5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (_ & _ & _ & _ & B5'). cbn in B5'.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (_ & _ & _ & _ & G5'). cbn in G5'.
          intros m5 q9 q15 q16 FV1 V5 PB5 MI5 ST5 DLW5 SIN5 SOU5 MU45 WM45.
          assert (TW0 : f2 = true) by (rewrite FV1 in KF5; destruct f2; [reflexivity| cbv [Z.b2z] in KF5; discriminate KF5]).
          subst f2. cbv beta iota. rewrite <- ELV.
          assert (LVB : -1 <= -1 + Z.of_N lv <= 9)
            by (rewrite ELV; unfold lvl11; pose proof (Z.mod_pos_bound (u8_val c4 P) 11 ltac:(lia)); lia).
          apply evt_done.
          assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
          pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
          (* the call-time facts, from m3 through the head's and the middle's footprints *)
          assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
          assert (MU35 : munch (u1_midW (ac_sp F)) m3 m5).
          { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, u1_midW. cbn [outside]. intros; lia. }
          assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
          assert (WA35 : warm (u1_midW (ac_sp F)) (ac_lo F) (ac_sp F + P_SAVES_OFF) []).
          { unfold u1_midW, P_SAVES_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
            apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
          assert (SI0' : scr_ivs LA3 []) by (intros iv []).
          pose proof (RHEAP_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35) as HP5.
          pose proof (allocinj_cells_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3) as AEF5.
          pose proof (errno_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3) as ERR5.
          pose proof (rauxv_ok_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(unfold P_SAVES_OFF; lia) AUX3) as AUX5.
          pose proof (prelro_cells0_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3) as UR5.
          assert (SRC5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
          { eapply bytes_at_transport; [exact SRCB3| exact MU35|]. unfold u1_midW. rewrite to_bytes_length. cbn. zlen.
            clear - B1 B4 CE ALO AL AH ILEN. lia. }
          assert (DST5 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
          { eapply rw_cells_transport; [exact J23| exact MU35| exact WM35|]. rewrite cs16384U. unfold u1_midW. cbn.
            clear - G1 G4 CE ALO AL AH. lia. }
          assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
          (* the destination: sc_out's first dl bytes *)
          pose proof (e16384U dl ltac:(clear - DLR; lia)) as E16384.
          pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
          cbn [mk_CB_cells app] in DSTs.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
          pose proof (vw_alloc_n _ WF5) as ALN5.
          (* ==== the library call (compress_stmtU, callee level, sp = SPF, &dlen = SPF + 264) ==== *)
          eapply implMD_bind.
          { eapply ((zc_compress2 ZC) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                      (A2 + 16) (ac_sp F + 264) (A1 + 16) dl (-1 + Z.of_N lv) inb (firstn (Z.to_nat dl) j2') errv3);
              rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
              first [ exact UR5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                    | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
            all: try (unfold ZC_STACK_U; clear - ALO; lia).
            all: try (clear - AAB AB47; lia).
            all: try (clear - A16; Z.div_mod_to_equations; lia).
            all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
            all: try (clear - LVB; lia).
            all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
            all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
            all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
            all: try (left; clear; lia).
            all: try (clear - ALO CE AL; lia).
            all: try (clear - D12 NR DLR; lia).
            all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
            all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
            all: try (clear - G4 DLR CE AL ALO AAB; lia).
            all: try (clear - B4 NR CE AL ALO AAB; lia).
            all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
            all: match goal with |- ?G => idtac "ZSIDE-LEFT:" G end. }
          cbv beta. intros [[rcv out] dlen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_post in PO.
          destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6
                          & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6 & OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & SLR).
          rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
          assert (DLR6 : 0 <= dlen' <= dl).
          { rewrite EDL6. pose proof (zlength_nonneg' out) as ZN. clear - OL ZN. zlen. lia. }
          (* ---- the D-state after the call: the tick counter only ---- *)
          pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
          destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
          assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
          assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (PC5 : d_pc d5 <= d_fe d5) by exact (mf_pcfe _ _ _ MF45).
          assert (MF6 : mf 5 d d6).
          { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
            eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                              rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
          assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4c; unfold flag_vmc; vmcbn; split; [exact EAR4| exact EHV4]).
          destruct EAR5 as [EAR5 EHV5].
          set (S2 := [(A2 + 16, A2 + 16400)]).
          assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
          { clear - ELA3. unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by lia;
            rewrite skipn_app, skipn_all2 by lia; replace (length LA03 + 1 - length LA03)%nat with 1%nat by lia; inlst. }
          assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
          assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, P_SAVES_OFF. repeat constructor; cbn; lia.
            - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
              unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. clear - X ALO; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          (* ---- the facts at m6 (the call's writes: sc_out's first dl bytes, the dlen word, the tick counter) ---- *)
          assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
          { unfold VAT in *. unfold P_V_OFF. eapply rpres_rw_cells; [exact PR6| exact V5| left; clear - ALO; lia|].
            rewrite vcells_size. unfold VSIZE. zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { assert (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
            { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| unfold u1_midW, PDSL_STATICS; cbn; clear - CE AL ALO AH; lia]. }
            eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
            cbn. zcx_outC; unfold PDSL_STATICS in *; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
          assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
          { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
            { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35|]. rewrite cs8192U. unfold u1_midW. cbn. clear - B1 B4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192U; cbn; lia]|].
            rewrite cs8192U. zcx_outC; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
          assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                             [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
          { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
            cbn [cells_size csize Nat.add]. zcx_outC; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
          assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
          { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
            assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
            { rewrite ELA3 in ND.
              replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
                with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND
                by (rewrite <- app_assoc; reflexivity).
              rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
              exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
            assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
            { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35|]. rewrite cs32768U. unfold u1_midW. cbn. clear - Y1 Y4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
            rewrite cs32768U. zcx_outC; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
          assert (SCR6 : scratch_ok m6 d6 LA3).
          { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
            exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
            split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
            split; [| exact J36].
            cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
            assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                                CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
              replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl))
                by (zlen; clear - OL OB DLR; lia).
              exact DSThi6. }
            cbn [app] in DST6'.
            (* the 16384-byte merge in a closed lemma (sc_out_merge): no 16384-sized cast in this proof term *)
            exact (sc_out_merge m6 (A2 + 16) out dl junk6 _ ltac:(clear - OL OB DLR; zlen; lia) ltac:(clear - DLR; lia) DST6'). }
          assert (BAND6 : PCONSTS_any F m6).
          { pose proof (pconsts_transport F m3 m5 (u1_midW (ac_sp F)) BAND3 MU35 WM35
                          ltac:(unfold u1_midW, P_BANDC_OFF; cbn; lia) ltac:(unfold u1_midW, P_BAND_OFF; cbn; lia)
                          ltac:(unfold u1_midW, P_BANDB_OFF; cbn; lia)) as BAND5.
            eapply (pconsts_rpresO F _ (ac_sp F) _ m5 m6 BAND5 PR6); [unfold P_BANDC_OFF; lia| | |];
              unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (MC6 : MINVC F d6 st6 m6 c5).
          { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
              first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                    | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                    | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                    | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                    | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
          (* ---- the window from m to m6: the stage (V), the head's and middle's footprints, the call ---- *)
          assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, armXW, P_S_OFF, P_V_OFF.
              repeat (apply Forall_cons; [left; cbn; intros aZ HaZ; unfold armX;
                clear - HaZ ALO; first [left; left; right; lia | left; left; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]|]).
              apply Forall_nil.
            - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
              unfold zcX, armXW, armX, S2, P_S_OFF, P_V_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. right. left. clear - X; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          assert (PR06 : presP F (W2u F) m m6).
          { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
            exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
          (* the line band's rest, the locals band, sc_out's statics cell, at m6 *)
          assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [| exact MU35| exact WM35| unfold u1_midW; cbn; lia].
            eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
          assert (LOC6 : rw_cells psegs m6 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [exact LOC3| exact MU35| exact WM35| unfold u1_midW; cbn; lia]. }
          assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
          (* ==== back from the library call: the note's arguments; the note ==== *)
          rewrite (MState.ret_pc_even U1_RET_C2) by (unfold U1_RET_C2; cbn; lia).
          apply implM_prefix'.
          eapply (u1_s9c2 _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 (-1 + Z.of_N lv)) (Z_to_bv 64 rcv) m6 FR6 fc6).
          apply evt_done.
          assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
          assert (NR64 : 0 <= n < 2^64) by (clear - NR; lia).
          assert (LVR : -2^31 <= -1 + Z.of_N lv < 2^31) by (clear - LVB; lia).
          unfold U1_FMT.
          eapply implMD_bind.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_compress_lvl _ [PA_i (-1 + Z.of_N lv); PA_lu n] AddrU.a_target_run_69 [] []).
            - exact AOK.
            - exact MC6.
            - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
            - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app]; split; [li17 LVR|]; split; [luU NR64| exact I].
            - unfold nl; apply (zline_compress (-1 + Z.of_N lv) n); [exact LVR| exact NR64].
            - vm_compute; reflexivity.
            - clear - n; line_len.
            - clear - n; line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - clear - OB6; lia.
            - exact FC6. }
          cbv beta. intros [] d7 st7 ms7 PO7.
          destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7
                           & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
          cbn [snd] in Ed7. cbn [snd] in MC7.
          (*          's speed rule: the note's returned D-state d7 stays OPAQUE (no subst); facts are rewritten through Ed7 *)
          lazymatch type of Ed7 with _ = vnote_d true ?l d6 => set (ln1 := l) in * end.
          assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - n; line_len).
          pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7). rewrite <- Ed7 in P7, F7, O7.
          assert (DI7 : dinv d7) by (rewrite Ed7; apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
          assert (MF7 : mf 6 d d7).
          { replace 6 with (5 + 1) by reflexivity. rewrite Ed7.
            eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
          assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
          rewrite (MState.ret_pc_even U1_RET_NOTE) by (unfold U1_RET_NOTE; cbn; lia).
          (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
          assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
          { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (LOC7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
          { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
            apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
          assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
          pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
          assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite O7; clear - OB6 LL1; lia).
          assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
          (* ==== + 0x2380: rc <> 0 or dlen' > 16384: the second note | else the report ==== *)
          apply implM_prefix'. unfold wz.
          eapply (u1_s10 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
            [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| exact RCR| clear - DLR'; lia| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
          * (* ===== no report: the second note "  rc=.. dlen=..", then DSL_LIBERR (rc <> 0) or DSL_OK ===== *)
            intros NRZ.
            destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
              apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
            apply evt_done.
            assert (DL64 : 0 <= dlen' < 2^64) by (clear - DLR'; lia).
            unfold U1_FMT2.
            eapply implMD_bind.
            { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ ZF_rc _ [PA_i rcv; PA_lu dlen'] AddrU.a_target_run_70 [] []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
              - vm_compute; reflexivity.
              - cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [luU DL64| exact I].
              - unfold nl; apply zline_rc_dlen; clear - RCR DL64; lia.
              - vm_compute; reflexivity.
              - clear - rcv dlen'; line_len.
              - clear - rcv dlen'; line_bytes.
              - unfold zlength; cbn [length Z.of_nat]; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : 1 <= zlength ln2 <= 239) by (subst ln2; clear - rcv dlen'; line_len).
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [clear - LL2; lia| exact OB7| exact DI7]).
            assert (MF8 : mf 7 d d8).
            { replace 7 with (6 + 1) by reflexivity. rewrite Ed8.
              eapply mf_trans; [exact MF7| apply vnote_d_mf; [clear - LL2; lia| rewrite P7, F7, E6pc, E6fe; exact PC5]| lia| lia]. }
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            (* the op-spill band [SPF+144, +152) (pscratch's third band; inside W2u, so carried by hand: no stretch writes it) *)
            assert (SC3_8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 dlen')]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 dlen') h2 DL8' SH28') as [hl8 HN8].
            pose proof (pscratch_W2u F m m8 scr sc2 AOK SB0 SB1 PR08 (ex_intro _ sc3 SC3_8) (ex_intro _ hl8 HN8) (ex_intro _ loc LOC8)) as PSCR8.
            assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR08]).
            assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d8 m m8 st8 _ (ZArmsD.rc_okZ rcv) AOK NOK NLE NSK RCB MC8 PSCR8 PRA8 DI8 AF8)
              as (WFC8 & V8' & MEMI8' & SP0' & SPB' & PRIME8 & TK).
            rewrite (MState.ret_pc_even U1_RET_NOTE2) by (unfold U1_RET_NOTE2; cbn; lia).
            eapply (u1_s12 _ rcv m8 FR8 fc8); [exact RCR|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR8 fc8 WFC8 m8 1 (ZArmsD.rc_okZ rcv));
              [lia| exact RCB| exact V8'| exact PRIME8| exact MEMI8'|].
            eapply TK. exact FRM8.
          * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_ZBUF, sc_out, dlen'), DSL_OK ===== *)
            intros R0 DLE. subst rcv.
            destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
                change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
            apply evt_done. unfold U1_OUT.
            apply implMD_bind_assoc17.
            subst dlen'.
            assert (OLR : 0 <= zlength out <= 16384) by (clear - DLR6 DLR; lia).
            eapply implMD_bind.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ _ out AddrU.a_target_run_20 (A2 + 16) 0 []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - vm_compute; reflexivity.
              - cbn; lia.
              - clear; lia.
              - exact OB.
              - exact OUTB7.
              - clear - G1; lia.
              - clear - G1 G4 G5 AH OLR; zlen; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            rewrite (MState.ret_pc_even U1_RET_REP) by (unfold U1_RET_REP; cbn; lia).
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
            pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). rewrite <- Ed8 in P8, F8, O8.
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
            assert (MF78 : mf 1 d7 d8) by (rewrite Ed8; apply vnote_d_mf; [exact LL2| rewrite P7, F7, E6pc, E6fe; exact PC5]).
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
            { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
            { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
              clear - G1 G4 G5 CE AL ALO OLR. lia. }
            pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38
                               & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
            (* ==== + 0x23a8: keep(V, K_ZBUF, sc_out, dlen') ==== *)
            apply implM_prefix'. unfold wz.
            eapply (u1_s11 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8);
              [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| clear - OLR; lia| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
            apply evt_done. unfold U1_RET_KEEP.
            (* sc_out's block at m8 *)
            pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
            assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
            assert (EA2 : A2'' = A2).
            { pose proof (rw_cells_C8_lit_eq _ _ _ _ SO8' SOU8 ltac:(clear - X1 X4 AH; lia) ltac:(clear - G1 G4 AH; lia)) as E. clear - E. lia. }
            subst A2''. clear X5.
            eapply implMD_bind.
            { eapply (KEEP F d8 st8 m8 _ LA8 LBL8 errv8 K_ZBUF out (A2 + 16) (pp2, A2, 16400)).
              all: first [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8
                         | exact SO8 | exact PAY8 | exact CFG8 | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8
                         | exact AUX8 | exact ST8 | exact DI8 | exact OB | exact OUTB8 | exact FRM8 | idtac ].
              all: try (rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5).
              all: try (right; reflexivity).
              all: try (clear - OLR; lia).
              all: try (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
              all: try (cbn [blk_addr fst snd]; lia).
              all: try (cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia).
              all: try (vm_compute; reflexivity).
              all: match goal with |- ?G => idtac "KEEP-LEFT:" G end. }
            cbv beta. intros [] d9 st9 ms9 PO9.
            destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9
                             & MC9 & PR9 & DI9 & MF9 & _).
            cbn [snd] in MC9, DI9, MF9.
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 (zlength out))]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8' SH28') as [hl8 HN8].
            assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
            assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [unfold P_LOCALS_OFF; exact LOC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
            assert (SC3_9 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              assert (S8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact S8| exact PR9| lia| cbn; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
            pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB1 PR09 (ex_intro _ sc3 SC3_9) (ex_intro _ hl8 HN9) (ex_intro _ loc LC9)) as PSCR9.
            assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
            assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
            assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
            assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB0 : 0 <= ZArmsD.rc_okZ 0 <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK; cbn; lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d9 m m9 st9 c9 (ZArmsD.rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
              as (WFC9 & V9' & MEMI9' & SP0' & SPB' & PRIME9 & TK).
            rewrite (MState.ret_pc_even U1_RET_KEEP) by (unfold U1_RET_KEEP; cbn; lia).
            eapply (u1_s12k _ 0 m9 FR9 fc9); [lia|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 1 (ZArmsD.rc_okZ 0));
              [lia| exact RCB0| exact V9'| exact PRIME9| exact MEMI9'|].
            eapply TK. exact FRM9.
  Qed.

  (*      step 4: the compress (flag clear) branch of compress_U as its own lemma (statement = the local context at the
     branch bullet, from a Show dump by                 ; AL AH ALO B5 G5 B5' G5' re-derived below) *)
  Lemma u1_c1_br :
      forall (F : actxP),
      forall (d : DS),
      forall (st : PState),
      forall (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : mem),
      forall (AOK : pactx_ok F),
      forall (c : vmc),
      forall (MI : MINVC F d st m c),
      forall (scr : list byte),
      forall (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr]),
      forall (sc2 : list byte),
      forall (SB1 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
      forall (sc3 : list byte),
      forall (SB2 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
      forall (hl : list byte),
      forall (SB3 : rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl]),
      forall (loc : list byte),
      forall (SB4 : rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc]),
      forall (DI : dinv d),
      forall (ROOM : arm_room d),
      forall (NOK : d_n_ok d < d_budget d),
      forall (NLE : d_n_liberr d < d_budget d),
      forall (NSK : d_n_skip d < d_budget d),
      forall (NB0 : d_nbits d = 0),
      forall (FRM : frm0 fc),
      forall (LA LBL : list block),
      forall (errv : word),
      forall (V : VATU m (ac_sp F + P_V_OFF) c),
      forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : vm_wf d),
      forall (BAND : PCONSTS_any F m),
      forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
      forall (SCR : scratch_ok m d LA),
      forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
      forall (LR : librep m d (pws c) LA LBL),
      forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (ps_so st)),
      let P : list byte := to_bytes (d_prog d) in
      forall (PAY : bytes_at psegs m (ac_pay F) P),
      forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
      forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
      forall (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
      forall (UP : stdout_ptr_cells m),
      forall (UR : prelro_cells0 m),
      forall (MEMI : mem_inv psegs m),
      forall (ST : stk psegs m (ac_lo F) (ac_sp F)),
      forall (AUX : rauxv_ok m (ac_ab F)),
      forall (A16 : ac_sp F mod 16 = 0),
      forall (CE : ATOP <= ac_lo F),
      forall (AAB : ac_sp F + 1312 <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (INB : In (ac_buf F) (ac_lb F)),
      forall (WFC : vmc_wf c),
      forall (PRE : u8_pre (ac_sp F + P_V_OFF) c P),
      forall (PPOS : 0 < ac_pay F),
      forall (PTOP : ac_pay F + zlength (d_prog d) <= ATOP),
      forall (RM1 : d_pc d <= d_fe d),
      forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
      forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
      forall (T1 : zt_in_ok (d_t d) = true),
      forall (T2 : zt_out_ok (d_t d) = true),
      forall (T3 : zt_dict_ok (d_t d) = true),
      forall (T4 : zt_win_ok (d_t d) = true),
      forall (LA0 : list block),
      forall (p1 p2 p3 p4 : bptr),
      forall (A1 A2 A3 A4 : Z),
      forall (j1 j2 j3 : list byte),
      forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
      forall (SCC : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
      forall (J1 : rw_cells psegs m (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
      forall (J2 : rw_cells psegs m (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
      forall (J3 : rw_cells psegs m (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
      forall (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)),
      forall (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)),
      forall (B1 : 0 < A1),
      forall (B2 : A1 mod 16 = 0),
      forall (B3 : 0 <= 8208),
      forall (B4 : A1 + 8208 <= ATOP),
      forall (G1 : 0 < A2),
      forall (G2 : A2 mod 16 = 0),
      forall (G3 : 0 <= 16400),
      forall (G4 : A2 + 16400 <= ATOP),
      forall (SI0 : rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SO0 : rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (inb : list Z),
      forall (d3 : DS),
      forall (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (m3 : mem),
      forall (c3 : vmc),
      forall (MC3 : MINVC F d3 st m3 c3),
      forall (EH3 : mv_h c3 = mv_h c),
      forall (EA3 : mv_arena c3 = mv_arena c),
      forall (K03 : PA_model.dkeep d d3),
      forall (MF03 : mf 0 d d3),
      forall (DI3 : dinv d3),
      let n : Z := zlength inb in
      forall (ILEN : n <= 8192),
      forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
      forall (SRCB3 : bytes_at psegs m3 (A1 + 16) (to_bytes inb)),
      forall (MU3 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m m3),
      forall (WM3 : wmono psegs m m3),
      forall (PR03 : presP F (winVP F) m m3),
      forall (NR : 0 <= n <= 8192),
      forall (J3P : d_prog d3 = d_prog d),
      forall (J3C : d_cfg d3 = d_cfg d),
      forall (J3F : d_fe d3 = d_fe d),
      forall (J3H : d_h d3 = d_h d),
      forall (J3T : d_t d3 = d_t d),
      forall (J3A : d_arena d3 = d_arena d),
      forall (J3B : d_blocks d3 = d_blocks d),
      forall (J3S : d_sched32 d3 = d_sched32 d),
      forall (J3N : d_alloc_n d3 = d_alloc_n d),
      forall (J3OB : d_out_bytes d3 = d_out_bytes d),
      forall (J3OW : d_out_written d3 = d_out_written d),
      forall (J3DG : d_digest d3 = d_digest d),
      forall (J3TE : d_terse d3 = d_terse d),
      forall (LA3 LBL3 : list block),
      forall (errv3 : word),
      forall (V3 : VATU m3 (ac_sp F + P_V_OFF) c3),
      forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
      forall (WF3 : vm_wf d3),
      forall (BAND3 : PCONSTS_any F m3),
      forall (CH3 : arena_chain psegs m3 (mv_arena c3) (d_arena d3) LA3),
      forall (SCR3 : scratch_ok m3 d3 LA3),
      forall (HP3 : RHEAP st (ac_lb F ++ LA3 ++ LBL3) m3),
      forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d3),
      forall (SO3 : stdout_file m3 (ps_so st)),
      forall (PAY3 : bytes_at psegs m3 (ac_pay F) (to_bytes (d_prog d3))),
      forall (CFG3 : bytes_at psegs m3 (ac_cfg F) (to_bytes (d_cfg d3))),
      forall (IB13 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB23 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
      forall (IB33 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv3]),
      forall (UP3 : stdout_ptr_cells m3),
      forall (UR3 : prelro_cells0 m3),
      forall (MEMI3 : mem_inv psegs m3),
      forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
      forall (AUX3 : rauxv_ok m3 (ac_ab F)),
      forall (WFC3 : vmc_wf c3),
      forall (PRE3 : u8_pre (ac_sp F + P_V_OFF) c3 (to_bytes (d_prog d3))),
      forall (PTOP3 : ac_pay F + zlength (d_prog d3) <= ATOP),
      forall (F31 : mv_prog c3 = ac_pay F),
      forall (F32 : mv_prog_len c3 = zlength (d_prog d3)),
      forall (F33 : mv_pc c3 = d_pc d3),
      forall (F34 : mv_op_off c3 = d_op_off d3),
      forall (F35 : mv_frame_end c3 = d_fe d3),
      forall (F3rest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
      forall (PB3 : u8ro psegs m3 (mv_prog c3) P),
      forall (PRE3' : u8_pre (ac_sp F + 504) c3 P),
      forall (PC3 : d_pc d3 <= d_fe d3),
      forall (FOK3 : flag_ok c3),
      forall (PCLE3 : mv_pc c3 <= mv_frame_end c3),
      let h0 : list byte := firstn 8 hl in
      let h2 : list byte := firstn 232 (skipn 8 hl) in
      let w264 : Z := zjunk (firstn 8 h0) in
      forall (DLW : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2]),
      forall (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (LOC3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]),
      forall (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      forall (T13 : zt_in_ok (d_t d3) = true),
      forall (T23 : zt_out_ok (d_t d3) = true),
      forall (T33 : zt_dict_ok (d_t d3) = true),
      forall (T43 : zt_win_ok (d_t d3) = true),
      forall (LA03 : list block),
      forall (p1' p2' p3' p4' : bptr),
      forall (A3' A4' : Z),
      forall (j1' j2' j3' : list byte),
      forall (J13 : rw_cells psegs m3 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1']),
      forall (J23 : rw_cells psegs m3 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2']),
      forall (ELA3 : LA3 = LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)]),
      forall (SCC3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]),
      forall (J33 : rw_cells psegs m3 (A3' + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3']),
      forall (IN1L3 : In (p1', A1, 8208) (ac_lb F ++ LA3 ++ LBL3)),
      forall (IN2L3 : In (p2', A2, 16400) (ac_lb F ++ LA3 ++ LBL3)),
      forall (B2' : A1 mod 16 = 0),
      forall (B1' : 0 < A1),
      forall (B3' : 0 <= 8208),
      forall (B4' : A1 + 8208 <= ATOP),
      forall (G2' : A2 mod 16 = 0),
      forall (G1' : 0 < A2),
      forall (G3' : 0 <= 16400),
      forall (G4' : A2 + 16400 <= ATOP),
      forall (D12 : A2 + 16400 <= A1 ∨ A1 + 8208 <= A2),
      forall (f1 : bool),
      forall (df1 : DS),
      forall (EF4 : flagD d3 = (f1, df1)),
      forall (KF4 : Z.b2z f1 = flag_val c3 P),
      let cf1 : vmc := flag_vmc c3 P in
      forall (RELf : vm_rel hp (ac_pay F) (ac_cfg F) df1 cf1),
      forall (WFf : vm_wf df1),
      forall (K3f : PA_model.dkeep d3 df1),
      forall (MF3f : mf 0 d3 df1),
      forall (DIf : dinv df1),
      forall (PCf : d_pc df1 <= d_fe df1),
      forall (PREf : u8_pre (ac_sp F + 504) cf1 P),
      forall (FOKf : flag_ok cf1),
      forall (dl : Z),
      forall (d4 : DS),
      forall (c4 : vmc),
      forall (m4 : mem),
      forall (z1' z10' z11' z12' z13' : word),
      forall (DLR : 0 <= dl <= 16384),
      forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
      forall (WF4 : vm_wf d4),
      forall (K34 : dkeep d3 d4),
      forall (MF34 : mf 0 d3 d4),
      forall (DI4 : dinv d4),
      forall (V4 : VATU m4 (ac_sp F + 504) c4),
      forall (PB4 : u8ro psegs m4 (mv_prog c3) P),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
      forall (MU34 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m3 m4),
      forall (WM34 : wmono psegs m3 m4),
      forall (PRE4 : u8_pre (ac_sp F + 504) c4 P),
      forall (FOK4 : flag_ok c4),
      forall (EPG4 : mv_prog c4 = mv_prog c3),
      forall (EPL4 : mv_prog_len c4 = mv_prog_len c3),
      forall (EAR4 : mv_arena c4 = mv_arena c3),
      forall (EHV4 : mv_h c4 = mv_h c3),
      forall (PC4 : d_pc d4 <= d_fe d4),
      forall (K4P : d_prog d4 = d_prog d3),
      forall (bch : Z),
      forall (d4c : DS),
      forall (EU8 : u8D d4 = (bch, d4c)),
      forall (UBV : bch = u8_val c4 P),
      let c4c : vmc := set_pc c4 (u8_pc c4) in
      forall (REL4c : vm_rel hp (ac_pay F) (ac_cfg F) d4c c4c),
      forall (WF4c : vm_wf d4c),
      forall (K44c : dkeep d4 d4c),
      forall (PS4c : prstep d4 d4c),
      let lv : N := (Z.to_N bch mod 11)%N in
      forall (BCH : 0 <= bch < 256),
      forall (ELV : -1 + Z.of_N lv = lvl11 (u8_val c4 P)),
      forall (MF44c : mf 0 d4 d4c),
      forall (DI4c : dinv d4c),
      forall (PC4c : d_pc d4c <= d_fe d4c),
      forall (K4cP : d_prog d4c = d_prog d4),
      forall (f2 : bool),
      forall (d5 : DS),
      forall (EF5 : flagD d4c = (f2, d5)),
      forall (KF5 : Z.b2z f2 = flag_val c4c P),
      let c5 : vmc := flag_vmc c4c P in
      forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
      forall (WF5 : vm_wf d5),
      forall (K4c5 : PA_model.dkeep d4c d5),
      forall (MF4c5 : mf 0 d4c d5),
      forall (DI5 : dinv d5),
      forall (K45 : dkeep d4 d5),
      forall (MF45 : mf 0 d4 d5),
      forall (DLW4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
      forall (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
      forall (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
      ∀ m' : mem, flag_val (set_pc c4 (u8_pc c4)) P = 0 → VATU m' (ac_sp F + 504) (flag_vmc (set_pc c4 (u8_pc c4)) P) → u8ro psegs m' (mv_prog c4) P → mem_inv psegs m' → stk psegs m' (ac_lo F) (ac_sp F) → rw_cells psegs m' (ac_sp F + 264) [C8 (Z_to_bv 64 dl)] → rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] → rw_cells psegs m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] → munch (u1_midW (ac_sp F)) m4 m' → wmono psegs m4 m' → evt psegs (λ ms' : machine_state, implM psegs ((' (rc0, out, dlen') <- ZHooksD.zliftD raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0 (λ hk : zhooks ZHooksD.zghost, if f2 then Deflate.compress2_m hk dl inb (-1 + Z.of_N lv) else Deflate.compress_m hk dl inb);; znote ps_so set_so_ps (s (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true true false true true false) (String.String (Ascii.Ascii false false false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii true true false false true true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii false true true false true true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))))))))))) ++ sdecZ (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false false true false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ udecZ n ++ nl);;; (if (rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT) then zreport ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true true true false true true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false false true false true true true false) String.EmptyString)))))) rc0 out;;; ZArmsD.keepD raw_malloc raw_free K_ZBUF out else znote ps_so set_so_ps (s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ rc0 ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false false true false false true true false) (String.String (Ascii.Ascii false false true true false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))) ++ udecZ dlen' ++ nl));;; ret (ZArmsD.rc_okZ rc0)) d5) st (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 1) r.1 r.2) st' (arm_postP librep hp F 1 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 U1_RET_C) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val c4 P)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (ac_sp F + 264)) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 n) z14 z15 z16 z17 s2 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 1)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) z28 z29 z30 z31) FR (Z_to_bv 64 AddrU.f_compress) fc None m' (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO P PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 n ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 h0 h2 w264 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 cf1 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV c4c REL4c WF4c K44c PS4c lv BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 c5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (_ & _ & ALO & _ & _ & _). unfold P_TR_FRAME, ARM_STACK_P in ALO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (_ & _ & _ & _ & B5). cbn in B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (_ & _ & _ & _ & G5). cbn in G5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (_ & _ & _ & _ & B5'). cbn in B5'.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (_ & _ & _ & _ & G5'). cbn in G5'.
          intros m5 FV0 V5 PB5 MI5 ST5 DLW5 SIN5 SOU5 MU45 WM45.
          assert (TW0 : f2 = false) by (rewrite FV0 in KF5; destruct f2; [cbv [Z.b2z] in KF5; discriminate KF5| reflexivity]).
          subst f2. cbv beta iota.
          apply evt_done.
          assert (K35 : dkeep d3 d5) by (eapply dkeep_trans; [exact K34| exact K45]).
          pose proof K35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
          (* the call-time facts, from m3 through the head's and the middle's footprints *)
          assert (IN1 : In (p1', A1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; inlst).
          assert (MU35 : munch (u1_midW (ac_sp F)) m3 m5).
          { eapply munch_trans; [eapply munch_weaken; [| exact MU34]| exact MU45]. unfold sub_fp, u1_midW. cbn [outside]. intros; lia. }
          assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM34| exact WM45]).
          assert (WA35 : warm (u1_midW (ac_sp F)) (ac_lo F) (ac_sp F + P_SAVES_OFF) []).
          { unfold u1_midW, P_SAVES_OFF. apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|].
            apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
          assert (SI0' : scr_ivs LA3 []) by (intros iv []).
          pose proof (RHEAP_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35) as HP5.
          pose proof (allocinj_cells_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 d3 AEF3) as AEF5.
          pose proof (errno_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 errv3 ERR3) as ERR5.
          pose proof (rauxv_ok_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 WM35 (ac_ab F) ltac:(unfold P_SAVES_OFF; lia) AUX3) as AUX5.
          pose proof (prelro_cells0_frame_arm _ _ _ [] st (ac_lb F) LA3 LBL3 m3 m5 WA35 HP3 SI0' CE MU35 UR3) as UR5.
          assert (SRC5 : bytes_at psegs m5 (A1 + 16) (to_bytes inb)).
          { eapply bytes_at_transport; [exact SRCB3| exact MU35|]. unfold u1_midW. rewrite to_bytes_length. cbn. zlen.
            clear - B1 B4 CE ALO AL AH ILEN. lia. }
          assert (DST5 : rw_cells psegs m5 (A2 + 16) [CB 16384 j2']).
          { eapply rw_cells_transport; [exact J23| exact MU35| exact WM35|]. rewrite cs16384U. unfold u1_midW. cbn.
            clear - G1 G4 CE ALO AL AH. lia. }
          assert (AEF5' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5) by (unfold allocinj_cells in *; rewrite E5C, E5S, E5N; exact AEF5).
          (* the destination: sc_out's first dl bytes *)
          pose proof (e16384U dl ltac:(clear - DLR; lia)) as E16384.
          pose proof (rw_cells_split_CB psegs m5 (A2 + 16) [] 16384 j2' [] [Z.to_nat dl; (Z.to_nat 16384 - Z.to_nat dl)%nat] DST5 E16384) as DSTs.
          cbn [mk_CB_cells app] in DSTs.
          pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DSTs) as [DSTlo DSThi]. clear DSTs.
          pose proof (vw_alloc_n _ WF5) as ALN5.
          (* ==== the library call (compress_stmtU, callee level, sp = SPF, &dlen = SPF + 264) ==== *)
          eapply implMD_bind.
          { eapply ((zc_compress ZC) d5 st (ac_lb F ++ LA3 ++ LBL3) m5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F)
                      (A2 + 16) (ac_sp F + 264) (A1 + 16) dl inb (firstn (Z.to_nat dl) j2') errv3);
              rewrite ?unsigned_lit by (clear - CE AL ALO AAB AB47; lia);
              first [ exact UR5 | exact HP5 | exact AEF5' | exact ERR5 | exact AUX5 | exact MI5 | exact ST5 | exact CE | exact FRM | exact SRC5 | exact IBY
                    | exact DSTlo | exact DLW5 | exact (vw_sched32 _ WF5) | exact (vw_cfg _ WF5) | reflexivity | idtac ].
            all: try (unfold ZC_STACK_U; clear - ALO; lia).
            all: try (clear - AAB AB47; lia).
            all: try (clear - A16; Z.div_mod_to_equations; lia).
            all: try (rewrite E5N, J3N; unfold ZC_TICKS; clear - ALN5 E5N J3N RM2; lia).
            all: try (clear - NR; lia). all: try (clear - B1; lia). all: try (clear - DLR; lia). all: try (clear - G1; lia).
            all: try (right; right; exists (p1', A1, 8208); split; [exact IN1L3| cbn; clear - NR; lia]).
            all: try (right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]).
            all: try (left; clear; lia).
            all: try (clear - ALO CE AL; lia).
            all: try (clear - D12 NR DLR; lia).
            all: try (right; clear - G4 CE AL ALO DLR; lia). all: try (right; clear - B4 CE ALO NR; lia).
            all: try (destruct G5 as [G5x|G5x]; [left| right]; clear - G5x DLR; lia).
            all: try (clear - G4 DLR CE AL ALO AAB; lia).
            all: try (clear - B4 NR CE AL ALO AAB; lia).
            all: try (destruct B5 as [B5x|B5x]; [left| right]; clear - B5x NR; lia).
            all: match goal with |- ?G => idtac "ZSIDE-LEFT:" G end. }
          cbv beta. intros [[rcv out] dlen'] d6 st6 ms6 PO. cbv beta iota in PO. unfold zc_post in PO.
          destruct PO as (w0 & w1 & w2 & y1 & y2 & y3 & y4 & y5' & y6' & y7' & w3 & w4 & w5 & w6 & FR6 & fc6 & m6 & errv6 & junk6 & -> & FC6
                          & HP6 & SO6 & ED6 & TK6 & AEF6 & MI6 & ST6 & ERR6 & AUX6 & OL & OB & DST6 & DLC6 & SLC6 & PR6 & RCR & EDL6 & SLR).
          rewrite ?unsigned_lit in ST6, PR6 by (clear - CE AL ALO AAB AB47; lia).
          assert (DLR6 : 0 <= dlen' <= dl).
          { rewrite EDL6. pose proof (zlength_nonneg' out) as ZN. clear - OL ZN. zlen. lia. }
          (* ---- the D-state after the call: the tick counter only ---- *)
          pose proof (sd_alloc_n_same d5 (d_alloc_n d6)) as X6. rewrite <- ED6 in X6.
          destruct X6 as (E6ar & E6h & E6t & E6bl & E6pg & E6cf & E6pc & E6fe & E6ob & E6te & E6ow & E6sc & E6lv & _).
          assert (W6 : vm_wf d6) by (rewrite ED6; apply sd_alloc_n_wf; [exact WF5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (R6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c5) by (rewrite ED6; apply sd_alloc_n_rel; exact REL5).
          assert (DI6 : dinv d6) by (rewrite ED6; apply tick_dinv; [exact DI5| rewrite E5N, J3N in TK6; unfold ZC_TICKS in TK6; clear - TK6 ALN5 RM2 E5N J3N; lia]).
          assert (PC5 : d_pc d5 <= d_fe d5) by exact (mf_pcfe _ _ _ MF45).
          assert (MF6 : mf 5 d d6).
          { replace 5 with (0 + 0 + 0 + 5) by reflexivity.
            eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF03| exact MF34| lia| lia]| exact MF45| lia| lia]|
                              rewrite ED6; apply tick_mf; [exact PC5| unfold ZC_TICKS in TK6; clear - TK6; lia| lia]| lia| lia]. }
          assert (EAR5 : mv_arena c5 = mv_arena c3 /\ mv_h c5 = mv_h c3) by (subst c5 c4c; unfold flag_vmc; vmcbn; split; [exact EAR4| exact EHV4]).
          destruct EAR5 as [EAR5 EHV5].
          set (S2 := [(A2 + 16, A2 + 16400)]).
          assert (TL2 : In (p2', A2, 16400) (scr_tail LA3)).
          { clear - ELA3. unfold scr_tail; rewrite ELA3, length_app; cbn [length]; replace (length LA03 + 4 - 3)%nat with (length LA03 + 1)%nat by lia;
            rewrite skipn_app, skipn_all2 by lia; replace (length LA03 + 1 - length LA03)%nat with 1%nat by lia; inlst. }
          assert (SI2 : scr_ivs LA3 S2) by (intros iv [<-|[]]; exists (p2', A2, 16400); split; [exact TL2| cbn; lia]).
          assert (PR36 : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F + P_SAVES_OFF) (armXS (ac_lo F) (ac_sp F) S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_frameS st _ (ac_lo F) (ac_sp F) S2 (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, P_SAVES_OFF. repeat constructor; cbn; lia.
            - eapply rpres_weaken; [exact PR6| unfold P_SAVES_OFF; lia| intros b Hb; exact Hb|].
              unfold zcX, armXS, armX, S2, P_SAVES_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. clear - X ALO; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          (* ---- the facts at m6 (the call's writes: sc_out's first dl bytes, the dlen word, the tick counter) ---- *)
          assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5).
          { unfold VAT in *. unfold P_V_OFF. eapply rpres_rw_cells; [exact PR6| exact V5| left; clear - ALO; lia|].
            rewrite vcells_size. unfold VSIZE. zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
          { assert (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3' + 16)); C8 (Z_to_bv 64 (A4' + 16))]).
            { eapply rw_cells_transport; [exact SCC3| exact MU35| exact WM35| unfold u1_midW, PDSL_STATICS; cbn; clear - CE AL ALO AH; lia]. }
            eapply rpres_rw_cells; [exact PR6| exact SCC5| right; left; cbn; unfold PDSL_STATICS, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia|].
            cbn. zcx_outC; unfold PDSL_STATICS in *; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
          assert (J16 : rw_cells psegs m6 (A1 + 16) [CB 8192 j1']).
          { assert (J15 : rw_cells psegs m5 (A1 + 16) [CB 8192 j1']).
            { eapply rw_cells_transport; [exact J13| exact MU35| exact WM35|]. rewrite cs8192U. unfold u1_midW. cbn. clear - B1 B4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J15| right; right; exists (p1', A1, 8208); split; [exact IN1L3| rewrite cs8192U; cbn; lia]|].
            rewrite cs8192U. zcx_outC; clear - HaZ HXZ D12 B1 B2 B3 B4 B5 G1 G4 CE AL ALO AH DLR; lia. }
          assert (DSThi6 : rw_cells psegs m6 (A2 + 16 + Z.of_nat (cells_size [CB (Z.to_nat dl) (firstn (Z.to_nat dl) j2')]))
                             [CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))]).
          { eapply rpres_rw_cells; [exact PR6| exact DSThi| right; right; exists (p2', A2, 16400); split; [exact IN2L3| cbn; clear - DLR; lia]|].
            cbn [cells_size csize Nat.add]. zcx_outC; clear - HaZ HXZ DLR G1 G4 G5 CE AL ALO AH; lia. }
          assert (J36 : rw_cells psegs m6 (A3' + 16) [CB 32768 j3']).
          { assert (IN3L3 : In (p3', A3', 32784) (ac_lb F ++ LA3 ++ LBL3))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN3L3) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
            assert (NE32 : blk_id (p3', A3', 32784) <> blk_id (p2', A2, 16400)).
            { rewrite ELA3 in ND.
              replace (LA03 ++ [(p4', A4', 32784); (p3', A3', 32784); (p2', A2, 16400); (p1', A1, 8208)])
                with ((LA03 ++ [(p4', A4', 32784); (p3', A3', 32784)]) ++ [(p2', A2, 16400); (p1', A1, 8208)]) in ND
                by (rewrite <- app_assoc; reflexivity).
              rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
              exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 IN3L3 IN2L3 NE32) as D23. cbn in D23.
            assert (J35 : rw_cells psegs m5 (A3' + 16) [CB 32768 j3']).
            { eapply rw_cells_transport; [exact J33| exact MU35| exact WM35|]. rewrite cs32768U. unfold u1_midW. cbn. clear - Y1 Y4 CE AL ALO AH. lia. }
            eapply rpres_rw_cells; [exact PR6| exact J35| right; right; exists (p3', A3', 32784); split; [exact IN3L3| rewrite cs32768U; cbn; lia]|].
            rewrite cs32768U. zcx_outC; clear - HaZ HXZ D23 DLR Y1 Y4 Y5 G1 G4 CE AL ALO AH; lia. }
          assert (SCR6 : scratch_ok m6 d6 LA3).
          { unfold scratch_ok. rewrite E6t, E5T. split; [exact T13|]. split; [exact T23|]. split; [exact T33|]. split; [exact T43|].
            exists LA03, p1', p2', p3', p4', A1, A2, A3', A4', j1', (to_bytes out ++ junk6 ++ firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2')), j3'.
            split; [exact ELA3|]. split; [exact SCC6|]. split; [exact J16|].
            split; [| exact J36].
            cbn [cells_size csize Nat.add] in DSThi6. rewrite Nat.add_0_r in DSThi6.
            assert (DST6' : rw_cells psegs m6 (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk6;
                                                                CB (Z.to_nat 16384 - Z.to_nat dl) (firstn (Z.to_nat 16384 - Z.to_nat dl) (skipn (Z.to_nat dl) j2'))] ++ [])).
            { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact DST6|]. cbn [cells_size csize Nat.add].
              replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + Z.of_nat (Z.to_nat dl))
                by (zlen; clear - OL OB DLR; lia).
              exact DSThi6. }
            cbn [app] in DST6'.
            (* the 16384-byte merge in a closed lemma (sc_out_merge): no 16384-sized cast in this proof term *)
            exact (sc_out_merge m6 (A2 + 16) out dl junk6 _ ltac:(clear - OL OB DLR; zlen; lia) ltac:(clear - DLR; lia) DST6'). }
          assert (BAND6 : PCONSTS_any F m6).
          { pose proof (pconsts_transport F m3 m5 (u1_midW (ac_sp F)) BAND3 MU35 WM35
                          ltac:(unfold u1_midW, P_BANDC_OFF; cbn; lia) ltac:(unfold u1_midW, P_BAND_OFF; cbn; lia)
                          ltac:(unfold u1_midW, P_BANDB_OFF; cbn; lia)) as BAND5.
            eapply (pconsts_rpresO F _ (ac_sp F) _ m5 m6 BAND5 PR6); [unfold P_BANDC_OFF; lia| | |];
              unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; zcx_outC; clear - HaZ HXZ G1 G4 CE AL ALO AH DLR; lia. }
          assert (MC6 : MINVC F d6 st6 m6 c5).
          { eapply (minvc_close_libS librep hp LR_FRAME_S LR_VM F d3 d6 st st6 m3 m6 S2 c3 c5 LA3 LBL3 errv6 (ac_sp F + P_SAVES_OFF));
              first [ exact V3 | exact REL3 | exact WF3 | exact CH3 | exact HP3 | exact LR3 | exact PAY3 | exact CFG3 | exact IB13 | exact IB23 | exact IB33
                    | exact UP3 | exact UR3 | exact SO3 | exact AOK | exact PR36 | exact SI2 | exact MI6 | exact ST6 | exact SO6 | exact HP6 | exact AEF6
                    | exact ERR6 | exact AUX6 | exact SCR6 | exact V6 | exact R6 | exact W6 | exact EAR5 | exact EHV5 | exact BAND6
                    | (rewrite E6ar; exact E5A) | (rewrite E6h; exact E5H) | (rewrite E6t; exact E5T) | (rewrite E6bl; exact E5B)
                    | (rewrite E6pg; exact E5P) | (rewrite E6cf; exact E5C) ]. }
          (* ---- the window from m to m6: the stage (V), the head's and middle's footprints, the call ---- *)
          assert (PR3W : rpres (ac_lb F ++ LA3 ++ LBL3) (ac_sp F) (armXW F S2) m3 m6).
          { eapply rpres_trans.
            - eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ (u1_midW (ac_sp F)) m3 m5 HP3 MU35 WM35); [| exact CE| clear - CE AL; lia].
              unfold u1_midW, armXW, P_S_OFF, P_V_OFF.
              repeat (apply Forall_cons; [left; cbn; intros aZ HaZ; unfold armX;
                clear - HaZ ALO; first [left; left; right; lia | left; left; left; lia | right; left; lia | right; right; left; lia | right; right; right; lia]|]).
              apply Forall_nil.
            - eapply rpres_weaken; [exact PR6| lia| intros b Hb; exact Hb|].
              unfold zcX, armXW, armX, S2, P_S_OFF, P_V_OFF. intros a [X|[X|[[X0 X]|X]]].
              + left. right. left. exists (A2 + 16, A2 + 16400). split; [left; reflexivity| cbn; clear - X DLR; lia].
              + right. right. left. clear - X; lia.
              + exfalso. exact (X0 eq_refl).
              + left. right. right. exact X. }
          assert (PR06 : presP F (W2u F) m m6).
          { eapply presP_trans; [eapply presP_weakenO; [exact (winVP_W2u F)| exact PR03]|].
            exact (presP_armXW F st LA3 LBL3 m3 m6 S2 HP3 AOK PR3W SI2). }
          (* the line band's rest, the locals band, sc_out's statics cell, at m6 *)
          assert (SH26 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [| exact MU35| exact WM35| unfold u1_midW; cbn; lia].
            eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]. }
          assert (LOC6 : rw_cells psegs m6 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rpres_rw_cells; [exact PR6| | left; clear - ALO; lia| cbn; zcx_outC; cbn in HaZ; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia].
            eapply rw_cells_transport; [exact LOC3| exact MU35| exact WM35| unfold u1_midW; cbn; lia]. }
          assert (SOU6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC6) as [_ X]. cbn [cells_size csize Nat.add] in X.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) X) as [Y _]. cbn [cells_size csize Nat.add] in Y.
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in Y by lia. exact Y. }
          (* ==== back from the library call: the note's arguments; the note ==== *)
          rewrite (MState.ret_pc_even U1_RET_C) by (unfold U1_RET_C; cbn; lia).
          apply implM_prefix'.
          eapply (u1_s9c _ (ac_sp F) (Z_to_bv 64 n) (Z_to_bv 64 rcv) m6 FR6 fc6).
          apply evt_done.
          assert (OB6 : d_out_bytes d6 + 239 * 2 < 2^63) by (rewrite E6ob, E5OB, J3OB; clear - RM3; lia).
          assert (NR64 : 0 <= n < 2^64) by (clear - NR; lia).
          assert (LVR : -2^31 <= (-1) < 2^31) by lia.
          unfold U1_FMT.
          eapply implMD_bind.
          { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c5 ZF_compress_lvl _ [PA_i (-1); PA_lu n] AddrU.a_target_run_69 [] []).
            - exact AOK.
            - exact MC6.
            - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
            - cbn; lia.
            - exact A16.
            - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
            - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
            - vm_compute; reflexivity.
            - cbn [args_static_r2 arg_static_r2 app]; split; [li17 LVR|]; split; [luU NR64| exact I].
            - unfold nl; apply (zline_compress (-1) n); [exact LVR| exact NR64].
            - vm_compute; reflexivity.
            - clear - n; line_len.
            - clear - n; line_bytes.
            - unfold zlength; cbn [length Z.of_nat]; lia.
            - clear - OB6; lia.
            - exact FC6. }
          cbv beta. intros [] d7 st7 ms7 PO7.
          destruct PO7 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR7 & fc7 & m7 & -> & FRM7
                           & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
          cbn [snd] in Ed7. cbn [snd] in MC7.
          (*          's speed rule: the note's returned D-state d7 stays OPAQUE (no subst); facts are rewritten through Ed7 *)
          lazymatch type of Ed7 with _ = vnote_d true ?l d6 => set (ln1 := l) in * end.
          assert (LL1 : 1 <= zlength ln1 <= 239) by (subst ln1; clear - n; line_len).
          pose proof (vnote_d_pcfeO true ln1 d6) as (P7 & F7 & O7). rewrite <- Ed7 in P7, F7, O7.
          assert (DI7 : dinv d7) by (rewrite Ed7; apply vnote_d_dinv; [clear - LL1; lia| clear - OB6; lia| exact DI6]).
          assert (MF7 : mf 6 d d7).
          { replace 6 with (5 + 1) by reflexivity. rewrite Ed7.
            eapply mf_trans; [exact MF6| apply vnote_d_mf; [clear - LL1; lia| rewrite E6pc, E6fe; exact PC5]| lia| lia]. }
          assert (PR07 : presP F (W2u F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR7]]).
          rewrite (MState.ret_pc_even U1_RET_NOTE) by (unfold U1_RET_NOTE; cbn; lia).
          (* the note writes below SPF, in V and in stdout: the arm's own cells at m7 *)
          assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
          { eapply rw_cells_transport; [exact DLC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
          { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (LOC7 : rw_cells psegs m7 (ac_sp F + 1152) [CB 56 loc]).
          { eapply rw_cells_transport; [exact LOC6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (SOU7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
          { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
          assert (OUTB6 : bytes_at psegs m6 (A2 + 16) (to_bytes out)).
          { pose proof (rw_cells_bytes_at _ _ _ _ DST6) as X. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes] in X.
            apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
          assert (OUTB7 : bytes_at psegs m7 (A2 + 16) (to_bytes out)).
          { eapply bytes_at_transport; [exact OUTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
            clear - G1 G4 G5 CE AL ALO OL OB DLR. lia. }
          pose proof MC7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI7 & ST7 & _).
          assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite O7; clear - OB6 LL1; lia).
          assert (DLR' : 0 <= dlen' < 2^31) by (clear - DLR6 DLR; lia).
          (* ==== + 0x2380: rc <> 0 or dlen' > 16384: the second note | else the report ==== *)
          apply implM_prefix'. unfold wz.
          eapply (u1_s10 _ (ac_sp F) rcv dlen' (A2 + 16) m7 FR7 fc7);
            [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| exact RCR| clear - DLR'; lia| clear - G1 G4 AH; lia| exact MEMI7| exact DL7| exact SOU7| |].
          * (* ===== no report: the second note "  rc=.. dlen=..", then DSL_LIBERR (rc <> 0) or DSL_OK ===== *)
            intros NRZ.
            destruct ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            { exfalso. apply andb_prop in CND. destruct CND as [CN1 CN2]. apply Z.eqb_eq in CN1. apply Z.leb_le in CN2.
              apply NRZ. split; [exact CN1| change (Z.of_N SC_OUT) with 16384 in CN2; exact CN2]. }
            apply evt_done.
            assert (DL64 : 0 <= dlen' < 2^64) by (clear - DLR'; lia).
            unfold U1_FMT2.
            eapply implMD_bind.
            { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ ZF_rc _ [PA_i rcv; PA_lu dlen'] AddrU.a_target_run_70 [] []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia.
              - vm_compute; reflexivity.
              - cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [luU DL64| exact I].
              - unfold nl; apply zline_rc_dlen; clear - RCR DL64; lia.
              - vm_compute; reflexivity.
              - clear - rcv dlen'; line_len.
              - clear - rcv dlen'; line_bytes.
              - unfold zlength; cbn [length Z.of_nat]; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : 1 <= zlength ln2 <= 239) by (subst ln2; clear - rcv dlen'; line_len).
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [clear - LL2; lia| exact OB7| exact DI7]).
            assert (MF8 : mf 7 d d8).
            { replace 7 with (6 + 1) by reflexivity. rewrite Ed8.
              eapply mf_trans; [exact MF7| apply vnote_d_mf; [clear - LL2; lia| rewrite P7, F7, E6pc, E6fe; exact PC5]| lia| lia]. }
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 dlen')]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            (* the op-spill band [SPF+144, +152) (pscratch's third band; inside W2u, so carried by hand: no stretch writes it) *)
            assert (SC3_8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 dlen')]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 dlen') h2 DL8' SH28') as [hl8 HN8].
            pose proof (pscratch_W2u F m m8 scr sc2 AOK SB0 SB1 PR08 (ex_intro _ sc3 SC3_8) (ex_intro _ hl8 HN8) (ex_intro _ loc LOC8)) as PSCR8.
            assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR08]).
            assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB : 0 <= ZArmsD.rc_okZ rcv <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d8 m m8 st8 _ (ZArmsD.rc_okZ rcv) AOK NOK NLE NSK RCB MC8 PSCR8 PRA8 DI8 AF8)
              as (WFC8 & V8' & MEMI8' & SP0' & SPB' & PRIME8 & TK).
            rewrite (MState.ret_pc_even U1_RET_NOTE2) by (unfold U1_RET_NOTE2; cbn; lia).
            eapply (u1_s12 _ rcv m8 FR8 fc8); [exact RCR|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) _ FR8 fc8 WFC8 m8 1 (ZArmsD.rc_okZ rcv));
              [lia| exact RCB| exact V8'| exact PRIME8| exact MEMI8'|].
            eapply TK. exact FRM8.
          * (* ===== rc = Z_OK, dlen' <= 16384: report "  out", keep(K_ZBUF, sc_out, dlen'), DSL_OK ===== *)
            intros R0 DLE. subst rcv.
            destruct ((0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool eqn:CND.
            2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
                change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
            apply evt_done. unfold U1_OUT.
            apply implMD_bind_assoc17.
            subst dlen'.
            assert (OLR : 0 <= zlength out <= 16384) by (clear - DLR6 DLR; lia).
            eapply implMD_bind.
            { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d7 st7 m7 _ _ out AddrU.a_target_run_20 (A2 + 16) 0 []).
              - exact AOK.
              - exact MC7.
              - apply rw_cells_nil17; clear - AAB AB47 CE AL ALO; lia.
              - cbn; lia.
              - exact A16.
              - unfold P_vnote.P_VNOTE_DEPTH; clear - ALO; lia.
              - vm_compute; reflexivity.
              - cbn; lia.
              - clear; lia.
              - exact OB.
              - exact OUTB7.
              - clear - G1; lia.
              - clear - G1 G4 G5 AH OLR; zlen; lia.
              - exact OB7.
              - exact FRM7. }
            cbv beta. intros [] d8 st8 ms8 PO8.
            destruct PO8 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR8 & fc8 & m8 & -> & FRM8
                             & Ed8 & MC8 & FRc8 & PR8 & MU8 & WM8).
            cbn [snd] in Ed8. cbn [snd] in MC8.
            rewrite (MState.ret_pc_even U1_RET_REP) by (unfold U1_RET_REP; cbn; lia).
            lazymatch type of Ed8 with _ = vnote_d true ?l d7 => set (ln2 := l) in * end.
            assert (LL2 : zlength ln2 <= 239) by (subst ln2; zlen; rewrite length_firstn; clear; lia).
            pose proof (vnote_d_pcfeO true ln2 d7) as (P8 & F8 & O8). rewrite <- Ed8 in P8, F8, O8.
            assert (DI8 : dinv d8) by (rewrite Ed8; apply vnote_d_dinv; [exact LL2| exact OB7| exact DI7]).
            assert (MF78 : mf 1 d7 d8) by (rewrite Ed8; apply vnote_d_mf; [exact LL2| rewrite P7, F7, E6pc, E6fe; exact PC5]).
            assert (PR08 : presP F (W2u F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR8]]).
            assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (zlength out))]).
            { eapply rw_cells_transport; [exact DL7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
            { eapply rw_cells_transport; [exact SH27| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (LOC8 : rw_cells psegs m8 (ac_sp F + 1152) [CB 56 loc]).
            { eapply rw_cells_transport; [exact LOC7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (SOU8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
            { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SOU7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
            assert (OUTB8 : bytes_at psegs m8 (A2 + 16) (to_bytes out)).
            { eapply bytes_at_transport; [exact OUTB7| exact MU8|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF.
              clear - G1 G4 G5 CE AL ALO OLR. lia. }
            pose proof MC8 as (LA8 & LBL8 & errv8 & V8 & REL8 & WF8 & BAND8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38
                               & ERR8 & UP8 & UR8 & MEMI8 & ST8 & AUX8).
            (* ==== + 0x23a8: keep(V, K_ZBUF, sc_out, dlen') ==== *)
            apply implM_prefix'. unfold wz.
            eapply (u1_s11 _ (ac_sp F) (zlength out) (A2 + 16) m8 FR8 fc8);
              [clear - CE AL AH ALO; lia| clear - AAB AB47; lia| clear - OLR; lia| clear - G1 G4 AH; lia| exact MEMI8| exact DL8| exact SOU8|].
            apply evt_done. unfold U1_RET_KEEP.
            (* sc_out's block at m8 *)
            pose proof SCR8 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA8 & SCC8 & _ & _ & _).
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8) as [_ SCC8r]. cbn [cells_size csize Nat.add] in SCC8r.
            pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC8r) as [SO8' _].
            replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO8' by lia.
            assert (IN2L8 : In (pp2, A2'', 16400) (ac_lb F ++ LA8 ++ LBL8))
              by (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8 IN2L8) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
            assert (EA2 : A2'' = A2).
            { pose proof (rw_cells_C8_lit_eq _ _ _ _ SO8' SOU8 ltac:(clear - X1 X4 AH; lia) ltac:(clear - G1 G4 AH; lia)) as E. clear - E. lia. }
            subst A2''. clear X5.
            eapply implMD_bind.
            { eapply (KEEP F d8 st8 m8 _ LA8 LBL8 errv8 K_ZBUF out (A2 + 16) (pp2, A2, 16400)).
              all: first [ exact AOK | exact V8 | exact REL8 | exact WF8 | exact BAND8 | exact CH8 | exact SCR8 | exact HP8 | exact LR8 | exact AEF8
                         | exact SO8 | exact PAY8 | exact CFG8 | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8 | exact MEMI8
                         | exact AUX8 | exact ST8 | exact DI8 | exact OB | exact OUTB8 | exact FRM8 | idtac ].
              all: try (rewrite P8, F8, P7, F7, E6pc, E6fe; exact PC5).
              all: try (right; reflexivity).
              all: try (clear - OLR; lia).
              all: try (apply in_or_app; right; apply in_or_app; left; rewrite ELA8; apply in_or_app; right; inlst).
              all: try (cbn [blk_addr fst snd]; lia).
              all: try (cbn [blk_addr blk_size fst snd]; clear - OLR; zlen; lia).
              all: try (vm_compute; reflexivity).
              all: match goal with |- ?G => idtac "KEEP-LEFT:" G end. }
            cbv beta. intros [] d9 st9 ms9 PO9.
            destruct PO9 as (ra9 & u0'' & u1'' & u2'' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3'' & u4'' & u5'' & u6'' & FR9 & fc9 & m9 & c9 & -> & FRM9
                             & MC9 & PR9 & DI9 & MF9 & _).
            cbn [snd] in MC9, DI9, MF9.
            apply implMD_ret. apply evt_done. cbn [fst snd].
            assert (PR09 : presP F (W2u F) m m9) by (eapply presP_trans; [exact PR08| eapply presP_weakenO; [exact (winVP_W2u F)| exact PR9]]).
            assert (DL8' : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C8 (Z_to_bv 64 (zlength out))]) by (unfold P_S_OFF; exact DL8).
            assert (SH28' : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2])
              by (unfold P_S_OFF; replace (ac_sp F + 264 + 8) with (ac_sp F + 272) by lia; exact SH28).
            destruct (hn_band_of_partsU F m8 (Z_to_bv 64 (zlength out)) h2 DL8' SH28') as [hl8 HN8].
            assert (HN9 : rw_cells psegs m9 (ac_sp F + P_S_OFF) [CB 240 hl8]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact HN8| exact PR9| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in *. cbn in Ha. lia. }
            assert (LC9 : rw_cells psegs m9 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).
            { eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [unfold P_LOCALS_OFF; exact LOC8| exact PR9| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
              intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in *. cbn in Ha. lia. }
            assert (SC3_9 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
            { assert (S3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact SB2| exact MU3| exact WM3| unfold P_V_OFF; cbn; clear - B1 B4 CE ALO AL AH; lia]).
              assert (S5 : rw_cells psegs m5 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S3| exact MU35| exact WM35| unfold u1_midW; cbn; clear - ALO; lia]).
              assert (S6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]).
              { eapply rpres_rw_cells; [exact PR6| exact S5| left; clear - ALO; lia|].
                cbn. zcx_outC; clear - HaZ HXZ G1 G4 G5 CE AL ALO AH DLR; lia. }
              assert (S7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              assert (S8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3])
                by (eapply rw_cells_transport; [exact S7| exact MU8| exact WM8| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]).
              eapply (rw_cells_presP_keepO F (winVP F) m8 m9); [exact S8| exact PR9| lia| cbn; lia|].
              intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
            pose proof (pscratch_W2u F m m9 scr sc2 AOK SB0 SB1 PR09 (ex_intro _ sc3 SC3_9) (ex_intro _ hl8 HN9) (ex_intro _ loc LC9)) as PSCR9.
            assert (PRA9 : presP F (winArmP F) m m9) by (eapply presP_weakenO; [exact (W2u_arm F)| exact PR09]).
            assert (MF79 : mf 1 d7 d9) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF78| exact MF9| lia| lia]).
            assert (MF09 : mf 7 d d9) by (replace 7 with (6 + 1) by reflexivity; eapply mf_trans; [exact MF7| exact MF79| lia| lia]).
            assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF09| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
            assert (RCB0 : 0 <= ZArmsD.rc_okZ 0 <= 2) by (unfold ZArmsD.rc_okZ, Z_OK, DSL_OK; cbn; lia).
            rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
            destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 1%N d d9 m m9 st9 c9 (ZArmsD.rc_okZ 0) AOK NOK NLE NSK RCB0 MC9 PSCR9 PRA9 DI9 AF9)
              as (WFC9 & V9' & MEMI9' & SP0' & SPB' & PRIME9 & TK).
            rewrite (MState.ret_pc_even U1_RET_KEEP) by (unfold U1_RET_KEEP; cbn; lia).
            eapply (u1_s12k _ 0 m9 FR9 fc9); [lia|].
            eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 1 (ZArmsD.rc_okZ 0));
              [lia| exact RCB0| exact V9'| exact PRIME9| exact MEMI9'|].
            eapply TK. exact FRM9.
  Qed.

  Theorem compress_U : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI0 SCCr]. cbn [cells_size csize Nat.add] in SCCr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCCr) as [SO0 _]. cbn [cells_size csize Nat.add] in SO0.
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO0 by lia.
    clear SCCr.
    (* ---- the model: split off the accounting; the arm's own step is op_compress ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 1%N d) with (zstepD 1%N d).
    rewrite Z1. unfold ZArmsGen.op_compress.
    unfold arm_regsP. rewrite <- U1_ENTRY_arm. unfold wz in *.
    (* ==== t <- zget: both scratch buffers present ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind.
    cbn [fst snd]. rewrite T1, T2. cbn [negb andb].
    (* ==== + 0xdc8: the two NULL tests (never taken), stage_bytes's call ==== *)
    apply implM_prefix'.
    eapply (u1_s0 _ (ac_sp F) (A1 + 16) (A2 + 16) m FR fc);
      [lia| lia| clear - B1 B4 AH; lia| clear - G1 G4 AH; lia| exact MEMI| exact SI0| exact SO0| | |].
    - intros Z0. exfalso. clear - Z0 B1. lia.
    - intros _ Z0. exfalso. clear - Z0 G1. lia.
    - intros _ _. apply evt_done.
      (* ==== inb <- stage SC_IN K_RAW (the DU stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (STAGE F d st m c (ac_sp F) (A1 + 16) 0%nat K_RAW FR fc);
          [ exact AOK | exact MI | exact DI | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI0
          | clear - B1 B4 AH; lia | left; reflexivity
          | unfold STAGE_DEPTHP; clear - ALO; lia | lia
          | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3
                       & K03 & MF03 & DI3 & ILEN & IBY & SRCB3 & MU3 & WM3 & PR03).
      rewrite (MState.ret_pc_even U1_RET_STAGE) by (unfold U1_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      unfold STAGE_DEPTHP in MU3.
      set (n := zlength inb) in *.
      assert (NR : 0 <= n <= 8192) by (subst n; pose proof (zlength_nonneg' inb); zlen; lia).
      pose proof K03 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                         & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof (u8_pre_ofA hp F d3 st m3 c3 LA3 LBL3 AOK V3 REL3 WF3 CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & _ & PTOP3).
      pose proof REL3 as (F31 & F32 & F33 & F34 & F35 & F3rest).
      set (P := to_bytes (d_prog d)) in *.
      assert (PB3 : u8ro psegs m3 (mv_prog c3) P).
      { rewrite F31. unfold u8ro. subst P. rewrite <- J3P. exact PAY3. }
      assert (PRE3' : u8_pre (ac_sp F + 504) c3 P) by (subst P; rewrite <- J3P; exact PRE3).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF03); pose proof (mf_fe _ _ _ MF03); lia).
      assert (FOK3 : flag_ok c3).
      { pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
        pose proof (vw_bits _ WF3) as RB. pose proof (vw_nbits _ WF3) as RNB. unfold flag_ok. rewrite EB, ENB. lia. }
      assert (PCLE3 : mv_pc c3 <= mv_frame_end c3) by (destruct PRE3' as (_ & _ & _ & _ & _ & X & _); exact X).
      (* the dlen word SPF + 264 (the FIRST word of the UBSan line band), carried from m; the locals band, carried whole *)
      pose proof (rw_cells_split_CB psegs m (ac_sp F + P_S_OFF) [] 240 hl [] [8; 232]%nat SB3 ltac:(reflexivity)) as SBs.
      cbn [mk_CB_cells app] in SBs.
      lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
      pose proof (rw_cells_cb_words m (ac_sp F + P_S_OFF) [] 1 h0 [CB 232 h2] SBs) as SBw.
      cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
      set (w264 := zjunk _) in SBw.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [DLW SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
      unfold P_S_OFF in DLW, SH2. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia. clear SBw.
      assert (DLW3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]).
      { eapply rw_cells_transport; [exact DLW| exact MU3| exact WM3|]. unfold P_V_OFF. cbn. clear - B1 B4 CE ALO AL AH. lia. }
      assert (LOC3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]).
      { unfold P_LOCALS_OFF in SB4. eapply rw_cells_transport; [exact SB4| exact MU3| exact WM3|]. unfold P_V_OFF. cbn.
        clear - B1 B4 CE ALO AL AH. lia. }
      assert (SIN3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      assert (SOU3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO0| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - B1 B2 B3 B4 B5 CE ALO AL AH. lia. }
      (* the scratch blocks as m3's invariant names them: the same sc_in / sc_out payloads (the statics' cells) *)
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI3' SCC3r]. cbn [cells_size csize Nat.add] in SCC3r.
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3r) as [SO3' _]. cbn [cells_size csize Nat.add] in SO3'.
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO3' by lia. clear SCC3r.
      assert (IN1L3 : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
      assert (IN2L3 : In (p2', A2', 16400) (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L3) as (B1' & B2' & B3' & B4' & B5'). cbn in B1', B2', B3', B4', B5'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN2L3) as (G1' & G2' & G3' & G4' & G5'). cbn in G1', G2', G3', G4', G5'.
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIN3 SI3' ltac:(clear - B1 B4 AH; lia) ltac:(clear - B1' B4' AH; lia)) as EA. lia. }
      assert (A2E : A2' = A2).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SOU3 SO3' ltac:(clear - G1 G4 AH; lia) ltac:(clear - G1' G4' AH; lia)) as EA. lia. }
      subst A1' A2'. clear SI3' SO3'.
      pose proof (scr_last_sep st (ac_lb F) LA3 LBL3 LA03 m3 _ _ _ _ _ HP3 ELA3 ltac:(apply in_or_app; right; right; right; left; reflexivity)) as D12.
      cbn in D12.
      (* ==== the model up to the first flag: the lets (in_n, the bound), f1 <- dsl_flag ==== *)
      cbv beta zeta.
      eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
      pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (KF4 & RELf & WFf & K3f).
      rewrite J3P in KF4, RELf. fold P in KF4, RELf.
      pose proof (flagD_mf d3 PC3) as MF3f. pose proof (flagD_dinv d3 DI3) as DIf.
      destruct (flagD d3) as [f1 df1] eqn:EF4. cbn [fst snd] in KF4, RELf, WFf, K3f, MF3f, DIf |- *.
      set (cf1 := flag_vmc c3 P) in *.
      assert (PCf : d_pc df1 <= d_fe df1) by exact (mf_pcfe _ _ _ MF3f).
      assert (PREf : u8_pre (ac_sp F + 504) cf1 P) by exact (flag_pre_next _ c3 P PRE3').
      assert (FOKf : flag_ok cf1) by exact (flag_ok_next c3 P FOK3 PCLE3).
      (* ==== THE JOIN at + 0x22d8 (11-15 REST, P_compressO.v:226-243): the rest of the arm, over any dlen and V record there ==== *)
      lazymatch goal with
      | |- implM ?sg (bindD _ ?k _) ?stx ?Q
             (MS (mkR _ ?r2 ?r3 ?r4 ?r5 ?r6 ?r7 _ _ _ _ _ _ ?r14 ?r15 ?r16 ?r17 ?r18 ?r19 ?r20 ?r21 ?r22 ?r23 ?r24 ?r25 ?r26 ?r27 ?r28 ?r29 ?r30 ?r31)
                 ?FRx _ ?fcx None _ ?romx) =>
          assert (REST : forall (dl : Z) (d4 : DS) (c4 : vmc) (m4 : mem) (z1' z10' z11' z12' z13' : word),
                     0 <= dl <= 16384 ->
                     vm_rel hp (ac_pay F) (ac_cfg F) d4 c4 -> vm_wf d4 -> dkeep d3 d4 -> mf 0 d3 d4 -> dinv d4 ->
                     VAT psegs m4 (ac_sp F + 504) c4 -> u8ro psegs m4 (mv_prog c3) P -> mem_inv psegs m4 -> stk psegs m4 (ac_lo F) (ac_sp F) ->
                     munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)] m3 m4 ->
                     wmono psegs m3 m4 ->
                     u8_pre (ac_sp F + 504) c4 P -> flag_ok c4 ->
                     mv_prog c4 = mv_prog c3 -> mv_prog_len c4 = mv_prog_len c3 -> mv_arena c4 = mv_arena c3 -> mv_h c4 = mv_h c3 ->
                     implM sg (k dl d4) stx Q
                       (MS (mkR z1' r2 r3 r4 r5 r6 r7 (Z_to_bv 64 n) (Z_to_bv 64 dl) z10' z11' z12' z13' r14 r15 r16 r17
                                r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)
                           FRx (Z_to_bv 64 U1_MID) fcx None m4 romx))
      end.
      { intros dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4.
        cbv beta.
        assert (PC4 : d_pc d4 <= d_fe d4) by exact (mf_pcfe _ _ _ MF34).
        pose proof K34 as (K4P & _).
        (* ==== lv <- dsl_choice 11 (the model) ==== *)
        eapply (implMD_run_bind _ (choiceD 11)); [intros st0; apply dsl_choice_run|].
        pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UBV & REL4c & WF4c & K44c).
        rewrite K4P, J3P in UBV. fold P in UBV.
        pose proof (u8D_prstep d4) as PS4c.
        unfold choiceD.
        destruct (u8D d4) as [bch d4c] eqn:EU8. cbn [fst snd] in UBV, REL4c, WF4c, K44c, PS4c |- *.
        lazymatch goal with |- context [if (11 =? 0)%N then ?xa else ?xb] => change (if (11 =? 0)%N then xa else xb) with xb end.
        set (lv := (Z.to_N bch mod 11)%N) in *.
        set (c4c := set_pc c4 (u8_pc c4)) in *.
        assert (BCH : 0 <= bch < 256) by (rewrite UBV; apply u8_val_range).
        assert (ELV : -1 + Z.of_N lv = lvl11 (u8_val c4 P)).
        { subst lv. unfold lvl11. rewrite <- UBV. rewrite N2Z.inj_mod. rewrite Z2N.id by lia. change (Z.of_N 11) with 11. lia. }
        pose proof (prstep_mf _ _ PS4c PC4) as MF44c. pose proof (prstep_dinv _ _ PS4c PC4 DI4) as DI4c.
        assert (PC4c : d_pc d4c <= d_fe d4c) by exact (mf_pcfe _ _ _ MF44c).
        pose proof K44c as (K4cP & _).
        (* ==== f2 <- dsl_flag (the model) ==== *)
        eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
        pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d4c c4c REL4c WF4c) as (KF5 & REL5 & WF5 & K4c5).
        rewrite K4cP, K4P, J3P in KF5, REL5. fold P in KF5, REL5.
        pose proof (flagD_mf d4c PC4c) as MF4c5. pose proof (flagD_dinv d4c DI4c) as DI5.
        destruct (flagD d4c) as [f2 d5] eqn:EF5. cbn [fst snd] in KF5, REL5, WF5, K4c5, MF4c5, DI5 |- *.
        set (c5 := flag_vmc c4c P) in *.
        cbv beta zeta.
        assert (K45 : dkeep d4 d5) by (eapply dkeep_trans; [exact K44c| exact K4c5]).
        assert (MF45 : mf 0 d4 d5) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF44c| exact MF4c5| lia| lia]).
        (* the arm's own cells at m4 *)
        assert (DLW4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]) by (eapply rw_cells_transport; [exact DLW3| exact MU34| exact WM34| cbn; lia]).
        assert (SIN4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
        { eapply rw_cells_transport; [exact SIN3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
        assert (SOU4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply rw_cells_transport; [exact SOU3| exact MU34| exact WM34|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
        (* ==== + 0x22d8: dlen stored, the choice, the second flag, the call's arguments (the chain u1_mid) ==== *)
        apply implM_prefix'. unfold wz.
        eapply (u1_mid dsl_flag_spec_r2 _ (ac_sp F) (ac_lo F) dl (A1 + 16) (A2 + 16) c4 P (Z_to_bv 64 w264) m4);
          [ lia | lia | clear - DLR; lia | clear - B1 B4 AH; lia | clear - G1 G4 AH; lia
          | exact V4 | rewrite EPG4; exact PB4 | exact MI4 | exact PRE4 | exact FOK4 | exact ST4 | lia
          | rewrite EPG4, EPL4, F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia
          | exact DLW4 | exact SIN4 | exact SOU4 | | ].
        + (* ===== the flag set: compress2(sc_out, &dlen, sc_in, n, level) (made from the compress branch by               ) ===== *)
          exact (u1_c2_br F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV REL4c WF4c K44c PS4c BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4).
        + (* ===== the flag clear: compress(sc_out, &dlen, sc_in, n) ===== *)
          exact (u1_c1_br F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SB1 sc3 SB2 hl SB3 loc SB4 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE AAB AB47 INB WFC PRE PPOS PTOP RM1 RM2 RM3 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1L IN2L B1 B2 B3 B4 G1 G2 G3 G4 SI0 SO0 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m3 c3 MC3 EH3 EA3 K03 MF03 DI3 ILEN IBY SRCB3 MU3 WM3 PR03 NR J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE LA3 LBL3 errv3 V3 REL3 WF3 BAND3 CH3 SCR3 HP3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 MEMI3 ST3 AUX3 WFC3 PRE3 PTOP3 F31 F32 F33 F34 F35 F3rest PB3 PRE3' PC3 FOK3 PCLE3 DLW SH2 DLW3 LOC3 SIN3 SOU3 T13 T23 T33 T43 LA03 p1' p2' p3' p4' A3' A4' j1' j2' j3' J13 J23 ELA3 SCC3 J33 IN1L3 IN2L3 B2' B1' B3' B4' G2' G1' G3' G4' D12 f1 df1 EF4 KF4 RELf WFf K3f MF3f DIf PCf PREf FOKf dl d4 c4 m4 z1' z10' z11' z12' z13' DLR REL4 WF4 K34 MF34 DI4 V4 PB4 MI4 ST4 MU34 WM34 PRE4 FOK4 EPG4 EPL4 EAR4 EHV4 PC4 K4P bch d4c EU8 UBV REL4c WF4c K44c PS4c BCH ELV MF44c DI4c PC4c K4cP f2 d5 EF5 KF5 REL5 WF5 K4c5 MF4c5 DI5 K45 MF45 DLW4 SIN4 SOU4). }
      (* ==== + 0xdf4: compressBound, the first flag; then the join ==== *)
      pose proof (compressBound_small n ltac:(clear - NR; lia)) as [_ CBR].
      destruct f1.
      + (* ===== the flag set: dlen = min(compressBound(n), SC_OUT) (the model: ret bound) ===== *)
        apply implMD_ret_bind17.
        apply implM_prefix'. unfold wz.
        eapply (u1_head dsl_flag_spec_r2 compressBound_seg_r2 _ (ac_sp F) (ac_lo F) n c3 P m3 FR fc);
          [ lia | lia | clear - NR; lia | exact V3 | exact PB3 | exact MEMI3 | exact PRE3' | exact FOK3 | exact ST3 | lia
          | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | | ].
        * intros m4 q1 q10 q11 q12 q13 FV1 V4 PB4 MI4 ST4 MU34 WM34.
          apply evt_done.
          eapply (REST (cbound16 (Deflate.compressBound_m n)) df1 cf1 m4 q1 q10 q11 q12 q13);
            [ | exact RELf | exact WFf | exact K3f | exact MF3f | exact DIf | exact V4 | exact PB4 | exact MI4 | exact ST4
            | exact MU34 | exact WM34 | exact PREf | exact FOKf | reflexivity | reflexivity | reflexivity | reflexivity ].
          unfold cbound16. clear - CBR. destruct (Z.ltb_spec 16384 (Deflate.compressBound_m n)); lia.
        * intros m4 q1 q10 q11 q12 q13 FV0. intros. exfalso. rewrite FV0 in KF4. cbv [Z.b2z] in KF4. discriminate KF4.
      + (* ===== the flag clear: dlen <- dsl_bounded Lz SC_OUT (needs DU PA_a26: bounded_sim;               ports it) ===== *)
        apply implMD_bind_assoc17.
        eapply (implMD_run_bind _ (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|]. cbv beta zeta.
        pose proof K3f as (KfP & _).
        pose proof (bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT df1 cf1 RELf WFf) as (BB & RELb & WFb & Kfb).
        rewrite KfP, J3P in BB, RELb. fold P in BB, RELb.
        pose proof (boundedD_prstep SC_OUT df1) as PSb.
        destruct (boundedD SC_OUT df1) as [dlN db] eqn:EBb. cbn [fst snd] in BB, RELb, WFb, Kfb, PSb |- *.
        apply implMD_ret_bind17.
        apply implM_prefix'. unfold wz.
        eapply (u1_head dsl_flag_spec_r2 compressBound_seg_r2 _ (ac_sp F) (ac_lo F) n c3 P m3 FR fc);
          [ lia | lia | clear - NR; lia | exact V3 | exact PB3 | exact MEMI3 | exact PRE3' | exact FOK3 | exact ST3 | lia
          | rewrite F31, F32; clear - PTOP3 CE ALO AL; unfold zlength in *; lia | | ].
        * intros m4 q1 q10 q11 q12 q13 FV1. intros. exfalso. rewrite FV1 in KF4. cbv [Z.b2z] in KF4. discriminate KF4.
        * intros m4 q1 q10 q11 q12 q13 FV0 V4 PB4 MI4 ST4 MU34 WM34.
          apply evt_done.
          pose proof (u8_twice_u16 cf1 P) as [U16V U16C].
          assert (EDLm : (u8_val cf1 P + 256 * u8_val (set_pc cf1 (u8_pc cf1)) P) mod 16385 = Z.of_N dlN).
          { rewrite BB. unfold bounded_val, cap_clamp. rewrite U16V. reflexivity. }
          rewrite EDLm. rewrite U16C in V4.
          eapply (REST (Z.of_N dlN) db (set_pc cf1 (u16_pc cf1 P)) m4 q1 q10 q11 q12 q13).
          -- rewrite <- EDLm. pose proof (Z.mod_pos_bound (u8_val cf1 P + 256 * u8_val (set_pc cf1 (u8_pc cf1)) P) 16385 ltac:(lia)) as MB.
             clear - MB; lia.
          -- exact RELb.
          -- exact WFb.
          -- eapply dkeep_trans; [exact K3f| exact Kfb].
          -- replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF3f| exact (prstep_mf _ _ PSb PCf)| lia| lia].
          -- exact (prstep_dinv _ _ PSb PCf DIf).
          -- exact V4.
          -- exact PB4.
          -- exact MI4.
          -- exact ST4.
          -- exact MU34.
          -- exact WM34.
          -- exact (H_u16.u16_pre_next _ cf1 P PREf).
          -- unfold flag_ok in *; vmcbn; exact FOKf.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
  Optimize Proof.
  Qed.
End U_A01_core.

(* ===================================== PART D: the budget lift and the TOP ===================================== *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A01.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import zc_libDP_r2 keep_siteO_stmt_r2 note_siteG_r2 report_siteGP_r2
     dsl_flag_spec_r2 compressBound_seg_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section U_A01_top.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the 11-15 UBSan arm 1 laws (pkg D17b/DU/Sp/A1.v:63-79), r2 arm_machP field shapes (   ) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  (** the one-shot zlib entry points (A1.v:81) *)
  Hypothesis ZC : zc_libDU.
  (** the keep site (A1.v:83) *)
  Hypothesis KEEP : keep_siteO_stmt_r2_stmt librep hp.
  (** the stage site (R3 by name: 11-15 A_stageO.stage_siteP_stmt, used at w2 P_compressO.v:101; r2 sites/du/stage_siteP_stmt_r2) *)
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  (** stdio's __towrite (A1.v:85;    ) *)
  Hypothesis TW : towrite_stmt.
  (** the arm family has op_compress at index 1 (A1.v:87, P_compressO.v:104; R4) *)
  Hypothesis Z1 : zstepD 1%N = ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  (** the budget lift's two pure model facts at 1 (   ) *)
  Hypothesis BK1 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  Hypothesis BKK1 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 1%N.
  (** the R3 sites, by name *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  (** PART 1: the budget lift (   ), proved: the segment statement from the arm_stmtP-shaped core *)
  Theorem U_A01_of_core :
    arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N ->
    U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    intros CORE. unfold U_A01_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 1%N CORE) BK1 BKK1).
  Qed.

  (** THE SEGMENT U_A01: the fixed statement U_A01_stmt (D17b/DU/Tr2/Seg/U_A01.v =                ), from the core
      compress_U (PART C) through the budget lift U_A01_of_core *)
  Theorem U_A01_proof : U_A01_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    apply U_A01_of_core.
    eapply compress_U; eassumption.
  Qed.
End U_A01_top.
