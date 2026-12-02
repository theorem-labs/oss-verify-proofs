(*                       U_A09_proof.v, THE PROOF of target_run segment U_A09 = UBSan ARM 9 (OP_DEF_PRIME) on the frozen r2 build
   (api r2         , pin             api-driver.ubsan         , lps         ; vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv};
   statement D17b/DU/Tr2/Seg/U_A09.v: U_A09_stmt = arm_stmtPxB 9). Closed theorem: U_A09_proof (Section Arm9U, part U9Top).
   Port of the 11-15 plain arm 9 proof D17b/DP/Sp/P_dprimeO.v (dprime_O) and its stages (P_dprimeO_head, _r, _rs, _p, _n, _x):
   in the r2 UBSan pin dsl_step is INLINED in target_run (        UBSan section), so the walk has the plain shape; the UBSan pin
   calls dsl_u8 (x3) and dsl_hset out of line where plain inlines them.
   Parts, in this order (each with its own import block): U9Head (the machine pieces, symbol + offset: target_run+0x9a0 ..
   +0xab8, +0x18b8), U9Glue (generic     lemmas with their 11-15 sources, the relation steps u8_step / hset_step / exit_step over
   the published DU sites), U9Top (prime_tail, U_A09_core : arm_stmtP 9, U_A09_proof : U_A09_stmt).
   SECTION HYPOTHESES of U_A09_proof (        R1,    , R3,    ,    ,    ,    ), with their 11-15 sources:
     Z9 (P_dprimeO.v l.119); BK9, BKK9 (   , du/ArmBud_r2); TW (P_dprimeO.v l.111, the DU towrite_stmt);
     LR_FRAME, LR_VM, LR_KINDS, LR_HP_SOME (     arm_machP fields lr_frame, lr_vm, lr_kinds, lr_hp_some; P_dprimeO.v l.94-104);
     LR_DEF_UNUSED, LR_DEF_HN_CLEAR, LR_WORDS_APART (   , sites/LibRepDef_r2; P_dprimeO_r.v l.162-166, P_dprimeO_rs.v);
     want_def_site_stmtO_r2 (WD, P_dprimeO.v l.117), deflatePending_siteO_r2 (ZD l.113), deflateReset_siteO_r2,
     deflatePrime_siteO_r2 (ZD2 l.115), hset_siteA_r2 (11-15 UBSan D17b/DU/Sp/A_hset.v l.53), u8_pre_ofA_r2 (PA_lib.v l.73),
     minvc_step1240_r2 (P_dquery.v l.169), minvc_reframe_h_r2 (A_sitesHP.v l.126), note_siteG_r2 (A_noteGO.v l.74),
     tail_generic_r2, acct_from_tailK_r2 (P_tails.v, P_infO_lib.v l.185-261): all from                  (DU twins).
   Built modules used directly (   ): D17b/DU/Sp/U_u8 (dsl_u8_spec), D17b/DU/Tr2/Sp/PA_model (        ), D17b/DU/Sp/A9_lem,
   DU/Sp/A_deffU, DU/Sp/A9_zlines. Print Assumptions U_A09_proof: the 13 kernel primitives only. *)
(* ======== part U9Head.v ======== *)
(*                       the machine pieces of UBSan ARM 9 (OP_DEF_PRIME) INLINED in target_run on the r2 UBSan pin
   (api r2 fa6ddf48,             api-driver.ubsan; vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}). Port of 11-15
   D17b/DP/Sp/P_dprimeO_head.v (dp_s0 .. dp_s8) to the r2 UBSan code (symbol + offset), frame SPF (V = SPF + 504, hn word at
   SPF + 264, the two deflatePending outputs at SPF + 1152 / SPF + 1204). The UBSan pin calls dsl_u8 (three times) and
   dsl_hset out of line where plain inlines them:
     + 0x9a0  sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def                                  (u_s0)
     + 0x9b0  mv s0,a0 ; add a0,sp,504 ; jal dsl_u8                                                            (u_s1)
     + 0x9bc  mv s1,a0 ; add a0,sp,504 ; jal dsl_u8                                                            (u_s2)
     + 0x9c8  mv s2,a0 ; add a0,sp,504 ; jal dsl_u8                                                            (u_s3)
     + 0x9d4  sw zero,1152 ; sw zero,1204 ; li s10,2 ; bnez s0 | j + 0x18b8 ;
     + 0x9e8  mv s3,a0 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ; jal deflatePending                       (u_s4)
     + 0x9fc  lbu 265(sp) & 1 | lw 1152(sp) != 0 ? + 0xa10 mv a0,s0 ; jal deflateReset : the join + 0xa3c      (u_s5)
     + 0xa18  beqz a0 | j + 0x18b8 ; + 0xa20 ld a0,264 ; and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s0 ;
              mv a3,s0 ; jal dsl_hset (ra = the join + 0xa3c)                                                  (u_s6)
     + 0xa3c  bits = s1 mod 18 (clang's 57 >> 10) ; value = s3 << 8 | s2 ; the two outputs zeroed ;
              deflatePrime(s, bits, value)                                                                     (u_s7)
     + 0xa7c  mv s3,a0 ; deflatePending(s, &pend, &bits)                                                       (u_s8)
     + 0xa90  lw a5 ; lw a6 ; the format ; dsl_note(V, fmt, bits, value, rc, pend, pbits)                      (u_s9)
     + 0xab4  snez s10,s3 ; j + 0x18b8                                                                         (u_s10)
     + 0x18b8 ld s3,224(sp) (band B: the FNV basis) ; j + 0x2944 = the accounting tail                         (u_x) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U9_ENTRY : Z := (addr! (AddrU.f_target_run + 0x9a0)).       (** = P_ARM_ENTRY 9 *)
Definition U9_RET_WD : Z := (addr! (AddrU.f_target_run + 0x9b0)).      (** ra of the jal want_def *)
Definition U9_RET_U1 : Z := (addr! (AddrU.f_target_run + 0x9bc)).      (** ra of the first jal dsl_u8 *)
Definition U9_RET_U2 : Z := (addr! (AddrU.f_target_run + 0x9c8)).
Definition U9_RET_U3 : Z := (addr! (AddrU.f_target_run + 0x9d4)).
Definition U9_RET_PEND : Z := (addr! (AddrU.f_target_run + 0x9fc)).    (** ra of the first jal deflatePending *)
Definition U9_RET_RESET : Z := (addr! (AddrU.f_target_run + 0xa18)).   (** ra of the jal deflateReset *)
Definition U9_JOIN : Z := (addr! (AddrU.f_target_run + 0xa3c)).        (** the join = ra of the jal dsl_hset *)
Definition U9_RET_PRIME : Z := (addr! (AddrU.f_target_run + 0xa7c)).
Definition U9_RET_PEND2 : Z := (addr! (AddrU.f_target_run + 0xa90)).
Definition U9_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0xab4)).
Definition U9_X : Z := (addr! (AddrU.f_target_run + 0x18b8)).          (** ld s3,224(sp) ; j the accounting tail *)
Definition U9_WANT_DEF : Z := AddrU.f_want_def.
Definition U9_DSL_U8 : Z := AddrU.f_dsl_u8.
Definition U9_PENDING : Z := AddrU.f_deflatePending.
Definition U9_RESET : Z := AddrU.f_deflateReset.
Definition U9_HSET : Z := AddrU.f_dsl_hset.
Definition U9_PRIME : Z := AddrU.f_deflatePrime.
Definition U9_NOTE : Z := AddrU.f_dsl_note.
Definition U9_FMT : Z := AddrU.a_target_run_22.   (** "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n" *)

(** ---- small pure lemmas,      proved here under their 11-15 names (D17b/DP/Sp/P_dprimeO_head.v l.87-132) ---- *)
(** (P_dquery_head.land64_nzQ, restated: a nonzero rc read as a u64 is nonzero) *)
Lemma land64_nz9 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** [lbu 265(sp) ; andi 1] of the u64 hn: bit 8 (DEF_USED) as the stepper renders it *)
Lemma bit8_byte1P : forall h, 0 <= h ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr h 8))) 1 = (if Z.land h 256 =? 0 then 0 else 1).
Proof.
  intros h Hh. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia. change (2^1) with 2.
  rewrite (Z.mod_mod_divide (Z.shiftr h 8) 256 2) by (exists 128; reflexivity).
  rewrite Z.shiftr_div_pow2 by lia. rewrite <- (Z.testbit_spec' h 8) by lia.
  destruct (Z.testbit h 8) eqn:T; cbn [Z.b2z].
  - replace (Z.land h 256 =? 0) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. intros E.
    assert (X : Z.testbit (Z.land h 256) 8 = true) by (rewrite Z.land_spec, T; reflexivity). rewrite E in X. discriminate X.
  - replace (Z.land h 256 =? 0) with true; [reflexivity|]. symmetry. apply Z.eqb_eq. apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.bits_0. change 256 with (2^8). rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec 8 n) as [<-|NE]; [rewrite T; reflexivity| apply andb_false_r].
Qed.

(** [lw ; bnez] of a u32 cell: zero exactly when the value is *)
Lemma sx32_eqb0P : forall p, 0 <= p < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0) = bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0).
Proof.
  intros p Hp. destruct (Z.eq_dec p 0) as [->|NZ]; [rewrite (sx32_small 0) by lia; reflexivity|].
  assert (F1 : bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false).
  { destruct (bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  rewrite F1. clear F1. destruct (bv_eqb (sx32 (Z_to_bv 64 p)) (Z_to_bv 64 0)) eqn:E; [|reflexivity]. apply Fs.bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
  unfold sx32 in E. rewrite (unsigned_lit 0) in E by lia. rewrite !Z_to_bv_unsigned in E.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in E. change (2 ^ Z.of_N 32) with 4294967296 in E.
  change (2 ^ Z.of_N 64) with 18446744073709551616 in E. change (Z.div 4294967296 2) with 2147483648 in E.
  Z.div_mod_to_equations. lia.
Qed.

(** [andi a4,a0,-257] of a u64 *)
Lemma land_m257P : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

Lemma U9_ENTRY_arm : U9_ENTRY = P_ARM_ENTRY 9.
Proof. vm_compute. reflexivity. Qed.
Lemma U9_X_acct : (addr! (AddrU.f_target_run + 0x2944)) = P_ACCT.
Proof. vm_compute. reflexivity. Qed.

(** + 0x9a0: hn := 0 (the word at SP + 264) ; want_def(V, &hn) *)
Lemma u_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall m', munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold U9_ENTRY, U9_WANT_DEF, U9_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 264) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(** + 0x9b0: back from want_def (a0 = the stream word): s0 := it ; dsl_u8(V) *)
Lemma u_s1 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_U1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x10 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_DSL_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U9_RET_WD, U9_RET_U1, U9_DSL_U8 in *.
  zstep. zstep. zstep. exact K.
Qed.

(** + 0x9bc: back from the first dsl_u8 (a0 = the bits byte): s1 := it ; dsl_u8(V) *)
Lemma u_s2 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_U2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_DSL_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_U1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U9_RET_U1, U9_RET_U2, U9_DSL_U8 in *.
  zstep. zstep. zstep. exact K.
Qed.

(** + 0x9c8: back from the second dsl_u8 (a0 = the value's low byte): s2 := it ; dsl_u8(V) *)
Lemma u_s3 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_U3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_DSL_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_U2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U9_RET_U2, U9_RET_U3, U9_DSL_U8 in *.
  zstep. zstep. zstep. exact K.
Qed.

(** + 0x18b8: s3 := the FNV basis from band B (SPF + 224) ; j the accounting tail *)
Lemma u_x : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_X) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB (BC & BA & BB) K. unfold U9_X in *. rewrite <- U9_X_acct in K.
  unfold P_BANDB_OFF in BB. unfold const_cellsB in BB.
  zstep. zstep. exact K.
Qed.

(** + 0x9d4: back from the third dsl_u8 (a0 = the value's high byte): the two outputs zeroed ; s10 := 2 ; NULL: the exit
    + 0x18b8 | + 0x9e8 s3 := the high byte ; deflatePending(s, &pend = SP + 1152, &bits = SP + 1204) *)
Lemma u_s4 : forall (Q : machine_state -> Prop) (SP pv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C4 j1] -> rw_cells psegs m (SP + 1204) [C4 j2] ->
  (forall m', pv = 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_X) fc None m' (seg_rom psegs))) ->
  (forall m', pv <> 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9
                      (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 (SP + 1204)) x13 x14 x15 x16 x17
                      x18 x10 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_PENDING) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_U3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR MI F1 F2 KS KC. unfold U9_RET_U3, U9_RET_PEND, U9_PENDING, U9_X in *.
  pose proof (munch_refl [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,1152(sp) ; sw zero,1204(sp) ; li s10,2 ; bnez s0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j + 0x18b8 *) zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
    (* mv s3,a0 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ; jal deflatePending *)
    zstep. zstep. zstep. zstep. zstep.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.

(** + 0xa18: back from deflateReset (a0 = rc, as a u64): rc != 0 -> the exit + 0x18b8 (s10 is still 2) | + 0xa20
    dsl_hset(V, K_DEF = 3, s, s, hn & ~DEF_USED) with ra = the join + 0xa3c *)
Lemma u_s6 : forall (Q : machine_state -> Prop) (SP pv rcv hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= rcv < 2^64 -> 0 <= hnv < 2^64 -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (1 <= rcv ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_X) fc None m (seg_rom psegs))) ->
  (rcv = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U9_JOIN) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.land hnv (-257)))
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_HSET) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 rcv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_RESET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RR HR C264 K1 K0. unfold U9_RET_RESET, U9_X, U9_JOIN, U9_HSET in *.
  (* beqz a0 *)
  zstep. destruct (Z.eq_dec rcv 0) as [R0|R1].
  - subst rcv. br_t Br. try clear Br.
    (* ld a0,264(sp) ; and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s0 ; mv a3,s0 ; jal dsl_hset *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257P hnv HR). apply K0. reflexivity.
  - br_f Br. try clear Br. (* j + 0x18b8 *) zstep. apply K1. lia.
Qed.

(** + 0xa7c: back from deflatePrime (a0 = rc): s3 := rc ; deflatePending(s, &pend, &bits) *)
Lemma u_s8 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_PEND2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 (SP + 1204)) x13 x14 x15 x16 x17
                   x18 rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_PENDING) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_PRIME) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U9_RET_PRIME, U9_RET_PEND2, U9_PENDING in *.
  (* mv s3,a0 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ; jal deflatePending *)
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** + 0xa90: back from deflatePending: a5 := pend ; a6 := pbits (sign-extended u32 loads from the locals) ; the note's
    arguments (a1 = fmt, a2 = bits, a3 = value, a4 = rc) ; jal dsl_note *)
Lemma u_s9 : forall (Q : machine_state -> Prop) (SP pend pbits : Z) (bw vw rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
  rw_cells psegs m (SP + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m (SP + 1204) [C4 (Z_to_bv 64 pbits)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bw
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U9_FMT) bw vw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 pbits)) x17
                   vw rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 bw x10 x11 x12 x13 x14 x15 x16 x17
                   vw rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_PEND2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PR BR FP FB K. unfold U9_RET_PEND2, U9_RET_NOTE, U9_NOTE, U9_FMT in *.
  (* lw a5,1152(sp) ; lw a6,1204(sp) ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; mv a4,s3 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** + 0xab4: back from dsl_note: snez s10,s3 ; j + 0x18b8 (the exit with the arm's rc in s10) *)
Lemma u_s10 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_X) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rcz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U9_X, U9_RET_NOTE in *.
  (* snez s10,s3 ; j + 0x18b8 *)
  zstep.
  (* the r2 UBSan engine renders snez as (0 <? rcz mod 2^64) (11-15 plain: Z.land rcz (2^64 - 1)) *)
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    assert (P : 0 < rcz mod 18446744073709551616) by (clear - RC NE; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.

(** the byte the r2 UBSan engine reads at [lbu 265(sp)] from the hn word (CB 8 (le8 hn)): byte 1 of hn *)
Lemma lbu1_le8U : forall h, 0 <= h < 2^64 ->
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (le8 (Z_to_bv 64 h))))))) = bv_unsigned (Z_to_bv 8 (Z.shiftr h 8)).
Proof.
  intros h Hh. unfold le8, word_to_le_bytes. rewrite (unsigned_lit h) by lia.
  cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr h 8))) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

(** [lbu 265(sp) ; andi 1] of the u64 hn on the r2 UBSan engine: bit 8 (DEF_USED) *)
Lemma bit8_byte1U : forall h, 0 <= h < 2^64 ->
  Z.land (bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 1 (le8 (Z_to_bv 64 h)))))))) 1
  = (if Z.land h 256 =? 0 then 0 else 1).
Proof. intros h Hh. rewrite (lbu1_le8U h Hh). apply bit8_byte1P. lia. Qed.

(** the join's [bits = byte mod 18] on the r2 UBSan engine (clang's reciprocal 57 >> 10, then subw and zext.b): by the 256
    cases *)
Lemma mod18_u : forall b0, 0 <= b0 < 256 ->
  Z.land (bv_swrap 32 (b0 - (Z.shiftr ((Z.land b0 255 * 57) mod 18446744073709551616) 10 * 18) mod 18446744073709551616)
            mod 18446744073709551616) 255 = b0 mod 18.
Proof.
  intros b0 H.
  pose proof (byte_cases (fun b => Z.land (bv_swrap 32 (b - (Z.shiftr ((Z.land b 255 * 57) mod 18446744073709551616) 10 * 18)
                                                         mod 18446744073709551616) mod 18446744073709551616) 255 =? b mod 18)
                ltac:(vm_compute; reflexivity) b0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

(** + 0x9fc: back from deflatePending (a0 = rc, unused): (hn & DEF_USED) != 0 || pend != 0 -> + 0xa10 deflateReset(s)
    | the join + 0xa3c *)
Lemma u_s5 : forall (Q : machine_state -> Prop) (SP pv hnv pend : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= hnv < 2^64 -> 0 <= pend < 2^32 ->
  rw_cells psegs m (SP + 264) [CB 8 (le8 (Z_to_bv 64 hnv))] -> rw_cells psegs m (SP + 1152) [C4 (Z_to_bv 64 pend)] ->
  let need := (negb (Z.land hnv 256 =? 0) || negb (pend =? 0))%bool in
  (need = true ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_RESET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_RESET) fc None m (seg_rom psegs))) ->
  (need = false -> forall y10 : word,
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 y10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_JOIN) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_RET_PEND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HNR PDR C264 C1152 need KR KJ. unfold U9_RET_PEND, U9_RET_RESET, U9_RESET, U9_JOIN in *.
  (* lbu a0,265(sp) ; and a0,a0,1 ; bnez *)
  zstep. zstep. zstep.
  rewrite (bit8_byte1U hnv) by lia.
  destruct (Z.eqb_spec (Z.land hnv 256) 0) as [U0|U1].
  - (* DEF_USED clear: lw a0,1152(sp) ; beqz *)
    br_f B0. try clear B0.
    zstep. zstep. rewrite ?(sx32_eqb0P pend) by lia.
    destruct (Z.eq_dec pend 0) as [P0|P1].
    + (* pend = 0: the join, no reset *)
      subst pend. br_t B1. try clear B1.
      eapply KJ. unfold need. rewrite ?U0. reflexivity.
    + (* pend != 0: + 0xa10 mv a0,s0 ; jal deflateReset *)
      br_f B1. try clear B1. zstep. zstep.
      eapply KR. unfold need. rewrite (proj2 (Z.eqb_neq _ _) P1). rewrite orb_true_r. reflexivity.
  - (* DEF_USED set: + 0xa10 mv a0,s0 ; jal deflateReset *)
    br_t B0. try clear B0.
    zstep. zstep.
    eapply KR. unfold need. rewrite ?(proj2 (Z.eqb_neq _ _) U1). reflexivity.
Qed.

(** + 0xa3c: the join (direct, or dsl_hset's return): bits := s1 mod 18 ; value := s3 << 8 | s2 ; pend := 0 ; pbits := 0 ;
    deflatePrime(s, bits, value) *)
Lemma u_s7 : forall (Q : machine_state -> Prop) (SP pv b0 b1 b2 : Z) (w1 w2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C4 w1] -> rw_cells psegs m (SP + 1204) [C4 w2] ->
  (forall m', munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U9_RET_PRIME) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (b0 mod 18))
                      (Z_to_bv 64 pv) (Z_to_bv 64 (b0 mod 18)) (Z_to_bv 64 (b1 + 256 * b2)) x13 x14 x15 x16 x17
                      (Z_to_bv 64 (b1 + 256 * b2)) (Z_to_bv 64 b2) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U9_PRIME) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b0) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) (Z_to_bv 64 b2) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U9_JOIN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 B0R B1R B2R MI F1 F2 K. unfold U9_JOIN, U9_RET_PRIME, U9_PRIME in *.
  pose proof (munch_refl [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* zext.b ; li 57 ; mul ; li 18 ; sllw ; sw zero,1152 ; or ; srl ; mul ; subw ; zext.b ; sw zero,1204 ; mv ; mv ; mv ; jal *)
  do 16 zstep.
  rewrite (mod18_u b0 B0R). rewrite (u16_of_bytes b1 b2 B1R B2R).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 1152) _ |- _ => rename H into P1 end | idtac "noP1"];
    first [lazymatch goal with H : rw_cells psegs mx (SP + 1204) _ |- _ => rename H into P2 end | idtac "noP2"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  exact (K _ MU1 WM1 MI1 P1 P2).
Qed.

(* ======== part U9Glue.v ======== *)
(*                       the glue of the UBSan arm-9 top (r2 UBSan, vocabulary D17b/DU/Tr2): small generic lemmas restated
   by RULING     under their 11-15 names (sources named at each), and the relation steps of the arm over the published DU sites
   (minvc_step1240_r2, the built U_u8.dsl_u8_spec). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsD.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import minvc_step1240_r2 u8_pre_ofA_r2 hset_siteA_r2 minvc_reframe_h_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* image-free theme file: def_slot_set, LR_* *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** ** generic,     *)
(** the cps form of [implMD_bind] (11-15 D17b/DP/Sp/PA_fr_lib.implMD_bind_cps) *)
Lemma implMD_bind_cps : forall {A B : Type} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (d : DS) (s : PState) (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  implM psegs (mm d) s (fun r s' ms' => implM psegs (f (fst r) (snd r)) s' Q ms') ms -> implM psegs (bindD mm f d) s Q ms.
Proof. intros A B mm f d s Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H'. exact H'. Qed.

(** [presP] is transitive and monotone in the window (11-15 D17b/DP/Sp/P_fr_lib.v l.336, l.345) *)
Lemma presP_trans : forall {rc : runConstT} F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros rc F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma presP_mono : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros rc F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
  split; [exact H1|]. intros X. apply H2. apply HW. exact X.
Qed.

(** cells at / above SPF outside the window ride across a [presP] (11-15 D17b/DP/Sp/P_fr_lib.v l.404-411, the T of spriv_presP) *)
Lemma rw_cells_presP : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros rc F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
Qed.

(** a store footprint at / above SPF and inside the window gives [presP] (11-15 D17b/DP/Sp/PA_fr_lib.presP_armA's shape:
    the heap blocks and the image data lie below SPF) *)
Lemma presP_of_munchW : forall {rc : runConstT} F (Wn : Z -> Prop) W st L m m',
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall x, fst iv <= x < snd iv -> Wn x) W -> presP F Wn m m'.
Proof.
  intros rc F Wn W st L m m' HP AOK MU WM FW a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_P in *.
  assert (LOW : a < ac_sp F -> outside W a).
  { intros NA. clear MU. induction FW as [|[l h] W' [F1 F2] FW' IH]; cbn; [exact I|]. cbn in F1. split; [lia| exact IH]. }
  destruct HC as [[H1 H2]|[HC|[HC _]]].
  - clear MU LOW. induction FW as [|[l h] W' [F1 F2] FW' IH]; cbn; [exact I|].
    split; [intros R; apply H2; apply F2; cbn; exact R| exact IH].
  - apply LOW. destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & _). lia.
  - apply LOW. unfold GLOBALS_TOP in HC. lia.
Qed.

(** V's shape facts out of [VAT] (11-15 D17b/DP/Sp/P_fr_lib.v l.120) *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** the payload in the two vocabularies (11-15 D17b/DP/Sp/P_fr_lib.v l.201, l.211) *)
Lemma zbyte_at_to_bytes : forall prog i, Forall (fun b => 0 <= b < 256) prog -> 0 <= i -> zbyte_at (to_bytes prog) i = znth prog i.
Proof.
  intros prog i FB Hi. unfold zbyte_at, to_bytes, znth. rewrite nth_error_map.
  destruct (Z.ltb_spec i 0); [lia|].
  destruct (nth_error prog (Z.to_nat i)) as [b|] eqn:E; cbn.
  - rewrite (nth_error_nth _ _ _ E). pose proof (proj1 (Forall_forall _ _) FB _ (nth_error_In _ _ E)) as R. cbn in R.
    apply unsigned_lit8. exact R.
  - apply nth_error_None in E. rewrite nth_overflow by lia. reflexivity.
Qed.
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

(** a sub-range of a disjoint range is disjoint (11-15 D17b/DP/Sp/P_fr_lib.v l.58) *)
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> disjoint_from W A' n'.
Proof.
  intros W A n A' n' D H1 H2. induction W as [|[l h] W IH]; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

(** the constant bands ride across a footprint apart from [SPF + 48, SPF + 264) *)
Lemma pconsts_any_transport : forall {rc : runConstT} F W m m', PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BANDC_OFF) 216 -> PCONSTS_any F m'.
Proof.
  intros rc F W m m' (af & rp & BC & BA & BB) MU WM D. exists af, rp. unfold P_BANDC_OFF in D.
  split; [| split].
  - eapply rw_cells_transport; [exact BC| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D| |];
      unfold P_BANDC_OFF, const_cellsC; cbn [cells_size csize]; lia.
  - eapply rw_cells_transport; [exact BA| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D| |];
      unfold P_BAND_OFF, const_cells; cbn [cells_size csize]; lia.
  - eapply rw_cells_transport; [exact BB| exact MU| exact WM|]. eapply disjoint_from_sub; [exact D| |];
      unfold P_BANDB_OFF, const_cellsB; cbn [cells_size csize]; lia.
Qed.

(** reduction whitelist for the D-state and the cell record (11-15 D17b/DP/Sp/P_fr_lib.v l.89, dvcbn) *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t
       mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch set_pc fst snd].

(** ** the model's pc step on both sides *)
Lemma vm_rel_pc : forall {T H : Type} (hp : option H -> Z -> Prop) PAY CFG (d : dstate bptr T H) c x,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof.
  intros T H hp PAY CFG d c x R. unfold vm_rel in R |- *. dvcbn.
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
  repeat split; assumption.
Qed.

Lemma vm_wf_pc : forall {T H : Type} (d : dstate bptr T H) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros T H d x W Hx. destruct W. constructor; dvcbn; try assumption; lia. Qed.

Lemma dinv_pc : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof. intros d x D Hx. destruct D. constructor; dvcbn; try assumption. apply vm_wf_pc; assumption. Qed.

Lemma mf_pc : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x Hx. constructor; dvcbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Lemma set_pc_same : forall c, set_pc c (mv_pc c) = c.
Proof. intros c. destruct c. reflexivity. Qed.

(** ** the handle table under a re-file of one slot *)
Lemma Forall_set_nthN : forall {A} (P : A -> Prop) n l v, Forall P l -> P v -> Forall P (set_nthN n l v).
Proof.
  intros A P n l. revert n. induction l as [|x l IH]; intros n v F Pv; cbn; [constructor|].
  inversion F; subst. destruct (n =? 0)%N; constructor; auto.
Qed.
Lemma set_nthN_twice : forall {A} n (l : list A) a b, set_nthN n (set_nthN n l a) b = set_nthN n l b.
Proof.
  intros A n l. revert n. induction l as [|x l IH]; intros n a b; cbn; [reflexivity|].
  destruct (n =? 0)%N eqn:E; cbn; rewrite E; [reflexivity| f_equal; apply IH].
Qed.
Lemma nthN_In : forall {A} n (l : list A) d, (N.to_nat n < length l)%nat -> In (nthN n l d) l.
Proof.
  intros A n l. revert n. induction l as [|x l IH]; intros n d H; cbn in *; [lia|].
  destruct (N.eqb_spec n 0) as [->|NE]; [left; reflexivity| right; apply IH; lia].
Qed.
Lemma sd_h_twice : forall (d : DS) x y, sd_h (sd_h d x) y = sd_h d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma def_slot_set_twice : forall (d : DS) slot z ds n z' ds' n',
  def_slot_set (def_slot_set d slot z ds n) slot z' ds' n' = def_slot_set d slot z' ds' n'.
Proof. intros. unfold def_slot_set. dvcbn. rewrite set_nthN_twice. apply sd_h_twice. Qed.

Lemma nthN_set_nthN_same : forall {A} n (l : list A) v d, (N.to_nat n < length l)%nat -> nthN n (set_nthN n l v) d = v.
Proof.
  intros A n l. revert n. induction l as [|x l IH]; intros n v d H; cbn in *; [lia|].
  destruct (N.eqb_spec n 0) as [->|NE]; cbn; [reflexivity|]. try rewrite (proj2 (N.eqb_neq _ _) NE). apply IH. lia.
Qed.
Lemma set_nthN_nthN : forall {A} n (l : list A) d, (N.to_nat n < length l)%nat -> set_nthN n l (nthN n l d) = l.
Proof.
  intros A n l. revert n. induction l as [|x l IH]; intros n d H; cbn in *; [lia|].
  destruct (N.eqb_spec n 0) as [->|NE]; cbn; [reflexivity|]. try rewrite (proj2 (N.eqb_neq _ _) NE). f_equal. apply IH. lia.
Qed.
Lemma sd_h_same : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
(** re-filing a slot with the entry it already holds changes nothing *)
Lemma def_slot_set_same : forall (d : DS) slot z ds n, (N.to_nat slot < length (d_h d))%nat ->
  nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> def_slot_set d slot z ds n = d.
Proof. intros d slot z ds n L E. unfold def_slot_set. rewrite <- E, set_nthN_nthN by exact L. apply sd_h_same. Qed.
Lemma nthN_def_set : forall (d : DS) slot z ds n, (N.to_nat slot < length (d_h d))%nat ->
  nthN slot (d_h (def_slot_set d slot z ds n)) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |}.
Proof. intros d slot z ds n L. unfold def_slot_set. dvcbn. apply nthN_set_nthN_same. exact L. Qed.
Lemma def_set_h_len : forall (d : DS) slot z ds n, length (d_h (def_slot_set d slot z ds n)) = length (d_h d).
Proof. intros. unfold def_slot_set. dvcbn. apply length_set_nthN. Qed.

(** [dinv] of a D-state whose slot is re-filed as a K_DEF stream *)
Lemma dinv_def_set : forall (d : DS) slot z ds n, dinv d -> 0 <= n < 2^64 -> dinv (def_slot_set d slot z ds n).
Proof.
  intros d slot z ds n D Hn. unfold def_slot_set. destruct D as [DW DL DA DH0 DB DI]. destruct DW.
  constructor; dvcbn; try assumption.
  - constructor; dvcbn; try assumption.
    + rewrite length_set_nthN. assumption.
    + apply Forall_set_nthN; [assumption| cbn; unfold K_DEF; lia].
  - apply Forall_set_nthN; [assumption| cbn; unfold K_DEF; intros E; discriminate E].
  - apply Forall_set_nthN; [assumption| intros bs [E|E]; cbn in E; discriminate E].
Qed.

(** ** cells: a 4-byte junk chunk as a C4 word, two adjacent cell runs merged into one junk chunk, the empty run *)
Lemma junk4_C4 : forall bs : list byte, length bs = 4%nat -> cells_bytes [C4 (Z_to_bv 64 (bytes_le_to_Z bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. rewrite app_nil_r. unfold le4.
  assert (R : 0 <= bytes_le_to_Z bs < 2^64).
  { pose proof (bytes_le_to_Z_nonneg bs) as N. rewrite bytes_le_to_Z_le_val in *.
    pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R. rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.

Lemma cb4_c4 : forall m A (bs : list byte), rw_cells psegs m A [CB 4 bs] -> rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  eapply rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  rewrite (junk4_C4 bs L). cbn [cells_bytes cbytes app]. rewrite app_nil_r. reflexivity.
Qed.

Lemma rw_merge : forall m A cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2 ->
  rw_cells psegs m A [CB (cells_size cs1 + cells_size cs2) (cells_bytes (cs1 ++ cs2))].
Proof.
  intros m A cs1 cs2 H1 H2. pose proof (proj2 (Malloc_ifaceP.rw_cells_app psegs m A cs1 cs2) (conj H1 H2)) as H.
  eapply rw_cells_recast; [exact H| | |].
  - cbn. split; [| exact I]. destruct H as [[W _] _]. rewrite cells_bytes_length by exact W. apply cells_size_app.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - cbn [cells_size csize]. rewrite cells_size_app. lia.
Qed.

(** the hn word as the byte chunk the [lbu 265(sp)] read wants (11-15 PA_* rw_cells_C8_CB11's shape) *)
Lemma c8_cb8 : forall m A (w : word), rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
Qed.

(** the note's int / unsigned slots (11-15 PA_notemsg sx32_u32_low11 / sx32_i32_low11 and li17's shape) *)
Lemma mod64_32 : forall i, (i mod 18446744073709551616) mod 4294967296 = i mod 4294967296.
Proof. intros i. Z.div_mod_to_equations. lia. Qed.
Lemma lit_i32 : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. apply mod64_32. Qed.
Lemma sx32_lit32 : forall p, bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold sx32. rewrite lit_i32. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

Lemma rw_cells_nilU : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split; [split; [exact I|]|].
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

(** ** arm 9's model facts (11-15 D17b/DP/Sp/P_dprimeO_lib.v l.45-92 and D17b/DU/Sp/A9_lem.v l.42-113,    ) *)
Definition dprime_line9 (bits value rc pend pbits : Z) : list Z :=
  s"def_prime bits=" ++ sdecZ bits ++ s" val=" ++ sdecZ value ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
  ++ s" pbits=" ++ sdecZ pbits ++ nl.

Lemma dprime_line9_bytes : forall bits value rc pend pbits, Forall (fun ch => 0 <= ch < 256) (dprime_line9 bits value rc pend pbits).
Proof.
  intros. unfold dprime_line9, nl.
  repeat first [apply KitFacts.bytes_ok_sdecZ| apply KitFacts.bytes_ok_udecZ| apply KitFacts.bytes_ok_s| apply KitFacts.bytes_ok_nil
               | apply KitFacts.bytes_ok_app| apply KitFacts.bytes_ok_cons; [lia|]].
Qed.

(** the exit's s10 = (rc != 0) is the model's rc_okZ *)
Lemma rc_ok9 : forall r, (if r =? 0 then 0 else 1) = ZArmsD.rc_okZ r.
Proof. intros r. unfold ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

(** the model's bits: Z.of_N (choice 18) of a byte is the byte mod 18 *)
Lemma bits18_9 : forall b, 0 <= b < 256 -> b mod 18 = Z.of_N (Z.to_N b mod 18).
Proof. intros b Hb. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

(** on Z_STREAM_ERROR deflatePending reports 0 / 0 (the two cells the arm zeroed keep the model's values) *)
Lemma pend_err14 : forall ds rc p b, DeflateApi2.deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as _ <- <-; split; reflexivity|].
  lazymatch type of E with (if ?cnd then _ else _) = _ => destruct cnd end; injection E as E1 _ _; subst rc;
    unfold Z_BUF_ERROR, Z_STREAM_ERROR, Z_OK in *; discriminate.
Qed.

(** ** the relation steps of the arm over the published DU sites *)
Section Steps.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields lr_frame, lr_vm over the free librep *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis u8_pre_ofA_r2 : u8_pre_ofA_r2_stmt hp.
  Hypothesis minvc_step1240_r2 : minvc_step1240_r2_stmt librep hp.

  (** a store footprint at / above SPF + 264 (the S band, V, the locals) inside [SPF, SPF + P_SAVES_OFF): the relation at the
      same (d, c) when V is not touched *)
  Lemma minv_store : forall F (d : DS) st m m' (c : vmc) W,
    pactx_ok F -> MemInvPc librep hp F d st m c -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    Forall (fun iv : Z * Z => ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF) W ->
    disjoint_from W (ac_sp F + P_V_OFF) (Z.of_nat (cells_size (vcells c))) ->
    MemInvPc librep hp F d st m' c.
  Proof.
    intros F d st m m' c W AOK MC MU WM MI' FW DV.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold ARM_STACK_P in *.
    assert (DB : disjoint_from W (ac_sp F + P_BANDC_OFF) 216).
    { clear - FW. induction FW as [|[l h] W' [F1 F2] FW' IH]; cbn; [exact I|]. cbn in F1, F2. unfold P_S_OFF, P_BANDC_OFF in *. split; [lia| exact IH]. }
    assert (DS0 : disjoint_from W (ac_lo F) (ac_sp F - ac_lo F)).
    { clear - FW. induction FW as [|[l h] W' [F1 F2] FW' IH]; cbn; [exact I|]. cbn in F1, F2. unfold P_S_OFF in *. split; [lia| exact IH]. }
    eapply (minvc_step1240_r2 LR_FRAME LR_VM F d d st m m' W c c); try reflexivity.
    - exact AOK.
    - exact MC.
    - eapply pconsts_any_transport; [exact BAND| exact MU| exact WM| exact DB].
    - exact MU.
    - exact WM.
    - eapply Forall_impl; [| exact FW]. intros [l h] [F1 F2]. cbn in *. unfold P_S_OFF in *. lia.
    - exact MI'.
    - eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| exact DS0].
    - unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| exact DV].
    - exact REL.
    - exact WF.
  Qed.

  (** dsl_u8(V) from an arm at the model's dsl_u8: the built U_u8.dsl_u8_spec, the relation re-framed (minvc_step1240_r2) at the
      model's state with V's pc word moved on *)
  Lemma u8_step : forall F (d : DS) st m (c : vmc)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d -> d_pc d <= d_fe d ->
    implM psegs (@DslPrimD.dsl_u8 PState bptr DslZlib.zt DslZlib.zobj d) st
      (fun r st' ms' => exists (y11 y12 y13 : word) (m' : mem) (c' : vmc),
         ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst r)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20
                      x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegs)
         /\ st' = st /\ 0 <= fst r < 256 /\ MemInvPc librep hp F (snd r) st m' c' /\ pws c' = pws c
         /\ munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24)] m m' /\ wmono psegs m m'
         /\ dinv (snd r) /\ mf 0 d (snd r) /\ d_pc (snd r) <= d_fe (snd r) /\ d_h (snd r) = d_h d)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 U9_DSL_U8) fc None m (seg_rom psegs)).
  Proof.
    intros F d st m c x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK MC DI PCFE.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold ARM_STACK_P in *.
    destruct (u8_pre_ofA_r2 F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    unfold DslPrimD.dsl_u8. apply implMD_pure.
    eapply evt_mono.
    { unfold U9_DSL_U8. change AddrU.f_dsl_u8 with U_DSL_U8.
      eapply (dsl_u8_spec (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31); [exact V| | exact MEMI| exact PRE].
      unfold u8ro. rewrite E1. exact PAY. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & PB').
    assert (WB : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF) [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24)]).
    { constructor; [| constructor]. cbn. unfold P_V_OFF, P_SAVES_OFF. lia. }
    assert (BAND' : PCONSTS_any F m').
    { eapply pconsts_any_transport; [exact BAND| exact MU| exact WM|]. cbn. unfold P_V_OFF, P_BANDC_OFF. split; [lia| exact I]. }
    assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. cbn. unfold P_V_OFF. split; [lia| exact I]. }
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [GE|LT].
    - (* the frame is spent: (0, d), V unchanged in value *)
      assert (EV : u8_val c (to_bytes (d_prog d)) = 0).
      { unfold u8_val. rewrite E3, E5. replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      assert (EP : set_pc c (u8_pc c) = c).
      { unfold u8_pc. rewrite E3, E5. replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). rewrite <- E3. apply set_pc_same. }
      rewrite EP in V'. cbn [fst snd]. exists y11, y12, y13, m', c.
      split; [rewrite EV; reflexivity|]. split; [reflexivity|]. split; [lia|].
      split.
      { eapply (minvc_step1240_r2 LR_FRAME LR_VM F d d st m m' _ c c); try reflexivity;
          [exact AOK| exact MC| exact BAND'| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'| exact REL| exact WF]. }
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact DI|].
      split; [apply mf_refl; lia| split; [lia| reflexivity]].
    - (* a byte is left: (znth prog pc, sd_pc d (pc + 1)) *)
      assert (EV : u8_val c (to_bytes (d_prog d)) = znth (d_prog d) (d_pc d)).
      { unfold u8_val. rewrite E3, E5. replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia).
        apply zbyte_at_to_bytes; [exact (vw_prog _ WF)| pose proof (vw_cur _ WF); lia]. }
      assert (EP : set_pc c (u8_pc c) = set_pc c (d_pc d + 1)).
      { unfold u8_pc. rewrite E3, E5. replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
      rewrite EP in V'. cbn [fst snd].
      pose proof (vw_cur _ WF) as CUR.
      exists y11, y12, y13, m', (set_pc c (d_pc d + 1)).
      split; [rewrite EV; reflexivity|]. split; [reflexivity|].
      split; [rewrite <- EV; apply u8_val_range|].
      split.
      { eapply (minvc_step1240_r2 LR_FRAME LR_VM F d (sd_pc d (d_pc d + 1)) st m m' _ c (set_pc c (d_pc d + 1))); try reflexivity;
          [exact AOK| exact MC| exact BAND'| exact MU| exact WM| exact WB| exact MI'| exact ST'| exact V'
          | apply vm_rel_pc; exact REL| apply vm_wf_pc; [exact WF| lia]]. }
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
      split; [apply dinv_pc; [exact DI| lia]|].
      split; [apply mf_pc; lia| split; [dvcbn; lia| reflexivity]].
  Qed.

  (**      the arm_machP fields lr_kinds, lr_hp_some;      the K_DEF facts of LibRepDef_r2; the published DU sites *)
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.

  (** + 0xa38: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) after a Z_OK deflateReset (the stream at INIT / GZIP): the V-level
      site hset_siteA_r2, the scan's first hit from LR_WORDS_APART / lr_kinds, the relation re-packaged by minvc_reframe_h_r2 at
      the D-state with slot's n cleared (LR_DEF_HN_CLEAR) *)
  Lemma hset_step : forall F (d : DS) st m (c : vmc) (slot : N) z ds n
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} -> 0 <= n < 2^64 ->
    0 < nthN slot (pws c) 0 < 2^64 -> (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    evt psegs (fun ms' => exists (y5 y6 y7 y10 y15 y16 y17 : word) (m' : mem) (c' : vmc),
         ms' = MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 (Z_to_bv 64 K_DEF) (Z_to_bv 64 (nthN slot (pws c) 0))
                      (Z_to_bv 64 (nthN slot (pws c) 0)) (Z_to_bv 64 (Z.land n (Z.lnot DEF_USED))) y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegs)
         /\ MemInvPc librep hp F (def_slot_set d slot z ds (Z.land n (Z.lnot DEF_USED))) st m' c' /\ pws c' = pws c
         /\ munch [(ac_sp F + P_V_OFF + 192, ac_sp F + P_V_OFF + 576)] m m' /\ wmono psegs m m'
         /\ dinv (def_slot_set d slot z ds (Z.land n (Z.lnot DEF_USED))))
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + P_V_OFF)) (Z_to_bv 64 K_DEF) (Z_to_bv 64 (nthN slot (pws c) 0))
               (Z_to_bv 64 (nthN slot (pws c) 0)) (Z_to_bv 64 (Z.land n (Z.lnot DEF_USED))) x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 U9_HSET) fc None m (seg_rom psegs)).
  Proof.
    intros F d st m c slot z ds n x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK MC DI SLT NTH HNR PVR STAT.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold ARM_STACK_P in *.
    destruct (u8_pre_ofA_r2 F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof (vw_h_len _ WF) as HL.
    set (n' := Z.land n (Z.lnot DEF_USED)).
    assert (N'R : 0 <= n' < 2^64).
    { subst n'. change (Z.lnot DEF_USED) with (-257).
      assert (E : Z.land (Z.land n (-257)) (Z.ones 64) = Z.land n (-257)).
      { rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc, (Z.land_ones n 64) by lia.
        rewrite Z.mod_small by lia. reflexivity. }
      rewrite <- E, Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n' |}).
    (* the scan hits [slot] first: no earlier K_DEF slot holds the same word *)
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> nthN slot (pws c) 0).
    { intros j Hj Kj. apply (LR_WORDS_APART m d (pws c) LA LBL j slot LR); [lia| exact SLT| lia| |].
      - assert (INJ : In (nthN j (d_h d) h_empty) (d_h d)) by (apply nthN_In; lia).
        destruct (LR_KINDS m d (pws c) LA LBL _ LR INJ) as ((KD & _) & _).
        destruct (KD Kj) as (z0 & ds0 & E0). rewrite E0. discriminate.
      - rewrite NTH. cbn. discriminate. }
    eapply evt_mono.
    { unfold U9_HSET. change AddrU.f_dsl_hset with P_DSL_HSET_r2.
      eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d c slot e' (ac_sp F + P_V_OFF) (nthN slot (pws c) 0) n' m FR fc
                x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [ exact V | exact REL | exact WF | exact WFC | unfold P_V_OFF; clear - A16; Z.div_mod_to_equations; lia
        | unfold P_V_OFF; pose proof (@ATOP_lo rc); lia | unfold P_V_OFF, VSIZE, P_TR_FRAME in *; lia | exact MEMI | exact SLT | reflexivity
        | rewrite NTH; reflexivity | exact FIRST | reflexivity | apply LR_HP_SOME; exact PVR | lia | exact N'R | cbn; unfold K_DEF; lia ]. }
    intros ms' (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & V' & REL' & WFC' & PWS').
    set (c' := VmCells.set_h c (set_nth (N.to_nat slot) (mv_h c) (h_kind e', nthN slot (pws c) 0, n'))) in *.
    assert (DI' : dinv (def_slot_set d slot z ds n')) by (apply dinv_def_set; [exact DI| exact N'R]).
    exists y5, y6, y7, y10, y15, y16, y17, m', c'.
    split; [reflexivity|].
    split.
    { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d (def_slot_set d slot z ds n') st m m' _ c c' LA LBL errv);
        try reflexivity;
        [ exact V | exact REL | exact WF | exact CH | exact SCR | exact HP
        | rewrite PWS'; exact (LR_DEF_HN_CLEAR m d (pws c) LA LBL slot z ds n LR SLT NTH HNR STAT)
        | exact ALLOCINJ | exact SO | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact AUX
        | exact AOK
        | eapply pconsts_any_transport; [exact BAND| exact MU| exact WM|]; cbn; unfold P_V_OFF, P_BANDC_OFF; split; [lia| exact I]
        | exact MU | exact WM
        | constructor; [| constructor]; cbn; unfold P_V_OFF, P_LOCALS_OFF; lia
        | exact MI'
        | eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]; cbn; unfold P_V_OFF; split; [lia| exact I]
        | exact V' | exact REL' | exact (di_wf _ DI') ]. }
    split; [exact PWS'|]. split; [exact MU|]. split; [exact WM| exact DI'].
  Qed.

  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.

  (** + 0x18b8: the exit of the arm with its rc in s10 and the op in s5: s3 := the FNV basis, the accounting tail, the arm's
      post (acct_from_tailK_r2, tail_generic_r2) *)
  Lemma exit_step : forall F (k : N) (d d4 : DS) (m m4 : mem) st (c : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> (k < 28)%N -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F d4 st m4 c -> pscratch F m4 -> presP F (winArmP F) m m4 -> dinv d4 -> arm_frame d d4 -> frm0 fc ->
    evt psegs (arm_postP librep hp F k d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N k) rcv d4) st)
      (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N k)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rcv) (Z_to_bv 64 1) x28 x29 x30 x31)
          FR (Z_to_bv 64 U9_X) fc None m4 (seg_rom psegs)).
  Proof.
    intros F k d d4 m m4 st c rcv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      AOK KL NOK NLE NSK RCR MC PSC PRA DI AF FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & (af & rp & BAND) & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold ARM_STACK_P, P_TR_FRAME in *.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F k d d4 m m4 st c rcv AOK NOK NLE NSK RCR MC PSC PRA DI AF)
      as (WFC & V4 & MI4 & IMG & TOP & PRIME & TK).
    eapply (u_x _ (ac_sp F) (ac_k F) af rp m4 FR fc); [exact IMG| exact TOP| exact BAND|].
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c FR fc WFC m4 (Z.of_N k) rcv
              x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31);
      [lia| exact RCR| exact V4| exact PRIME| exact MI4|].
    exact (TK x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 (Z.of_N k)) (Z_to_bv 64 rcv) x28 x29 x30 x31 FR fc FRM).
  Qed.
End Steps.

(* ======== part U9Top.v ======== *)
(*                       THE TOP of UBSan ARM 9 (OP_DEF_PRIME) on the r2 UBSan pin: U_A09_stmt (D17b/DU/Tr2/Seg/U_A09.v,
   = arm_stmtPxB 9 over D17b/DU/Tr2/ArmStmtP). Port of 11-15 D17b/DP/Sp/P_dprimeO.v (dprime_O) and its stages (P_dprimeO_r,
   _rs, _p, _n, _x) to the r2 UBSan code (machine pieces: SegU09.U9Head; relation steps: SegU09.U9Glue). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef KitFacts ArmKitP BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A09.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.   (* the published DU PA_model (        ): mf / vnote facts *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU A9_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require A9_lem.   (* built in        reset14_pending0, pend_check14 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2
     deflatePrime_siteO_r2 hset_siteA_r2 u8_pre_ofA_r2 minvc_step1240_r2 minvc_reframe_h_r2 note_siteG_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Section Arm9U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields the walk uses, over the free librep / hp (11-15 P_dprimeO.v l.94-104: the laws of librepP) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  (**      the K_DEF facts (sites/LibRepDef_r2; 11-15 P_dprimeO_r.v l.162-166, P_dprimeO_rs.v l.201-230) *)
  Hypothesis LR_DEF_UNUSED : LR_DEF_UNUSED_stmt librep.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  (** the stdio write under dsl_note (11-15 P_dprimeO.v l.111;    ) *)
  Hypothesis TW : towrite_stmt.
  (** the shared sites (R3,      sites/du) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.          (* 11-15 WD, l.117 *)
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.        (* 11-15 ZD, l.113 *)
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.            (* 11-15 ZD2, l.115 *)
  Hypothesis deflatePrime_siteO_r2 : deflatePrime_siteO_r2_stmt librep hp.            (* 11-15 ZD2, l.115 *)
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.                                   (* 11-15 UBSan A_hset.v l.53 *)
  Hypothesis u8_pre_ofA_r2 : u8_pre_ofA_r2_stmt hp.                                   (* 11-15 PA_lib.v l.73 *)
  Hypothesis minvc_step1240_r2 : minvc_step1240_r2_stmt librep hp.                    (* 11-15 P_dquery.v l.169 *)
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.                  (* 11-15 A_sitesHP.v l.126 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                      (* 11-15 A_noteGO.v l.74 *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.                                  (* 11-15 P_tails.v *)
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.                  (* 11-15 P_infO_lib.v l.185-261 *)
  (** the model equation (11-15 P_dprimeO.v l.119) and the budget lift (   ) *)
  Hypothesis Z9 : zstepD 9%N = ZArmsGen.op_def_prime raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK9 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 9%N.
  Hypothesis BKK9 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 9%N.

  (** footprint arithmetic: a cell run apart from a footprint, a cell run outside a site's window *)
  Ltac dj := cbn [disjoint_from cells_size csize Nat.add Z.of_nat];
    unfold P_V_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_BANDC_OFF in *; try unfold VSIZE; repeat split; try exact I; lia.
  Ltac trc H MU WM := let H' := fresh in
    pose proof (rw_cells_transport psegs _ _ _ _ _ H MU WM ltac:(dj)) as H'; clear H; rename H' into H.
  Ltac kpc H PR := let H' := fresh in
    pose proof (rw_cells_presP _ _ _ _ _ _ H PR ltac:(lia) ltac:(cbn [cells_size csize Nat.add Z.of_nat]; lia)
                  ltac:(let a := fresh in let Ha := fresh in let HW := fresh in intros a Ha HW;
                        cbn [cells_size csize Nat.add Z.of_nat] in Ha;
                        unfold hnWinO_r2, winVP, P_V_OFF, P_PEND_OFF_r2, P_BITS_OFF_r2 in HW; lia)) as H';
    clear H; rename H' into H.
  (** a footprint at / above SPF inside the arm's window: one or two intervals *)
  Ltac fwin := let x := fresh in let Hx := fresh in intros x Hx;
    unfold winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF, P_LOCALS_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *; cbn in Hx; lia.
  Ltac fwh := cbn [fst snd]; unfold P_V_OFF, P_S_OFF, P_SAVES_OFF, P_LOCALS_OFF; split; [lia| fwin].
  Ltac fw1 := apply Forall_cons; [fwh| apply Forall_nil].
  Ltac fw2 := apply Forall_cons; [fwh| apply Forall_cons; [fwh| apply Forall_nil]].
  (** extend [presP F (winArmP F) m _] across a footprint (the relation [MC] before it gives the heap) *)
  Ltac prs1 F AOK PRA MC MU WM := let LA := fresh "LAx" in let LBL := fresh "LBLx" in let HP := fresh "HPx" in let P := fresh in
    let FW := fresh "FWx" in
    pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & _ & _ & HP & _);
    lazymatch type of MU with munch ?W _ _ =>
      assert (FW : Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall x, fst iv <= x < snd iv -> winArmP F x) W) by fw1 end;
    pose proof (presP_trans _ _ _ _ _ PRA (presP_of_munchW F (winArmP F) _ _ (LA ++ LBL) _ _ HP AOK MU WM FW)) as P;
    clear PRA HP FW; rename P into PRA.
  Ltac prs2 F AOK PRA MC MU WM := let LA := fresh "LAx" in let LBL := fresh "LBLx" in let HP := fresh "HPx" in let P := fresh in
    let FW := fresh "FWx" in
    pose proof MC as (LA & LBL & _ & _ & _ & _ & _ & _ & _ & HP & _);
    lazymatch type of MU with munch ?W _ _ =>
      assert (FW : Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall x, fst iv <= x < snd iv -> winArmP F x) W) by fw2 end;
    pose proof (presP_trans _ _ _ _ _ PRA (presP_of_munchW F (winArmP F) _ _ (LA ++ LBL) _ _ HP AOK MU WM FW)) as P;
    clear PRA HP FW; rename P into PRA.

  (** the note line's length (11-15 D17b/DP/Sp/P_dprimeO_lib.v l.54,    ) *)
  Lemma dprime_line9_len : forall bits value rcz pend pbits, 1 <= zlength (dprime_line9 bits value rcz pend pbits) <= 239.
  Proof.
    intros. unfold dprime_line9, zlength, nl. cbv delta [DslBytes.byte].
    pose proof (PA_model.sdecZ_length bits) as L1. pose proof (PA_model.sdecZ_length value) as L2. pose proof (PA_model.sdecZ_length rcz) as L3.
    pose proof (PA_model.udecZ_length pend) as L4. pose proof (PA_model.sdecZ_length pbits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
    generalize dependent (sdecZ bits). generalize dependent (sdecZ value). generalize dependent (sdecZ rcz).
    generalize dependent (udecZ pend). generalize dependent (sdecZ pbits). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.

  (** from the join + 0xa3c to the exit: deflatePrime, deflatePending, the model's hstore, the note, s10 := (rc != 0), the
      accounting tail (11-15 P_dprimeO_p, P_dprimeO_n, P_dprimeO_x): the relation at the D-state whose slot holds (z1, ds1) at n1 *)
  Lemma prime_tail : forall F (d : DS) (m : mem) st (d5 : DS) (mJ : mem) (cJ : vmc) (slot : N) (z1 : zstrm) (ds1 : deflate_state)
      (hn1 pv b0 b1 b2 : Z) scr sc2 sc3 (hw : word) h1 (j1 : word) l1 (j2 : word) (FRJ : bvmap 5 word) (fcJ : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> arm_room d ->
    mf 6 d d5 -> (slot < 16)%N -> 0 <= hn1 < 2^64 -> 0 < pv < 2^64 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    MemInvPc librep hp F (def_slot_set d5 slot z1 ds1 hn1) st mJ cJ -> dinv (def_slot_set d5 slot z1 ds1 hn1) ->
    nthN slot (pws cJ) 0 = pv ->
    (Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    (Deflate.deflateStateCheck ds1 = false -> ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    rw_cells psegs mJ (ac_sp F) [CB 48 scr] -> rw_cells psegs mJ (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs mJ (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs mJ (ac_sp F + 264) [C8 hw] -> rw_cells psegs mJ (ac_sp F + 272) [CB 232 h1] ->
    rw_cells psegs mJ (ac_sp F + 1152) [C4 j1] -> rw_cells psegs mJ (ac_sp F + 1156) [CB 48 l1] -> rw_cells psegs mJ (ac_sp F + 1204) [C4 j2] ->
    presP F (winArmP F) m mJ -> frm0 fcJ ->
    implM psegs
      ((let '(ds2, rc) := Api14.deflatePrime14_m ds1 (Z.of_N (Z.to_N b0 mod 18)) (b1 + 256 * b2) in
        let '(_, pending, pbits) := DeflateApi2.deflatePending14_m ds2 in
        bindD (ZArmsGen.hstore slot K_DEF (ZO_def z1 ds2) hn1)
          (fun _ => bindD (znote ps_so set_so_ps (dprime_line9 (Z.of_N (Z.to_N b0 mod 18)) (b1 + 256 * b2) rc pending pbits))
                          (fun _ => DslPrimD.ret (ZArmsD.rc_okZ rc)))) d5) st
      (fun r s' ms' => implM psegs (accountD (Z.of_N 9%N) (fst r) (snd r)) s'
                         (arm_postP librep hp F 9%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b0) x10 x11 x12
               x13 x14 x15 x16 x17 (Z_to_bv 64 b1) (Z_to_bv 64 b2) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 9%N))
               (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) x26
               (Z_to_bv 64 1) x28 x29 x30 x31)
          FRJ (Z_to_bv 64 U9_JOIN) fcJ None mJ (seg_rom psegs)).
  Proof.
    intros F d m st d5 mJ cJ slot z1 ds1 hn1 pv b0 b1 b2 scr sc2 sc3 hw h1 j1 l1 j2 FRJ fcJ
      y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31
      AOK NOK NLE NSK ROOM MF5 SLT HNR PVR B0R B1R B2R MCJ DIJ PWSJ PEND0 STAT0 SB0 SB1 SB2 HN S2 P1 LM P2 PRA FRMJ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof (@ATOP_lo rc) as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    pose proof (minv_store librep hp LR_FRAME LR_VM minvc_step1240_r2) as MSTORE.
    pose proof (exit_step librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2) as EXITS.
    set (dJ := def_slot_set d5 slot z1 ds1 hn1) in *.
    assert (HL5 : length (d_h d5) = 16%nat).
    { pose proof (vw_h_len _ (di_wf _ DIJ)) as X. unfold dJ in X. rewrite def_set_h_len in X. exact X. }
    assert (NTHJ : nthN slot (d_h dJ) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |})
      by (unfold dJ; apply nthN_def_set; lia).
    assert (PC5 : d_pc d5 <= d_fe d5) by exact (PA_model.mf_pcfe _ _ _ MF5).
    pose proof MCJ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMIJ & _).
    destruct (Api14.deflatePrime14_m ds1 (Z.of_N (Z.to_N b0 mod 18)) (b1 + 256 * b2)) as [ds2 prc] eqn:EPR.
    destruct (DeflateApi2.deflatePending14_m ds2) as [[prc2 pend2] pb2] eqn:EPD2.
    cbv beta iota zeta.
    rewrite <- (bits18_9 b0 B0R) in EPR |- *.
    (* ==== + 0xa3c: bits, value, the two outputs zeroed ; deflatePrime(s, bits, value) ==== *)
    apply implM_prefix.
    eapply (u_s7 _ (ac_sp F) pv b0 b1 b2 j1 j2 mJ FRJ fcJ); [lia| lia| clear - A16; Z.div_mod_to_equations; lia| exact B0R| exact B1R| exact B2R
      | exact MEMIJ| exact P1| exact P2|].
    intros m8 MU8 WM8 MI8 P1b P2b.
    assert (MC8 : MemInvPc librep hp F dJ st m8 cJ).
    { eapply MSTORE; [exact AOK| exact MCJ| exact MU8| exact WM8| exact MI8| |].
      - constructor; [| constructor; [| constructor]]; cbn; unfold P_S_OFF, P_SAVES_OFF; lia.
      - rewrite vcells_size. dj. }
    trc SB0 MU8 WM8. trc SB1 MU8 WM8. trc SB2 MU8 WM8. trc HN MU8 WM8. trc S2 MU8 WM8. trc LM MU8 WM8.
    prs2 F AOK PRA MCJ MU8 WM8.
    eapply evt_cut.
    { rewrite <- PWSJ. unfold U9_PRIME. change AddrU.f_deflatePrime with P_DEFLATEPRIME_r2.
      eapply (deflatePrime_siteO_r2 F dJ st m8 cJ slot z1 ds1 hn1 (b0 mod 18) (b1 + 256 * b2));
        [exact AOK| exact MC8| exact DIJ| exact SLT| exact NTHJ| pose proof (Z.mod_pos_bound b0 18); lia| lia| exact PEND0| exact STAT0
        | rewrite unsigned_lit by (unfold U9_RET_PRIME; cbn; lia); unfold U9_RET_PRIME; cbn; reflexivity| exact FRMJ]. }
    intros ms9 PO9. unfold dprime_postO in PO9. rewrite EPR in PO9.
    destruct PO9 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc9 & m9 & -> & FRM9 & RCR & MC9 & DI9 & PR89).
    unfold wz in *.
    rewrite (ret_pc_even U9_RET_PRIME) by (unfold U9_RET_PRIME; cbn; lia).
    kpc SB0 PR89. kpc SB1 PR89. kpc SB2 PR89. kpc HN PR89. kpc S2 PR89. kpc P1b PR89. kpc LM PR89. kpc P2b PR89.
    assert (INV : forall a, winVP F a -> winArmP F a) by (intros a Ha; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia).
    assert (INP : forall a, (ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4 \/ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4)
                  -> winArmP F a)
      by (intros a Ha; unfold winArmP, P_PEND_OFF_r2, P_BITS_OFF_r2, P_S_OFF, P_SAVES_OFF in *; lia).
    pose proof (presP_trans _ _ _ _ _ PRA (presP_mono _ _ _ _ _ INV PR89)) as PRA9. clear PRA.
    set (dK := def_slot_set dJ slot z1 ds2 hn1) in *.
    assert (NTHK : nthN slot (d_h dK) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})
      by (unfold dK; apply nthN_def_set; unfold dJ; rewrite def_set_h_len; lia).
    (* ==== + 0xa7c: s3 := rc ; deflatePending(s, &pend, &bits) ==== *)
    eapply u_s8.
    eapply evt_cut.
    { rewrite <- PWSJ. unfold U9_PENDING. change AddrU.f_deflatePending with P_DEFLATEPENDING_r2.
      eapply (deflatePending_siteO_r2 F dK st m9 cJ slot z1 ds2 hn1 (Z_to_bv 64 0) (Z_to_bv 64 0));
        [exact AOK| exact MC9| exact SLT| exact NTHK| exact P1b| exact P2b
        | rewrite unsigned_lit by (unfold U9_RET_PEND2; cbn; lia); unfold U9_RET_PEND2; cbn; reflexivity| exact FRM9]. }
    intros ms10 PO10. unfold dpd_postO in PO10. rewrite EPD2 in PO10.
    destruct PO10 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & fc10 & m10 & -> & FRM10 & RCR2 & PDR2 & PBR2
                      & MC10 & PC10 & BC10 & PR910x).
    assert (PR910 : presP F (fun a => ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4
                                      \/ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4) m9 m10)
      by (first [exact PR910x| exact (proj1 PR910x)]).
    clear PR910x. unfold wz in *.
    rewrite (ret_pc_even U9_RET_PEND2) by (unfold U9_RET_PEND2; cbn; lia).
    unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in PC10, BC10.
    assert (PC10' : rw_cells psegs m10 (ac_sp F + 1152) [C4 (Z_to_bv 64 pend2)]).
    { revert PC10. destruct (prc2 =? Z_STREAM_ERROR) eqn:EQ; intros PC10; [| exact PC10].
      apply Z.eqb_eq in EQ. destruct (pend_err14 ds2 prc2 pend2 pb2 EPD2 EQ) as [E1 _]. rewrite E1. exact PC10. }
    assert (BC10' : rw_cells psegs m10 (ac_sp F + 1204) [C4 (Z_to_bv 64 pb2)]).
    { revert BC10. destruct (prc2 =? Z_STREAM_ERROR) eqn:EQ; intros BC10; [| exact BC10].
      apply Z.eqb_eq in EQ. destruct (pend_err14 ds2 prc2 pend2 pb2 EPD2 EQ) as [_ E2]. rewrite E2. exact BC10. }
    clear PC10 BC10.
    kpc SB0 PR910. kpc SB1 PR910. kpc SB2 PR910. kpc HN PR910. kpc S2 PR910. kpc LM PR910.
    pose proof (presP_trans _ _ _ _ _ PRA9 (presP_mono _ _ _ _ _ INP PR910)) as PRA10. clear PRA9.
    apply evt_done.
    (* ==== the model's hstore: the D-state the arm's relation already holds ==== *)
    unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
    assert (EK : dK = def_slot_set d5 slot z1 ds2 hn1) by (unfold dK, dJ; apply def_slot_set_twice).
    rewrite EK in MC10, DI9.
    change (sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})) with (def_slot_set d5 slot z1 ds2 hn1).
    set (dL := def_slot_set d5 slot z1 ds2 hn1) in *.
    (* ==== + 0xa90: the note's arguments ; dsl_note(V, fmt, bits, value, rc, pend, pbits) ==== *)
    apply implM_prefix.
    eapply (u_s9 _ (ac_sp F) pend2 pb2 (Z_to_bv 64 (b0 mod 18)) (Z_to_bv 64 (b1 + 256 * b2)) (Z_to_bv 64 prc) m10);
      [lia| lia| exact PDR2| exact PBR2| exact PC10'| exact BC10'|].
    apply evt_done.
    eapply implMD_bind.
    { unfold U9_NOTE, U9_FMT. change AddrU.f_dsl_note with P_DSL_NOTE_r2.
      eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) dL st m10 cJ Printf_zfmts.ZF_def_prime_bits _
                [Printf_model.PA_i (b0 mod 18); Printf_model.PA_i (b1 + 256 * b2); Printf_model.PA_i prc; Printf_model.PA_u pend2;
                 Printf_model.PA_i pb2] AddrU.a_target_run_22 [] []);
        [ exact AOK | exact MC10 | apply rw_cells_nilU; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
        | cbn [u64s]; apply bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [args_static_r2 arg_static_r2 app];
          split; [split; [pose proof (Z.mod_pos_bound b0 18); lia| apply lit_i32]|];
          split; [split; [lia| apply lit_i32]|];
          split; [split; [lia| apply lit_i32]|];
          split; [split; [exact PDR2| rewrite sx32_lit32; apply Z.mod_small; lia]|];
          split; [split; [exact PBR2| apply sx32_lit32]| exact I]
        | unfold dprime_line9, nl; apply A9_zlines.zline_def_prime; [pose proof (Z.mod_pos_bound b0 18); lia| lia| lia| exact PDR2| exact PBR2]
        | vm_compute; reflexivity
        | apply dprime_line9_len
        | apply dprime_line9_bytes
        | first [unfold zlength; cbn; lia| match goal with |- ?G => idtac "G273" G end; fail 2]
        | pose proof (mf_out_bytes _ _ _ MF5); unfold dL, def_slot_set; dvcbn; lia
        | exact FRM10 ]. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR11 & fc11 & m11 & -> & FRM11 & Ed11
                      & MC11 & FRc11 & PR1011 & MU11 & WM11).
    cbn [snd] in Ed11. subst d11. cbn [snd] in MC11.
    unfold wz in *.
    rewrite (ret_pc_even U9_RET_NOTE) by (unfold U9_RET_NOTE; cbn; lia).
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    (* ==== + 0xab4: s10 := (rc != 0) ; + 0x18b8 the exit ==== *)
    eapply (u_s10 _ prc m11 FR11 fc11); [lia|].
    rewrite (rc_ok9 prc).
    kpc SB0 PR1011. kpc SB1 PR1011. kpc SB2 PR1011. kpc HN PR1011. kpc S2 PR1011. kpc PC10' PR1011. kpc LM PR1011. kpc BC10' PR1011.
    pose proof (presP_trans _ _ _ _ _ PRA10 (presP_mono _ _ _ _ _ INV PR1011)) as PRA11. clear PRA10.
    set (L9 := dprime_line9 (b0 mod 18) (b1 + 256 * b2) prc pend2 pb2) in *.
    assert (LL : 1 <= zlength L9 <= 239) by apply dprime_line9_len.
    assert (OB : d_out_bytes dL + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF5); unfold dL, def_slot_set; dvcbn; lia).
    assert (DI11 : dinv (vnote_d_r2 true L9 dL)) by exact (PA_model.vnote_d_dinv true L9 dL ltac:(lia) OB DI9).
    assert (AF11 : arm_frame d (vnote_d_r2 true L9 dL)).
    { apply (mf_arm_frame 7); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
      replace 7 with (6 + 0 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MF5
                                          | exact (PA_model.sd_h_mf d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}) PC5)
                                          | lia| lia]
                       | exact (PA_model.vnote_d_mf true L9 dL ltac:(lia) ltac:(unfold dL, def_slot_set; dvcbn; lia))| lia| lia]. }
    assert (PSC11 : pscratch F m11).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
      split; [exists scr; exact SB0|]. split; [exists sc2; exact SB1|]. split; [exists sc3; exact SB2|]. split.
      - eexists. pose proof (rw_merge m11 (ac_sp F + 264) [C8 hw] [CB 232 h1] HN) as M.
        cbn [cells_size csize Nat.add] in M. replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) in M by lia.
        exact (M S2).
      - eexists. pose proof (rw_merge m11 (ac_sp F + 1152) [C4 (Z_to_bv 64 pend2)] [CB 48 l1] PC10') as M1.
        cbn [cells_size csize Nat.add] in M1. replace (ac_sp F + 1152 + Z.of_nat 4) with (ac_sp F + 1156) in M1 by lia.
        specialize (M1 LM).
        pose proof (rw_merge m11 (ac_sp F + 1152) [CB 52 (cells_bytes ([C4 (Z_to_bv 64 pend2)] ++ [CB 48 l1]))] [C4 (Z_to_bv 64 pb2)] M1) as M2.
        cbn [cells_size csize Nat.add] in M2. replace (ac_sp F + 1152 + Z.of_nat 52) with (ac_sp F + 1204) in M2 by lia.
        exact (M2 BC10'). }
    eapply (EXITS F 9%N d (vnote_d_r2 true L9 dL) m m11 st11 _ (ZArmsD.rc_okZ prc));
      [exact AOK| lia| exact NOK| exact NLE| exact NSK
      | unfold ZArmsD.rc_okZ, DSL_OK, DSL_LIBERR; destruct (prc =? Z_OK); lia
      | exact MC11| exact PSC11| exact PRA11| exact DI11| exact AF11| exact FRM11].
  Qed.

  Theorem U_A09_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 9%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MC] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof (@ATOP_lo rc) as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    (* ---- the S band as [hn word ; 232 bytes], the locals as [C4 ; 48 bytes ; C4] ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB3 ltac:(reflexivity)) as S3s.
    cbn [mk_CB_cells app] in S3s.
    lazymatch type of S3s with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in S3s; set (h1 := b) in S3s end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h0 [CB 232 h1] S3s) as S3w.
    cbn [zcells zjunks app map] in S3w. clear S3s.
    lazymatch type of S3w with rw_cells _ _ _ (C8 (Z_to_bv 64 ?w) :: _) => set (w264 := w) in S3w end.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegs _ _ [_] _) S3w) as [HN0 S2_0].
    cbn [cells_size csize Nat.add] in S2_0. replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) in S2_0 by lia. clear S3w.
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 1152) [] 56 loc [] [4; 48; 4]%nat SB4 ltac:(reflexivity)) as S4s.
    cbn [mk_CB_cells app] in S4s.
    lazymatch type of S4s with rw_cells _ _ _ (CB 4 ?a :: CB 48 ?b :: CB 4 ?e :: _) =>
      set (l0 := a) in S4s; set (l1 := b) in S4s; set (l2 := e) in S4s end.
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegs _ _ [_] _) S4s) as [P1a S4r].
    pose proof (proj1 (Malloc_ifaceP.rw_cells_app psegs _ _ [_] _) S4r) as [LM0 P2a].
    cbn [cells_size csize Nat.add] in S4r, LM0, P2a.
    replace (ac_sp F + 1152 + Z.of_nat 4) with (ac_sp F + 1156) in LM0, P2a by lia.
    replace (ac_sp F + 1156 + Z.of_nat 48) with (ac_sp F + 1204) in P2a by lia.
    apply cb4_c4 in P1a. apply cb4_c4 in P2a. clear S4s S4r.
    (* ---- the model: the accounting split off; the arm's own step is op_def_prime ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 9%N d) with (zstepD 9%N d).
    rewrite Z9. unfold ZArmsGen.op_def_prime.
    unfold arm_regsP. rewrite <- U9_ENTRY_arm. unfold wz in *.
    (* ==== + 0x9a0: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix.
    eapply (u_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| clear - A16; Z.div_mod_to_equations; lia| | exact HN0|].
    { pose proof MC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _). exact MEMI. }
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    pose proof (minv_store librep hp LR_FRAME LR_VM minvc_step1240_r2) as MSTORE.
    pose proof (u8_step librep hp LR_FRAME LR_VM u8_pre_ofA_r2 minvc_step1240_r2) as U8S.
    pose proof (hset_step librep hp LR_FRAME LR_VM u8_pre_ofA_r2 LR_KINDS LR_HP_SOME LR_DEF_HN_CLEAR LR_WORDS_APART hset_siteA_r2
                  minvc_reframe_h_r2) as HSETS.
    pose proof (exit_step librep hp LR_FRAME LR_VM tail_generic_r2 acct_from_tailK_r2) as EXITS.
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply MSTORE; [exact AOK| exact MC| exact MU1| exact WM1| exact MI1| |].
      - constructor; [| constructor]. cbn. unfold P_S_OFF, P_SAVES_OFF. lia.
      - rewrite vcells_size. dj. }
    pose proof MC as (LA0 & LBL0 & errv0 & _ & _ & _ & _ & _ & _ & HP0 & _).
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_of_munchW F _ _ st (LA0 ++ LBL0)); [exact HP0| exact AOK| exact MU1| exact WM1|].
      constructor; [| constructor]. cbn. split; [lia|]. intros x Hx. unfold winArmP, P_S_OFF, P_SAVES_OFF. lia. }
    trc SB0 MU1 WM1. trc SB1 MU1 WM1. trc SB2 MU1 WM1. trc S2_0 MU1 WM1. trc P1a MU1 WM1. trc LM0 MU1 WM1. trc P2a MU1 WM1.
    (* ==== want_def(V, &hn = SPF + 264): the site ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1 & REL1 & WF1 & BAND1 & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1
                       & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1 & AUX1).
    eapply implMD_bind.
    { unfold U9_WANT_DEF. change AddrU.f_want_def with P_WANT_DEF_r2.
      eapply (want_def_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1| exact REL1| exact WF1| exact BAND1| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1
              | exact SO1| exact PAY1| exact CFG1| exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1
              | exact AUX1| exact ST1| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia
              | (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM
              | (match goal with |- ?G => idtac "UNSOLVED" G end; fail 2)]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR12 & DI2 & MF2 & HNC & WRES).
    unfold wz in *.
    rewrite (ret_pc_even U9_RET_WD) by (unfold U9_RET_WD; cbn; lia).
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    kpc SB0 PR12. kpc SB1 PR12. kpc SB2 PR12. kpc S2_0 PR12. kpc P1a PR12. kpc LM0 PR12. kpc P2a PR12.
    assert (PR02 : presP F (winArmP F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_mono; [| exact PR12]. intros a Ha.
      unfold hnWinO_r2, winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (exact (PA_model.mf_pcfe _ _ _ MF2)).
    (* ==== + 0x9b0: s0 := the stream word ; b <- dsl_choice 18 (the first dsl_u8) ==== *)
    apply implM_prefix. eapply u_s1. apply evt_done.
    apply implMD_bind_cps. unfold DslPrimD.dsl_choice.
    eapply implMD_bind; [eapply (U8S F d2 st2 m2 c2); [exact AOK| exact MC2| exact DI2| exact PC2]|].
    intros b0 d3 st3 ms3 (y11 & y12 & y13 & m3 & c3 & -> & -> & B0R & MC3 & PWS3 & MU3 & WM3 & DI3 & MF3 & PC3 & EH3).
    cbn [fst snd] in *. apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
    rewrite (ret_pc_even U9_RET_U1) by (unfold U9_RET_U1; cbn; lia).
    trc SB0 MU3 WM3. trc SB1 MU3 WM3. trc SB2 MU3 WM3. trc HN2 MU3 WM3. trc S2_0 MU3 WM3. trc P1a MU3 WM3. trc LM0 MU3 WM3. trc P2a MU3 WM3.
    rename PR02 into PRA. prs1 F AOK PRA MC2 MU3 WM3.
    (* ==== + 0x9bc: s1 := the bits byte ; value <- dsl_u16 (the second and third dsl_u8) ==== *)
    apply implM_prefix. eapply u_s2. apply evt_done.
    apply implMD_bind_cps. unfold DslPrimD.dsl_u16.
    eapply implMD_bind; [eapply (U8S F d3 st2 m3 c3); [exact AOK| exact MC3| exact DI3| exact PC3]|].
    intros b1 d4 st4 ms4 (z11 & z12 & z13 & m4 & c4 & -> & -> & B1R & MC4 & PWS4 & MU4 & WM4 & DI4 & MF4 & PC4 & EH4).
    cbn [fst snd] in *.
    rewrite (ret_pc_even U9_RET_U2) by (unfold U9_RET_U2; cbn; lia).
    trc SB0 MU4 WM4. trc SB1 MU4 WM4. trc SB2 MU4 WM4. trc HN2 MU4 WM4. trc S2_0 MU4 WM4. trc P1a MU4 WM4. trc LM0 MU4 WM4. trc P2a MU4 WM4.
    prs1 F AOK PRA MC3 MU4 WM4.
    apply implM_prefix. eapply u_s3. apply evt_done.
    eapply implMD_bind; [eapply (U8S F d4 st2 m4 c4); [exact AOK| exact MC4| exact DI4| exact PC4]|].
    intros b2 d5 st5 ms5 (u11 & u12 & u13 & m5 & c5 & -> & -> & B2R & MC5 & PWS5 & MU5 & WM5 & DI5 & MF5 & PC5 & EH5).
    cbn [fst snd] in *. apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
    rewrite (ret_pc_even U9_RET_U3) by (unfold U9_RET_U3; cbn; lia).
    trc SB0 MU5 WM5. trc SB1 MU5 WM5. trc SB2 MU5 WM5. trc HN2 MU5 WM5. trc S2_0 MU5 WM5. trc P1a MU5 WM5. trc LM0 MU5 WM5. trc P2a MU5 WM5.
    prs1 F AOK PRA MC4 MU5 WM5.
    assert (MF25 : mf 6 d d5).
    { replace 6 with (6 + 0 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF3| lia| lia]| exact MF4| lia| lia]| exact MF5| lia| lia]. }
    assert (PWS25 : pws c5 = pws c2) by (rewrite PWS5, PWS4, PWS3; reflexivity).
    pose proof MC5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI5 & _).
    cbv beta iota zeta. cbn [N.eqb].
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: DSL_SKIP ; + 0x9d4 the outputs zeroed, s10 := 2, + 0x18b8 the exit ===== *)
        assert (PV0 : pv = 0) by exact WRES. subst pv.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (u_s4 _ (ac_sp F) 0 _ _ m5 FR2 fc2); [lia| lia| clear - A16; Z.div_mod_to_equations; lia| lia| exact MEMI5| exact P1a| exact P2a| |].
        2:{ intros m' NZ. exfalso. lia. }
        intros m6 _ MU6 WM6 MI6 P1b P2b.
        assert (MC6 : MemInvPc librep hp F d5 st2 m6 c5).
        { eapply MSTORE; [exact AOK| exact MC5| exact MU6| exact WM6| exact MI6| |].
          - constructor; [| constructor; [| constructor]]; cbn; unfold P_S_OFF, P_SAVES_OFF; lia.
          - rewrite vcells_size. dj. }
        trc SB0 MU6 WM6. trc SB1 MU6 WM6. trc SB2 MU6 WM6. trc HN2 MU6 WM6. trc S2_0 MU6 WM6. trc LM0 MU6 WM6.
        prs2 F AOK PRA MC5 MU6 WM6.
        assert (PSC6 : pscratch F m6).
        { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
          split; [exists scr; exact SB0|]. split; [exists sc2; exact SB1|]. split; [exists sc3; exact SB2|]. split.
          - eexists. pose proof (rw_merge m6 (ac_sp F + 264) [C8 hw] [CB 232 h1] HN2) as M.
            cbn [cells_size csize Nat.add] in M. replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) in M by lia.
            exact (M S2_0).
          - eexists. pose proof (rw_merge m6 (ac_sp F + 1152) [C4 (Z_to_bv 64 0)] [CB 48 l1] P1b) as M1.
            cbn [cells_size csize Nat.add] in M1. replace (ac_sp F + 1152 + Z.of_nat 4) with (ac_sp F + 1156) in M1 by lia.
            specialize (M1 LM0).
            pose proof (rw_merge m6 (ac_sp F + 1152) [CB 52 (cells_bytes ([C4 (Z_to_bv 64 0)] ++ [CB 48 l1]))] [C4 (Z_to_bv 64 0)] M1) as M2.
            cbn [cells_size csize Nat.add] in M2. replace (ac_sp F + 1152 + Z.of_nat 52) with (ac_sp F + 1204) in M2 by lia.
            exact (M2 P2b). }
        eapply (EXITS F 9%N d d5 m m6 st2 c5 DSL_SKIP); [exact AOK| lia| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia
          | exact MC6| exact PSC6| exact PRA| exact DI5| eapply mf_arm_frame; [exact MF25| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
          | exact FRM2]. }
    (* ===== want_def gave the stream at pv ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    subst hw.
    assert (HL5 : length (d_h d5) = 16%nat) by exact (vw_h_len _ (di_wf _ DI5)).
    assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
      by (rewrite EH5, EH4, EH3; exact NTH2).
    assert (PWS5' : nthN slot (pws c5) 0 = pv) by (rewrite PWS25; exact PWS2).
    assert (INV : forall a, winVP F a -> winArmP F a) by (intros a Ha; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia).
    assert (INP : forall a, (ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4 \/ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4)
                  -> winArmP F a)
      by (intros a Ha; unfold winArmP, P_PEND_OFF_r2, P_BITS_OFF_r2, P_S_OFF, P_SAVES_OFF in *; lia).
    destruct (DeflateApi2.deflatePending14_m ds) as [[prc0 pend0] pb0] eqn:EPD0.
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
    cbv beta iota zeta.
    (* ==== + 0x9d4: the outputs zeroed, s10 := 2, s0 <> 0: s3 := the high byte ; deflatePending ==== *)
    apply implM_prefix.
    eapply (u_s4 _ (ac_sp F) pv _ _ m5 FR2 fc2); [lia| lia| clear - A16; Z.div_mod_to_equations; lia| lia| exact MEMI5| exact P1a| exact P2a
      | intros m' Z0; exfalso; lia |].
    intros m6 _ MU6 WM6 MI6 P1b P2b.
    assert (MC6 : MemInvPc librep hp F d5 st2 m6 c5).
    { eapply MSTORE; [exact AOK| exact MC5| exact MU6| exact WM6| exact MI6| |].
      - constructor; [| constructor; [| constructor]]; cbn; unfold P_S_OFF, P_SAVES_OFF; lia.
      - rewrite vcells_size. dj. }
    trc SB0 MU6 WM6. trc SB1 MU6 WM6. trc SB2 MU6 WM6. trc HN2 MU6 WM6. trc S2_0 MU6 WM6. trc LM0 MU6 WM6.
    prs2 F AOK PRA MC5 MU6 WM6.
    eapply evt_cut.
    { rewrite <- PWS5'. unfold U9_PENDING. change AddrU.f_deflatePending with P_DEFLATEPENDING_r2.
      eapply (deflatePending_siteO_r2 F d5 st2 m6 c5 slot z ds hnv (Z_to_bv 64 0) (Z_to_bv 64 0));
        [exact AOK| exact MC6| exact SLT| exact NTH5| exact P1b| exact P2b
        | rewrite unsigned_lit by (unfold U9_RET_PEND; cbn; lia); unfold U9_RET_PEND; cbn; reflexivity| exact FRM2]. }
    intros ms7 PO7. unfold dpd_postO in PO7. rewrite EPD0 in PO7.
    destruct PO7 as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & fc7 & m7 & -> & FRM7 & RCR0 & PDR0 & PBR0
                     & MC7 & PC7 & BC7 & PR67x).
    assert (PR67 : presP F (fun a => ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4
                                     \/ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4) m6 m7)
      by (first [exact PR67x| exact (proj1 PR67x)]).
    clear PR67x. unfold wz in *.
    rewrite (ret_pc_even U9_RET_PEND) by (unfold U9_RET_PEND; cbn; lia). rewrite PWS5'.
    unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in PC7, BC7.
    assert (PC7' : rw_cells psegs m7 (ac_sp F + 1152) [C4 (Z_to_bv 64 pend0)]).
    { revert PC7. destruct (prc0 =? Z_STREAM_ERROR) eqn:EQ; intros PC7; [| exact PC7].
      apply Z.eqb_eq in EQ. destruct (pend_err14 ds prc0 pend0 pb0 EPD0 EQ) as [E1 _]. rewrite E1. exact PC7. }
    clear PC7.
    kpc SB0 PR67. kpc SB1 PR67. kpc SB2 PR67. kpc HN2 PR67. kpc S2_0 PR67. kpc LM0 PR67.
    pose proof (presP_trans _ _ _ _ _ PRA (presP_mono _ _ _ _ _ INP PR67)) as PRA7. clear PRA.
    pose proof MC7 as (LA7 & LBL7 & _ & _ & _ & _ & _ & _ & _ & _ & LR7 & _).
    (* ==== + 0x9fc: (hn & DEF_USED) != 0 || pend != 0 ? ==== *)
    eapply (u_s5 _ (ac_sp F) pv hnv pend0 m7); [lia| lia| exact HNR| exact PDR0| apply c8_cb8; exact HN2| exact PC7'| |].
    2:{ (* ===== neither: the join, no reset ; the model's state at d5 ===== *)
        intros NF y10. cbv zeta in NF. change 256 with DEF_USED in NF.
        apply evt_done. rewrite NF. cbv beta iota zeta. rewrite Z.eqb_refl. cbn [negb]. cbv beta iota zeta.
        change DEF_USED with 256 in NF.
        apply orb_false_iff in NF as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
        apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
        rewrite <- (def_slot_set_same d5 slot z ds hnv ltac:(lia) NTH5) in MC7, DI5.
        eapply (prime_tail F d m st2 d5 m7 c5 slot z ds hnv pv b0 b1 b2);
          [ exact AOK | exact NOK | exact NLE | exact NSK | exact ROOM | exact MF25 | exact SLT | exact HNR | exact PVP
          | exact B0R | exact B1R | exact B2R | exact MC7 | exact DI5 | exact PWS5'
          | intros CHK; exact (A9_lem.pend_check14 ds prc0 pend0 pb0 EPD0 CHK PZ0)
          | intros _; rewrite (def_slot_set_same d5 slot z ds hnv ltac:(lia) NTH5) in MC7;
            exact (LR_DEF_UNUSED m7 d5 (pws c5) LA7 LBL7 slot z ds hnv LR7 SLT NTH5 UZ)
          | exact SB0 | exact SB1 | exact SB2 | exact HN2 | exact S2_0 | exact PC7' | exact LM0 | exact BC7 | exact PRA7 | exact FRM7 ]. }
    (* ===== DEF_USED or pending output: deflateReset ===== *)
    intros NT. cbv zeta in NT. change 256 with DEF_USED in NT.
    apply evt_done. rewrite NT. cbv beta iota zeta.
    apply implM_prefix.
    eapply evt_cut.
    { rewrite <- PWS5'. unfold U9_RESET. change AddrU.f_deflateReset with P_DEFLATERESET_r2.
      eapply (deflateReset_siteO_r2 F d5 st2 m7 c5 slot z ds hnv);
        [exact AOK| exact MC7| exact DI5| exact SLT| exact NTH5
        | rewrite unsigned_lit by (unfold U9_RET_RESET; cbn; lia); unfold U9_RET_RESET; cbn; reflexivity| exact FRM7]. }
    intros ms8 PO8. unfold dreset_postO in PO8. rewrite ER in PO8.
    destruct PO8 as (p0 & p1 & p2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & fc8 & m8 & -> & FRM8 & RRC & MC8 & DI8 & PR78).
    unfold wz in *.
    rewrite (ret_pc_even U9_RET_RESET) by (unfold U9_RET_RESET; cbn; lia). rewrite PWS5'.
    kpc SB0 PR78. kpc SB1 PR78. kpc SB2 PR78. kpc HN2 PR78. kpc S2_0 PR78. kpc PC7' PR78. kpc LM0 PR78. kpc BC7 PR78.
    pose proof (presP_trans _ _ _ _ _ PRA7 (presP_mono _ _ _ _ _ INV PR78)) as PRA8. clear PRA7.
    set (dR := def_slot_set d5 slot (zr_strm zr) dsr hnv) in *.
    assert (AF8 : mf 6 d dR).
    { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF25| exact (PA_model.sd_h_mf d5 _ PC5)| lia| lia]. }
    rewrite <- (Z_to_bv_mod64' (zr_rc zr)).
    eapply (u_s6 _ (ac_sp F) pv (zr_rc zr mod 18446744073709551616) hnv m8); [lia| lia| apply Z.mod_pos_bound; lia| exact HNR| exact HN2| |].
    - (* ===== rc != 0: the model files the reset stream at the OLD n ; DSL_SKIP ; the exit with s10 = 2 ===== *)
      intros RC1.
      assert (RCN : zr_rc zr <> Z_OK) by (unfold Z_OK; intros E0; rewrite E0 in RC1; cbn in RC1; lia).
      apply evt_done. rewrite (proj2 (Z.eqb_neq _ _) RCN). cbn [negb]. cbv beta iota zeta.
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      change (sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hnv |})) with dR.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (PSC8 : pscratch F m8).
      { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
        split; [exists scr; exact SB0|]. split; [exists sc2; exact SB1|]. split; [exists sc3; exact SB2|]. split.
        - eexists. pose proof (rw_merge m8 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)] [CB 232 h1] HN2) as M.
          cbn [cells_size csize Nat.add] in M. replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) in M by lia.
          exact (M S2_0).
        - eexists. pose proof (rw_merge m8 (ac_sp F + 1152) [C4 (Z_to_bv 64 pend0)] [CB 48 l1] PC7') as M1.
          cbn [cells_size csize Nat.add] in M1. replace (ac_sp F + 1152 + Z.of_nat 4) with (ac_sp F + 1156) in M1 by lia.
          specialize (M1 LM0).
          lazymatch type of BC7 with rw_cells _ _ _ [C4 ?w] =>
            pose proof (rw_merge m8 (ac_sp F + 1152) [CB 52 (cells_bytes ([C4 (Z_to_bv 64 pend0)] ++ [CB 48 l1]))] [C4 w] M1) as M2 end.
          cbn [cells_size csize Nat.add] in M2. replace (ac_sp F + 1152 + Z.of_nat 52) with (ac_sp F + 1204) in M2 by lia.
          exact (M2 BC7). }
      eapply (EXITS F 9%N d dR m m8 st2 c5 DSL_SKIP); [exact AOK| lia| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia
        | exact MC8| exact PSC8| exact PRA8| exact DI8| eapply mf_arm_frame; [exact AF8| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact FRM8].
    - (* ===== rc == 0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED), the join, the prime tail ===== *)
      intros RC0.
      assert (RCZ : zr_rc zr = 0) by (clear - RC0 RRC; Z.div_mod_to_equations; lia).
      apply evt_done. rewrite RCZ. cbn [Z.eqb negb]. change (0 =? Z_OK) with true. cbn [negb]. cbv beta iota zeta.
      assert (NTHR : nthN slot (d_h dR) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hnv |})
        by (unfold dR; apply nthN_def_set; lia).
      assert (STR : ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
      { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. exact (X RCZ). }
      apply implM_prefix.
      eapply evt_cut.
      { rewrite <- PWS5'. change (-257) with (Z.lnot DEF_USED).
        eapply (HSETS F dR st2 m8 c5 slot (zr_strm zr) dsr hnv); [exact AOK| exact MC8| exact DI8| exact SLT| exact NTHR| exact HNR
          | rewrite PWS5'; exact PVP| exact STR]. }
      intros ms9 (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m9 & c9 & -> & MC9 & PWS9 & MU9 & WM9 & DI9).
      rewrite (ret_pc_even U9_JOIN) by (unfold U9_JOIN; cbn; lia). rewrite PWS5'.
      apply evt_done.
      trc SB0 MU9 WM9. trc SB1 MU9 WM9. trc SB2 MU9 WM9. trc HN2 MU9 WM9. trc S2_0 MU9 WM9. trc PC7' MU9 WM9. trc LM0 MU9 WM9. trc BC7 MU9 WM9.
      prs1 F AOK PRA8 MC8 MU9 WM9.
      unfold dR in MC9, DI9. rewrite def_slot_set_twice in MC9, DI9.
      eapply (prime_tail F d m st2 d5 m9 c9 slot (zr_strm zr) dsr (Z.land hnv (Z.lnot DEF_USED)) pv b0 b1 b2);
        [ exact AOK | exact NOK | exact NLE | exact NSK | exact ROOM | exact MF25 | exact SLT
        | change (Z.lnot DEF_USED) with (-257);
          assert (E : Z.land (Z.land hnv (-257)) (Z.ones 64) = Z.land hnv (-257))
            by (rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc, (Z.land_ones hnv 64) by lia;
                rewrite Z.mod_small by lia; reflexivity);
          rewrite <- E, Z.land_ones by lia; apply Z.mod_pos_bound; lia
        | exact PVP | exact B0R | exact B1R | exact B2R | exact MC9 | exact DI9 | rewrite PWS9; exact PWS5'
        | intros _; exact (A9_lem.reset14_pending0 _ _ _ _ ER RCZ)
        | intros _; exact STR
        | exact SB0 | exact SB1 | exact SB2 | exact HN2 | exact S2_0 | exact PC7' | exact LM0 | exact BC7 | exact PRA8 | exact FRM8 ].
  Qed.

  (** THE ROW: U_A09_stmt = arm_stmtPxB 9, from the core by the x form (ArmStmtP.arm_stmtPx_of) and the budget lift
      (sites/du/ArmBud_r2.arm_stmtPxB_of0 with BK9, BKK9: RULING    ) *)
  Theorem U_A09_proof : U_A09_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A09_stmt.
    apply (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 9%N); [| exact BK9| exact BKK9].
    apply arm_stmtPx_of. exact U_A09_core.
  Qed.
End Arm9U.
