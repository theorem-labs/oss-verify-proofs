(*                      (api r2         , UBSAN pin            , lps         ): the MACHINE PIECES of ARM 15 (OP_INF_RESET)
   inlined in the r2 UBSan target_run (D17b/DU/Tr2/ArmStmtP internal-label form: entry P_ARM_ENTRY 15 = target_run+0xc98,
   exit through the shared accounting tail P_ACCT = target_run+0x2944). Port of the 11-15 D17b/DP/Sp/P_resetO_head.v
   (op15_s0 / op15_s1 / op15_r2 / op15_r2back / op15_hsjoin / op15_note / op15_r0back / op15_post) to the r2 UBSan code:
   dsl_u8 and dsl_hset are CALLS here (the plain pins inline them), dsl_choice(V, 2) is [dsl_u8 ; and 1] (r2 dsl.c
   l.1229-1247: no inflateResetKeep), the hn slot is SPF+264 and V is SPF+504.
   r2 UBSan listing (             ubsan target_run,                from target_run+0xc98 to target_run+0x29a0):
     +0xc98  sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_inf                              (u15_s0)
     +0xca8  mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 ; bnez s1 ; NULL: +0x2178 li s10,2 ; j P_ACCT ;
             +0xcbc lbu a1,264(sp) ; and s0,a0,1 ; add s2,a1,-64 ; beqz s0 ; which 0: mv a0,s1 ; jal inflateReset ;
             which 1: j +0x1e14                                                                          (u15_s1)
     +0x1e14 dsl_u8 ; and s3,a0,7 ; dsl_u8 ; (a0 mod 5 by 205/1024) ; the md cases at +0x1e48 / +0x23e0 / +0x280c /
             +0x2814 ; +0x2818 mv a0,s1 ; mv a1,s3 ; jal inflateReset2                                    (u15_r2)
     +0x2824 mv s4,a0 ; bnez a0 -> +0x284c ; rc = 0: add a4,s3,64 ; add a0,sp,504 ; li a1,4 ; mv a2,s1 ; mv a3,s1 ;
             jal dsl_hset                                                                                  (u15_r2back)
     +0x2844 li s4,0 ; mv s2,s3                                                                             (u15_hsback)
     +0x284c auipc/add a1 = fmt ; add a0,sp,504 ; mv a2,s0 ; mv a3,s2 ; mv a4,s4 ; jal dsl_note               (u15_note)
     +0xcd8  mv s4,a0 ; j +0x284c                                                                           (u15_r0back)
     +0x2868 snez s10,s4 ; j +0x18b4 ; li s4,8 ; ld s3,224(sp) (the FNV basis, band B) ; j P_ACCT              (u15_post)
   Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Exec Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U15_ENTRY   : Z := (addr! (AddrU.f_target_run + 0xc98)).    (** = P_ARM_ENTRY 15 *)
Definition U15_RET_WI  : Z := (addr! (AddrU.f_target_run + 0xca8)).    (** ra of the jal want_inf *)
Definition U15_RET_U8A : Z := (addr! (AddrU.f_target_run + 0xcb4)).    (** ra of the which byte's jal dsl_u8 *)
Definition U15_RET_R0  : Z := (addr! (AddrU.f_target_run + 0xcd8)).    (** ra of the jal inflateReset *)
Definition U15_R2      : Z := (addr! (AddrU.f_target_run + 0x1e14)).   (** the Reset2 path: base, mode *)
Definition U15_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x1e1c)).   (** ra of the base byte's jal dsl_u8 *)
Definition U15_RET_U8C : Z := (addr! (AddrU.f_target_run + 0x1e28)).   (** ra of the mode byte's jal dsl_u8 *)
Definition U15_RET_R2  : Z := (addr! (AddrU.f_target_run + 0x2824)).   (** ra of the jal inflateReset2 *)
Definition U15_RET_HS  : Z := (addr! (AddrU.f_target_run + 0x2844)).   (** ra of the jal dsl_hset *)
Definition U15_NOTE_AT : Z := (addr! (AddrU.f_target_run + 0x284c)).   (** the note's arguments *)
Definition U15_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x2868)).  (** ra of the jal dsl_note *)
Definition U15_FMT : Z := AddrU.a_target_run_83.                        (** "inf_reset which=%u wb=%d rc=%d\n" *)

Lemma U15_ENTRY_arm : U15_ENTRY = P_ARM_ENTRY 15.
Proof. vm_compute. reflexivity. Qed.

(** 11-15 Lib/CellBridge.le8_Z_to_bv (CellBridge is not built in w2; same proof) *)
Lemma le8_Z_to_bv : forall v, le8 (Z_to_bv 64 v) = Z_to_le_bytes 8 v.
Proof.
  intros v. rewrite <- Step.store_bytes_8', Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply (Mem.Z_to_le_bytes_mod 8 v 64). lia.
Qed.
(** lbu out of a C8 cell: its low byte as a C1 cell, the other seven as a CB 7 (11-15 P_resetO_head.rw_cells_C8_lo) *)
Lemma rw_cells_C8_lo : forall m A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C1 (Z_to_bv 8 v); CB 7 (Z_to_le_bytes 7 (v ≫ 8))].
Proof.
  intros m A v [[WF BA] WR]. cbn [cells_bytes cbytes] in BA. rewrite le8_Z_to_bv in BA.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [reflexivity|exact I].
  - cbn [cells_bytes cbytes Z_to_le_bytes app] in BA |- *. exact BA.
  - exact WR.
Qed.
(** lbu ; add -64 (64-bit) of the hn byte = WB_OF hn *)
Lemma wb_of_lbu64 : forall hnv, Z_to_bv 64 (bv_unsigned (Z_to_bv 8 hnv) + -64) = Z_to_bv 64 (DslZlib.WB_OF hnv).
Proof.
  intros hnv. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. lia.
Qed.

(** ===== +0xc98: hn := 0 at sp + 264 ; want_inf(V, &hn) ===== *)
Lemma u15_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold U15_ENTRY, U15_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

Lemma land1_mod2 : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof. intros x Hx. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(** ===== +0xca8: back from want_inf (a0 = the stream word pv): s1 := pv ; the which byte by the CALL dsl_u8 ; NULL test ;
    lbu of the hn byte ; s0 = which = byte mod 2 ; s2 = WB_OF hn ; which 0 -> inflateReset(pv), which 1 -> +0x1e14 ===== *)
Lemma u15_s1 : forall (Q : machine_state -> Prop) (SP pv hnv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (* NULL: s10 = 2 (DSL_SKIP), straight to the accounting tail *)
  (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
     pv = 0 -> VAT psegs m' (SP + 504) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 0) z10 z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* which = 0: inflateReset(pv) *)
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     pv <> 0 -> u8_val v P mod 2 = 0 -> VAT psegs m' (SP + 504) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_R0) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 pv) (Z_to_bv 64 pv) z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 (DslZlib.WB_OF hnv)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflateReset) fc None m' (seg_rom psegs))) ->
  (* which = 1: the Reset2 path at +0x1e14 *)
  (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
     pv <> 0 -> u8_val v P mod 2 = 1 -> VAT psegs m' (SP + 504) (set_pc v (u8_pc v)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 pv) z10 z11 z12 z13 x14 x15 x16 x17
                      (Z_to_bv 64 (DslZlib.WB_OF hnv)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U15_R2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR V PB MI PRE HN KS K0 K1.
  unfold U15_RET_WI, U15_RET_R0, U15_R2, P_ACCT in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_u8_spec (SP + 504) v P m F fc); [exact V| exact PB| exact MI| exact PRE]. }
  intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & PB').
  rewrite ret_pc_even by lia.
  assert (HN' : rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 hnv)]).
  { eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia]. }
  pose proof (u8_val_range v P) as BR.
  (* bnez s1 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B1. try clear B1.
    (* j +0x2178 ; li s10,2 ; j P_ACCT *)
    zstep. zstep. zstep.
    eapply KS; [reflexivity| exact V'| exact PB'| exact MI'| exact HN'| exact MU| exact WM].
  - br_t B1. try clear B1.
    (* lbu a1,264(sp) ; and s0,a0,1 ; add s2,a1,-64 *)
    pose proof (rw_cells_C8_lo _ _ _ HN') as HN1.
    zstep. clear HN1. zstep. zstep. rewrite ?wb_of_lbu64.
    rewrite (land1_mod2 (u8_val v P)) by lia.
    pose proof (Z.mod_pos_bound (u8_val v P) 2 ltac:(lia)) as WR.
    (* beqz s0 *)
    zstep.
    destruct (Z.eq_dec (u8_val v P mod 2) 0) as [W0|W0].
    + br_t B2. try clear B2.
      (* mv a0,s1 ; jal inflateReset *)
      zstep. zstep. rewrite W0.
      eapply K0; [exact PNZ| exact W0| exact V'| exact PB'| exact MI'| exact HN'| exact MU| exact WM].
    + br_f B2. try clear B2.
      assert (W1 : u8_val v P mod 2 = 1) by lia. rewrite W1.
      (* j +0x1e14 *)
      zstep.
      eapply K1; [exact PNZ| exact W1| exact V'| exact PB'| exact MI'| exact HN'| exact MU| exact WM].
Qed.

(** the windowBits the Reset2 path passes (dsl.c fa6ddf48 l.1236-1241: base = 8 + choice(8), mode = choice(5); the 11-15
    ZArmsGen.iwb_of (8 + bs) md, spelled out over the two bytes) *)
Definition u15_nwb (b0 b1 : Z) : Z :=
  let base := 8 + b0 mod 8 in
  let md := b1 mod 5 in
  if md =? 0 then base else if md =? 1 then - base else if md =? 2 then base + 16 else if md =? 3 then base + 32 else 0.

Lemma land7_mod8' : forall x, 0 <= x -> Z.land x 7 = x mod 8.
Proof. intros x Hx. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma u15_nwb_m0 : forall b0 b1, b1 mod 5 = 0 -> u15_nwb b0 b1 = b0 mod 8 + 8.
Proof. intros b0 b1 H. unfold u15_nwb. rewrite H. cbn. lia. Qed.
Lemma u15_nwb_m1 : forall b0 b1, b1 mod 5 = 1 -> u15_nwb b0 b1 = - (b0 mod 8 + 8).
Proof. intros b0 b1 H. unfold u15_nwb. rewrite H. cbn. lia. Qed.
Lemma u15_nwb_m2 : forall b0 b1, b1 mod 5 = 2 -> u15_nwb b0 b1 = b0 mod 8 + 24.
Proof. intros b0 b1 H. unfold u15_nwb. rewrite H. cbn. lia. Qed.
Lemma u15_nwb_m3 : forall b0 b1, b1 mod 5 = 3 -> u15_nwb b0 b1 = b0 mod 8 + 40.
Proof. intros b0 b1 H. unfold u15_nwb. rewrite H. cbn. lia. Qed.
Lemma u15_nwb_m4 : forall b0 b1, b1 mod 5 = 4 -> u15_nwb b0 b1 = 0.
Proof. intros b0 b1 H. unfold u15_nwb. rewrite H. cbn. reflexivity. Qed.

(** [blt a1,a0] with a1 = 1 and a0 = the mode (0..4) *)
Lemma lts1_small : forall md, 0 <= md < 5 -> bv_lts (Z_to_bv 64 1) (Z_to_bv 64 md) = (1 <? md).
Proof.
  intros md H. rewrite bv_lts_lxor, !unsigned_lit by lia.
  assert (C : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
  destruct C as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.

(** ===== +0x1e14: the Reset2 path: base byte (dsl_u8 ; and 7), mode byte (dsl_u8 ; mod 5 by clang's 205/1024), the md cases,
    +0x2818 mv a0,s1 ; mv a1,s3 ; jal inflateReset2 ===== *)
Lemma u15_r2 : forall (Q : machine_state -> Prop) (SP pv : Z) (wb : word) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (z12 z13 : word),
     VAT psegs m' (SP + 504) (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_R2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 pv) (Z_to_bv 64 pv)
                      (Z_to_bv 64 (u15_nwb (u8_val v P) (u8_val (set_pc v (u8_pc v)) P))) z12 z13 x14 x15 x16 x17
                      wb (Z_to_bv 64 (u15_nwb (u8_val v P) (u8_val (set_pc v (u8_pc v)) P))) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflateReset2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   wb x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_R2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE K.
  unfold U15_R2, U15_RET_R2 in *.
  (* add a0,sp,504 ; jal dsl_u8 (base) *)
  zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_u8_spec (SP + 504) v P m F fc); [exact V| exact PB| exact MI| exact PRE]. }
  intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite ret_pc_even by lia.
  pose proof (u8_val_range v P) as BR0.
  set (b0 := u8_val v P) in *.
  (* and s3,a0,7 ; add a0,sp,504 ; jal dsl_u8 (mode) *)
  zstep. rewrite (land7_mod8' b0) by lia. zstep. zstep.
  eapply evt_cut.
  { eapply (dsl_u8_spec (SP + 504) (set_pc v (u8_pc v)) P m1 F fc); [exact V1| exact PB1| exact MI1| exact (u8_pre_next _ _ _ PRE)]. }
  intros ms2 (y11' & y12' & y13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite ret_pc_even by lia.
  pose proof (u8_val_range (set_pc v (u8_pc v)) P) as BR1.
  set (b1 := u8_val (set_pc v (u8_pc v)) P) in *.
  pose proof (munch_trans _ _ _ _ MU1 MU2) as MU. pose proof (wmono_trans psegs _ _ _ WM1 WM2) as WM.
  (* zext.b ; li 205 ; mul ; srl 10 ; sll 2 ; subw ; subw ; zext.b *)
  do 8 zstep.
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    let Fb := (eval pattern b1 in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 5)) ltac:(vm_compute; reflexivity) b1 BR1) as E5;
      cbv beta in E5; apply Z.eqb_eq in E5; rewrite E5
    end
  end.
  pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as MR. pose proof (Z.mod_pos_bound b0 8 ltac:(lia)) as BR8.
  set (md := b1 mod 5) in *.
  assert (KK : forall (w11 w12 w19 : word), w19 = Z_to_bv 64 (u15_nwb b0 b1) ->
    evt psegs Q (MS (mkR (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x1e28))) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 pv)
                     (Z_to_bv 64 md) w11 w12 y13' x14 x15 x16 x17 wb w19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2818))) fc None m2 (seg_rom psegs))).
  { intros w11 w12 w19 ->. zstep. zstep. zstep.
    eapply (K m2); [exact V2| exact PB2| exact MI2| exact MU| exact WM]. }
  (* li a1,1 ; blt a1,a0 *)
  zstep. zstep.
  rewrite (lts1_small md) by lia.
  destruct (Z_lt_dec 1 md) as [GT|LE].
  - br_t B1. try clear B1.
    (* +0x23e0: li a1,2 ; beq a0,a1 *)
    zstep. zstep.
    destruct (Z.eq_dec md 2) as [E2|N2].
    + br_t B2. try clear B2.
      (* +0x2814: add s3,s3,24 ; falls into +0x2818 *)
      zstep.
      eapply KK. rewrite (u15_nwb_m2 b0 b1 E2). reflexivity.
    + br_f B2. try clear B2.
      zstep. zstep.
      destruct (Z.eq_dec md 3) as [E3|N3].
      * br_f B3. try clear B3.
        (* add s3,s3,40 ; j +0x2818 *)
        zstep. zstep.
        eapply KK. rewrite (u15_nwb_m3 b0 b1 E3). reflexivity.
      * br_t B3. try clear B3.
        (* +0x280c: li s3,0 ; j +0x2818 *)
        zstep. zstep.
        assert (E4 : md = 4) by lia.
        eapply KK. rewrite (u15_nwb_m4 b0 b1 E4). reflexivity.
  - br_f B1. try clear B1.
    (* add s3,s3,8 ; beqz a0 *)
    zstep. zstep.
    destruct (Z.eq_dec md 0) as [E0|N0].
    + br_t B2. try clear B2.
      eapply KK. rewrite (u15_nwb_m0 b0 b1 E0). reflexivity.
    + br_f B2. try clear B2.
      assert (E1 : md = 1) by lia.
      (* li a1,1 ; bne a0,a1 (not taken) ; neg s3,s3 ; j +0x2818 *)
      zstep. zstep. br_f B3. try clear B3. zstep. zstep.
      eapply KK. rewrite (u15_nwb_m1 b0 b1 E1). f_equal; lia.
Qed.

(* ===================================================================== *)
(** ** the note (+0x284c): dsl_note(V, fmt, which, wb, rc) with which = s0, wb = s2, rc = s4 *)
(* ===================================================================== *)
Lemma u15_note : forall (Q : machine_state -> Prop) (SP : Z) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U15_FMT) which wb rc x15 x16 x17
                   wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 x10 x11 x12 x13 x14 x15 x16 x17
                   wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_NOTE_AT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U15_RET_NOTE, U15_FMT, U15_NOTE_AT in *.
  (* auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s0 ; mv a3,s2 ; mv a4,s4 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(** back from inflateReset (+0xcd8): mv s4,a0 ; j +0x284c ; the note *)
Lemma u15_r0back : forall (Q : machine_state -> Prop) (SP : Z) (which wb rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U15_FMT) which wb rc x15 x16 x17
                   wb x19 rc x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 rc x11 x12 x13 x14 x15 x16 x17
                   wb x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_RET_R0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U15_RET_R0 in *.
  zstep. zstep. eapply u15_note. exact K.
Qed.

Lemma land64_nz15 : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** back from inflateReset2 (+0x2824): mv s4,a0 ; rc != 0 -> the note (wb = the old s2) | rc = 0 -> add a4,s3,64 ;
    add a0,sp,504 ; li a1,4 (K_INF) ; mv a2,s1 ; mv a3,s1 ; jal dsl_hset *)
Lemma u15_r2back : forall (Q : machine_state -> Prop) (SP nwb : Z) (which wb pvw : word) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  (rcz <> 0 ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which pvw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U15_FMT) which wb (Z_to_bv 64 rcz) x15 x16 x17
                    wb (Z_to_bv 64 nwb) (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> forall (w14 : word), w14 = Z_to_bv 64 (nwb + 64) ->
   evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_HS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which pvw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 4) pvw pvw w14 x15 x16 x17
                    wb (Z_to_bv 64 nwb) (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 AddrU.f_dsl_hset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which pvw (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   wb (Z_to_bv 64 nwb) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_RET_R2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC KF KO. unfold U15_RET_R2, U15_RET_HS in *.
  (* mv s4,a0 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [R0|R0].
  - subst rcz. br_f B0. try clear B0.
    (* add a4,s3,64 ; add a0,sp,504 ; li a1,4 ; mv a2,s1 ; mv a3,s1 ; jal dsl_hset *)
    do 6 zstep.
    eapply KO; [reflexivity|].
    reflexivity.
  - br_t B0. try clear B0.
    eapply u15_note. apply KF. exact R0.
Qed.

(** back from dsl_hset (+0x2844; rc = 0): li s4,0 ; mv s2,s3 ; the note *)
Lemma u15_hsback : forall (Q : machine_state -> Prop) (SP : Z) (which nwbw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U15_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U15_FMT) which nwbw (Z_to_bv 64 0) x15 x16 x17
                   nwbw nwbw (Z_to_bv 64 0) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 which x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 nwbw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_RET_HS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U15_RET_HS in *.
  zstep. zstep. eapply u15_note. exact K.
Qed.

(** back from the note (+0x2868): snez s10,s4 ; j +0x18b4 ; li s4,8 ; ld s3,224(sp) (the FNV basis, band B) ; j P_ACCT *)
Lemma u15_post : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegs m -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 rcz) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U15_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC MI PC K. unfold U15_RET_NOTE, P_ACCT in *.
  destruct PC as (_ & _ & PC). unfold const_cellsB, P_BANDB_OFF, P_FNV_BASIS in PC. unfold P_FNV_BASIS in K.
  (* snez s10,s4 *)
  zstep.
  replace (Z.b2z (0 <? rcz mod 18446744073709551616)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x18b4 ; li s4,8 ; ld s3,224(sp) ; j P_ACCT *)
    zstep. zstep. zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    destruct (Z.ltb_spec 0 (rcz mod 18446744073709551616)); [reflexivity| lia].
Qed.

