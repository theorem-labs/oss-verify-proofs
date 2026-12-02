(*                       THE PROOF of segment U_A13 (D17b/DU/Tr2/Seg/U_A13.U_A13_stmt = arm_stmtPxB 13 over the r2 UBSan
   vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}; api r2         , UBSan pin            , lps         ).
   Route: the 11-15 plain proof of arm 13 (D17b/DP/Sp/P_dresetO.v dreset_walkO, P_dresetO_head.v, P_dresetO_tail.v,
   P_dresetPxP.v), on the r2 UBSan code (dsl_step inlined;         UBSan section), with the 11-15 UBSan dsl_hset site
   (D17b/DU/Sp/A_hset.v) for the out-of-line r2 UBSan dsl_hset. Model:                             (RULING R4).
   The machine walk (symbol + offset): U_A13_walk (in this file below). Shared facts: Section Hypotheses (        R1,    , R3,
      ,    ,    ,    ;                ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Printf_convs.   (* x0w_pieces: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A_deffU.   (* image free: reset_m_init *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* image free: implM_prefix, implMD_modify_bind *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec ArmKitP DslMonad DslPrimD DslRunD DslZlibD SpinePure ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op13_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 deflateReset_siteO_r2 hset_siteA_r2
     minvc_reframe_r2 minvc_reframe_h_r2 note_siteG_r2 LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A13.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** The machine pieces of arm 13 on the r2 UBSan pin (symbol + offset; 11-15 P_dresetO_head.v op13_s0 .. op13_noted,
    UBSan A13_head.v a13_s5 / a13_s6):
     +0x1294 sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def                          (u13_s0)
     +0x12a4 bnez a0 ; [j +0x2178 ; li s10,2 ; j +0x2944] | mv s1,a0 ; jal deflateReset               (u13_s1)
     +0x12b4 mv s0,a0 ; bnez a0 ; ld a0,264(sp) ; and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s1 ;
             mv a3,s1 ; jal dsl_hset                                                               (u13_s2)
     +0x12d8 and a0,s1,7 ; beqz a0 (handler +0x2c80 not taken) ; ld a3,96(s1) ; snez s10,s0 ; a1 = fmt ;
             add a0,sp,504 ; mv a2,s0 ; jal dsl_note                                               (u13_s3)
     +0x1300 j +0x1380 ; ld s8,136(sp) ; j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ;
             ld s3,224(sp) ; j +0x2944                                                             (u13_s4) *)
(* ===================================================================== *)
Definition U13_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1294)).
Definition U13_RET_WD : Z := (addr! (AddrU.f_target_run + 0x12a4)).     (** ra of [jal want_def] *)
Definition U13_RET_RS : Z := (addr! (AddrU.f_target_run + 0x12b4)).     (** ra of [jal deflateReset] *)
Definition U13_RET_HS : Z := (addr! (AddrU.f_target_run + 0x12d8)).     (** ra of [jal dsl_hset] = the rc <> 0 target *)
Definition U13_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x1300)).   (** ra of [jal dsl_note] *)
Definition U13_FMT : Z := AddrU.a_target_run_38.                       (** "def_reset rc=%d adler=%08lx\n" *)

Lemma U13_ENTRY_arm : P_ARM_ENTRY 13 = U13_ENTRY.
Proof. vm_compute. reflexivity. Qed.

(** the stepper's `and a4, a0, -257` on a u64 is the model's [Z.land hn (Z.lnot DEF_USED)] (P_dresetO_head.land_m257P) *)
Lemma land_m257U : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

(** (P_dresetO_head.land64_nz13) *)
Lemma land64_nzU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0x1294: hn := 0 at sp + 264 ; want_def(V, &hn) *)
Lemma u13_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold U13_ENTRY, U13_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x12a4: back from want_def (a0 = the stream word): NULL -> s10 = 2, the accounting tail | deflateReset(s) *)
Lemma u13_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_RS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_deflateReset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KS KR. unfold U13_RET_WD, U13_RET_RS, P_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0.
    (* j +0x2178 ; li s10,2 ; j +0x2944 *)
    zstep. zstep. zstep.
    eapply KS. reflexivity.
  - br_t B0. try clear B0.
    (* mv s1,a0 ; jal deflateReset *)
    zstep. zstep.
    eapply KR. exact PNZ.
Qed.

(** +0x12b4: back from deflateReset (a0 = rc): s0 = rc ; rc <> 0 -> +0x12d8 | dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) *)
Lemma u13_s2 : forall (Q : machine_state -> Prop) (SP rcz hnv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= hnv < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U13_RET_HS) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_HS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3)
                      x9 x9 (Z_to_bv 64 (Z.land hnv (-257))) x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_hset) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_RS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HR MI HN K1 K0. unfold U13_RET_RS, U13_RET_HS in *.
  (* mv s0,a0 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* ld a0,264(sp) ; and a4,a0,-257 ; add a0,sp,504 ; li a1,3 ; mv a2,s1 ; mv a3,s1 ; jal dsl_hset *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (land_m257U hnv HR). apply K0. reflexivity.
  - br_t_by B0 ltac:(apply (land64_nzU rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    apply K1. exact RNZ.
Qed.

(** +0x12d8: the UBSan alignment test of s (not taken: s mod 8 = 0) ; a3 = s->adler ; s10 = (rc != 0) ; the format ;
    a0 = V ; a2 = rc ; jal dsl_note *)
Lemma u13_s3 : forall (Q : machine_state -> Prop) (SP pv rcz : Z) (aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv -> pv mod 8 = 0 -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (pv + 96) [C8 aw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U13_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U13_FMT) (Z_to_bv 64 rcz) aw x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_HS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PV8 RC C96 K. unfold U13_RET_HS, U13_RET_NOTE, U13_FMT in *.
  pose proof (rw_cells_bound _ _ _ _ C96) as CB. cbn [cells_size csize] in CB.
  (* and a0,s1,7 ; beqz a0 (taken) *)
  zstep. rewrite (land7_mod8 pv PV0 PV8). zstep. br_t B0. try clear B0.
  (* ld a3,96(s1) ; snez s10,s0 *)
  zstep. zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note *)
    zstep. zstep. zstep. zstep. zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nzU rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(** +0x1300: back from dsl_note: the shared reload (+0x1380, +0x18a8) of the loop registers, then the accounting tail *)
Lemma u13_s4 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] -> rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + 696)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                   x25 x26 (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U13_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB C136 C224 K. unfold U13_RET_NOTE, P_ACCT in *.
  (* j +0x1380 ; ld s8,136(sp) ; j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  exact K.
Qed.

(* ===================================================================== *)
(** ** Small pure lemmas (RULING      restated here, each names its 11-15 source) *)
(* ===================================================================== *)

(** (11-15 D17b/DP/Sp/P_arm_lib.v:76 implMD_bind_cps) *)
Lemma implMD_bind_cps {rc : runConstT} : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v presP_refl) *)
Lemma presP_refl : forall F W m, presP F W m m.
Proof. intros F W m a _ _. split; [reflexivity| intros X; exact X]. Qed.

(** (11-15 D17b/DP/Sp/P_fr_lib.v:334 presP_trans) *)
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.

(** (11-15 D17b/DP/Sp/PA_hnO.v:42 presP_weakenO) *)
Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.

(** (11-15 D17b/DP/Sp/PA_hnO.v:67 rw_cells_presP_keepO) *)
Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

(** a munch at/above SPF inside a window keeps the client (11-15 D17b/DP/Sp/P_dresetO.v:85 presP_W17V13, generalised from the
    window W17 to any window [Wn] that covers the footprint) *)
Lemma presP_of_munchU {rc : runConstT} : forall F st L m m' W (Wn : Z -> Prop),
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> Wn a) W -> presP F Wn m m'.
Proof.
  intros F st L m m' W Wn HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_sp F \/ (ac_sp F <= x /\ ~ Wn x)) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst.
    cbn in F1. destruct F1 as [FL FC]. split; [| apply IH; exact F2].
    destruct H1 as [H1|[H1 H2]]; [lia|]. intros [X1 X2]. apply H2. apply FC. lia. }
  unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; assumption.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    apply OUT. left. lia.
  - apply OUT. left. lia.
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v:97 VAT_lengths) *)
Lemma VAT_lengths : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
Proof.
  intros m vA c [[W _] _]. unfold vcells in W. apply cells_wf_app in W. destruct W as [_ W]. cbn in W. tauto.
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v hs_rel_wf, vm_rel_wf l.215) *)
Section VmRelWf.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Lemma hs_rel_wf : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.
  Lemma vm_rel_wf : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    intros PAY CFG d c R W PR CR PL CL AR SL.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    destruct W. pose proof (hs_rel_length _ _ _ E27) as HL.
    (* one bound instead of the four-way step_max disjunction (keeps each lia small: RULING    's 2 s rule) *)
    assert (SM : 1024 <= d_step_max d <= 65536) by (destruct vw_step_max as [X|[X|[X|X]]]; lia). clear vw_step_max.
    split; unfold zu64, zu32, zi31; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19,
      ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E28, ?E29; try (unfold zlength in *; lia).
    all: try (destruct (d_terse d); cbn; lia); try (destruct (d_saw_liberr d); cbn; lia); try (destruct (d_failed d); cbn; lia).
    all: try (unfold NHANDLES; rewrite <- HL; exact vw_h_len); try (eapply hs_rel_wf; [exact E27| exact vw_h]); try exact SL.
  Qed.
End VmRelWf.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v arena_chain_blocks_of) *)
Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.

(** the arm's scratch bands back at the end (11-15 D17b/DP/Sp/P_dresetO.v:297-305, the HB4 / pscratch_W17 step, over the
    r2 UBSan bands): the four untouched bands from the entry memory, the S band from the hn word (written by want_def) and its
    untouched rest *)
Lemma pscratch_close {rc : runConstT} : forall F (m m2 mX : mem) scr sc2 sc3 h2 loc w,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] ->
  rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2] -> rw_cells psegs m2 (ac_sp F + 264) [C8 w] ->
  presP F (hnWinO_r2 F (ac_sp F + 264)) m mX -> presP F (winVP F) m2 mX -> pscratch F mX.
Proof.
  intros F m m2 mX scr sc2 sc3 h2 loc w AOK B0 B1 B2 B4 H2 HN PRW PRV.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  unfold pscratch, P_S_OFF, P_LOCALS_OFF.
  assert (NW : forall A n, ac_sp F <= A -> A + n <= ac_sp F + 264 \/ (ac_sp F + 1152 <= A /\ A + n <= ac_sp F + 1208) ->
                 forall a, A <= a < A + n -> ~ hnWinO_r2 F (ac_sp F + 264) a).
  { intros A n HA HN' a Ha [X|[_ X]]; unfold winVP, P_V_OFF in X; lia. }
  split; [| split; [| split; [| split]]].
  - exists scr. eapply (rw_cells_presP_keepO F _ m mX); [exact B0| exact PRW| lia| cbn; lia|]. cbn. apply NW; lia.
  - exists sc2. eapply (rw_cells_presP_keepO F _ m mX); [exact B1| exact PRW| lia| cbn; lia|]. cbn. apply NW; lia.
  - exists sc3. eapply (rw_cells_presP_keepO F _ m mX); [exact B2| exact PRW| lia| cbn; lia|]. cbn. apply NW; lia.
  - assert (C1 : rw_cells psegs mX (ac_sp F + 264) [C8 w]).
    { eapply (rw_cells_presP_keepO F _ m2 mX); [exact HN| exact PRV| lia| cbn; lia|]. cbn. intros a Ha X. unfold winVP, P_V_OFF in X. lia. }
    assert (C2 : rw_cells psegs mX (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F _ m2 mX); [exact H2| exact PRV| lia| cbn; lia|]. cbn. intros a Ha X. unfold winVP, P_V_OFF in X. lia. }
    pose proof (proj2 (rw_cells_app psegs mX (ac_sp F + 264) [C8 w] [CB 232 h2])) as J.
    cbn [cells_size csize Nat.add app] in J. change (Z.of_nat 8) with 8 in J. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in J by lia.
    pose proof (rw_cells_merge psegs mX (ac_sp F + 264) [] [C8 w; CB 232 h2] [] ltac:(rewrite app_nil_r; exact (J (conj C1 C2)))) as J4.
    cbn [cells_size csize Nat.add app] in J4. eexists. exact J4.
  - exists loc. eapply (rw_cells_presP_keepO F _ m mX); [exact B4| exact PRW| lia| cbn; lia|]. cbn. apply NW; lia.
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:311 sd_h_mf) *)
Lemma sd_h_mf : forall (d : DS) hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** handle-table helpers (11-15 D17b/DP/Sp/P_dresetO_tail.v:91 set_nth_set_nth13; KitFacts' nth_set_nth_same) *)
Lemma Forall_set_nth : forall {A} (P : A -> Prop) (l : list A) i v, Forall P l -> P v -> Forall P (set_nth i l v).
Proof.
  intros A P l. induction l as [|x l IH]; intros i v FL Pv; [destruct i; exact FL|].
  destruct i; cbn; inversion FL; subst; constructor; auto.
Qed.
Lemma set_nth_twice : forall {A} (l : list A) i a b, set_nth i (set_nth i l a) b = set_nth i l b.
Proof. intros A l. induction l as [|x l IH]; intros i a b; [destruct i; reflexivity|]. destruct i; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.
Lemma set_nthN_twice : forall {A} i (l : list A) a b, set_nthN i (set_nthN i l a) b = set_nthN i l b.
Proof. intros. rewrite !set_nthN_set_nth. apply set_nth_twice. Qed.
Lemma nthN_set_nthN_same : forall {A} i (l : list A) v dflt, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) dflt = v.
Proof. intros A i l v dflt H. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. exact H. Qed.
Lemma sd_h_twice : forall (d : DS) h1 h2, sd_h (sd_h d h1) h2 = sd_h d h2.
Proof. intros [] h1 h2. reflexivity. Qed.
Lemma d_h_sd_h : forall (d : DS) h, d_h (sd_h d h) = h.
Proof. intros [] h. reflexivity. Qed.

(** [dinv] across a slot re-filed with a well-formed entry (the shape of 11-15 PA_model.v:183 vnote_d_dinv's proof) *)
Lemma dinv_set_slot : forall (d : DS) i e, dinv d -> 0 <= h_kind e <= 64 -> 0 <= h_n e < 2^64 -> (h_kind e = 0 -> e = h_empty) ->
  hbytes_ok e -> dinv (sd_h d (set_nthN i (d_h d) e)).
Proof.
  intros d i e [W L A H00 HB HI] K N E0 HBe. destruct W. destruct d; cbn in *.
  constructor; [constructor| | | | |]; cbn; try assumption.
  all: try (rewrite length_set_nthN; assumption).
  all: rewrite set_nthN_set_nth; apply Forall_set_nth; [assumption| first [split; assumption| assumption]].
Qed.

(** the note's D-state (the note site's vnote_d_r2, word for word 11-15 PA_model.v:84 vnote_d) is a 1-graded frame and keeps
    [dinv] (11-15 D17b/DP/Sp/PA_model.v:172 vnote_d_mf and l.183 vnote_d_dinv, restated over vnote_d_r2) *)
Lemma vnote_d_r2_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_r2_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(** the line's pieces (11-15 D17b/DP/Sp/PA_model.v:67-79 udigits_aux_length, udecZ_length, sdecZ_length; P_fr_mut2.v:52-73
    hexdigits_aux_length, hexw_length, bytes_ok_hexdigits_aux, bytes_ok_hexw) *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hexdigits_aux_length : forall fuel v acc, (length (DslZlib.hexdigits_aux fuel v acc) <= fuel + length acc)%nat.
Proof.
  induction fuel as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [cbn; lia|]. specialize (IH (Z.shiftr v 4) (DslBytes.hexdigit (Z.land v 15) :: acc)). cbn [length] in IH. lia.
Qed.
Lemma hexw_length : forall w v, (w <= length (DslZlib.hexw w v) <= w + 20)%nat.
Proof.
  intros w v. unfold DslZlib.hexw. pose proof (hexdigits_aux_length 20 v []) as L. cbn [length] in L.
  rewrite length_app, KitFacts.repeatN_repeat, repeat_length. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall fuel v acc, Forall (fun c => 0 <= c < 256) acc -> Forall (fun c => 0 <= c < 256) (DslZlib.hexdigits_aux fuel v acc).
Proof.
  induction fuel as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H]. apply KitFacts.hexdigit_range. apply KitFacts.land15_range.
Qed.
Lemma bytes_ok_hexw : forall w v, Forall (fun c => 0 <= c < 256) (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. apply Forall_app. split.
  - generalize (N.of_nat (w - length (DslZlib.hexdigits_aux 20 v []))) as k. intros k. rewrite KitFacts.repeatN_repeat. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. lia.
  - apply bytes_ok_hexdigits_aux. constructor.
Qed.

(** THE r2 NOTE: dsl.c fa6ddf48 l.1190 "def_reset rc=%d adler=%08lx\n" (the 11-15 line Printf_zfmts.ZF_def_reset_full had
    "full=%d"; the r2 format is new text, at image symbol AddrU.a_target_run_38) *)
Definition ZF_def_reset_r2 : list Z := str "def_reset rc=%d adler=%08lx"%string ++ [10] ++ [0].
Definition reset_line_r2 (rcx adler : Z) : list Z :=
  s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ DslZlib.nl.
Lemma zline_def_reset_r2 : forall rcx adler, -2^31 <= rcx < 2^31 -> 0 <= adler < 2^64 ->
  renders ZF_def_reset_r2 [PA_i rcx; PA_lu adler] (s"def_reset rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ [10]).
Proof.
  intros. unfold ZF_def_reset_r2. pp_zline.
  (* in this file's import cone pp_zconcat leaves the %08lx pieces unfolded (the 11-15 note at DU/Sp/A13_line.v): fold the
     right-hand side's hex8 into the same pieces (Printf_zconvs.concat_x8_pieces, Printf_convs.x0w_pieces) *)
  all: rewrite <- (concat_x8_pieces adler) by lia; unfold Printf_convs.x0w_pieces; cbv zeta; rewrite !List.concat_app; cbn [concat app];
       rewrite ?app_nil_r; reflexivity.
Qed.
Lemma reset_line_r2_len : forall rcx adler, 1 <= zlength (reset_line_r2 rcx adler) <= 239.
Proof.
  intros. unfold reset_line_r2, zlength, DslZlib.nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length rcx) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L2, L3.
  generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma reset_line_r2_bytes : forall rcx adler, Forall (fun ch => 0 <= ch < 256) (reset_line_r2 rcx adler).
Proof.
  intros. unfold reset_line_r2, DslZlib.nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma fmt_static_reset_r2 : fmt_static_r2 U13_FMT ZF_def_reset_r2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_calls_reset_r2 : forall rcx adler, fp_calls (length ZF_def_reset_r2) ZF_def_reset_r2 [PA_i rcx; PA_lu adler] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma args_reset_r2 : forall rcx adler (x14 x15 x16 x17 : word), -2^31 <= rcx < 2^31 -> 0 <= adler < 2^64 ->
  args_static_r2 ([Z_to_bv 64 rcx; Z_to_bv 64 adler; x14; x15; x16; x17] ++ []) [PA_i rcx; PA_lu adler].
Proof.
  intros rcx adler x14 x15 x16 x17 R A. cbn [app args_static_r2 arg_static_r2].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  split; [split; [exact R|]| split; [split; [exact A| apply Z.mod_small; exact A]| exact I]].
  assert (E : rcx mod 2^64 = rcx + (- (rcx / 2^64) * 2^32) * 2^32) by (pose proof (Z.div_mod rcx (2^64) ltac:(lia)); lia).
  rewrite E. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma rc_okZ_eq : forall r, rc_okZ r = (if r =? 0 then 0 else 1).
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

(** the two band words the shared reload (+0x1380, +0x18b8) reads *)
Lemma pconsts_cells : forall F m, PCONSTS_any F m ->
  rw_cells psegs m (ac_sp F + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] /\ rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & PC1 & PC2 & PC3). unfold P_BAND_OFF, P_BANDB_OFF, const_cells, const_cellsB in *. split.
  - pose proof (proj2 (proj1 (rw_cells_app psegs m (ac_sp F + 96) [_; _; _; _; _] [C8 (Z_to_bv 64 PDSL_STATICS)]) PC2)) as X.
    cbn [cells_size csize Nat.add] in X. replace (ac_sp F + 96 + Z.of_nat 40) with (ac_sp F + 136) in X by lia. exact X.
  - pose proof (proj2 (proj1 (rw_cells_app psegs m (ac_sp F + 152) [_; _; _; _; _; _; _; _; _] ([C8 (Z_to_bv 64 P_FNV_BASIS)] ++ [_; _; _; _])) PC3)) as X.
    pose proof (proj1 (proj1 (rw_cells_app psegs m _ [C8 (Z_to_bv 64 P_FNV_BASIS)] [_; _; _; _]) X)) as Y.
    cbn [cells_size csize Nat.add] in Y. replace (ac_sp F + 152 + Z.of_nat 72) with (ac_sp F + 224) in Y by lia. exact Y.
Qed.

(** (11-15 D17b/DP/Sp/PA_model.v:317 mf_pcfe) *)
Lemma mf_pcfe : forall k (d d' : DS), mf k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.

(** the empty frame and the empty stack-word list of a call made at sp = SPF (Lib/Mem.v bytes_at_nil, at psegs) *)
Lemma bytes_at_nilU : forall m A, 0 <= A <= 2^64 -> bytes_at psegs m A [].
Proof. intros m A H. split; [lia|]. split; [cbn; lia|]. intros i Hi; cbn in Hi; lia. Qed.
Lemma rw_cells_nilU : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A H. split; [split; [first [constructor| exact I| reflexivity]| apply bytes_at_nilU; exact H]|].
  cbn. split; [lia| split; [lia| intros i Hi; lia]].
Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v arena_head_range) *)
Lemma arena_head_range : forall m head ar LA, arena_chain psegs m head ar LA -> 0 <= head < 2^64.
Proof.
  intros m head ar LA H. destruct ar as [|[b t] ar]; destruct LA as [|[[b' A] sz] LA]; cbn in H; try contradiction.
  - subst. lia.
  - destruct H as (_ & _ & -> & HA & _ & next & RW & _). pose proof (rw_cells_bound _ _ _ _ RW) as RB. cbn in RB. lia.
Qed.

(* ===================================================================== *)
(** ** The core walk: arm_stmtP 13 *)
(* ===================================================================== *)
Section U13.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      arm_machP fields over the free librep / hp (11-15: LibRepP.lr_frame_ok / lr_vm_ok over srep_def_frame .. trep_fp,
      P_dresetO.v:116-126, 146-147; lr_hp_some / lr_kinds: LibRepP's hpP and slot_rep) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  (**     (P_dresetO.v:130) *)
  Hypothesis TW : towrite_stmt.
  (** R3 /     sites (sources in each file's header) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2_stmt librep hp.
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.
  Hypothesis minvc_reframe_r2 : minvc_reframe_r2_stmt librep hp.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_r2.acct_post_generic_r2_stmt librep hp.
  (**     librep facts *)
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis LibRepCur_def_align_r2 : LibRepCur_def_align_r2_stmt librep hp.
  (** R4 (P_dresetO.v:139, op retargeted to                            ) *)
  Hypothesis Z13 : zstepD 13%N = op_def_reset_r2P.

  (**      the budget lift's two model facts at k = 13 (11-15: ArmBudP.arm_stmtPxB_of0's BK / BKK, DslSpec/BudLift.v:59,
      DslSpec/BlkLift.v:44) *)
  Hypothesis BK13 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.
  Hypothesis BKK13 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 13%N.

  (** the window the arm writes at / above SPF: V and the hn word *)
  #[local] Abbreviation WD13 F := (hnWinO_r2 F (ac_sp F + 264)).

  (** THE TAIL (both rc branches meet at +0x12d8 with the slot re-filed): the alignment test, s->adler, the note
      (dsl.c l.1190), the shared reload, the accounting tail (11-15: P_dresetO_tail.v dr_tail_bothO's note and closing) *)
  Lemma u13_tail : forall F d m (dX : DS) (mX m2 : mem) (cX : vmc) stX (slot : N) (z' : zstrm) (ds' : deflate_state) (n' rcz : Z)
      scr sc2 sc3 h2 loc w (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> arm_room d ->
    MemInvPc librep hp F dX stX mX cX -> dinv dX -> mf 6 d dX ->
    (slot < 16)%N -> nthN slot (d_h dX) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n' |} ->
    0 < nthN slot (pws cX) 0 < 2^64 -> -2^31 <= rcz < 2^31 ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] -> rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2] -> rw_cells psegs m2 (ac_sp F + 264) [C8 w] ->
    presP F (WD13 F) m mX -> presP F (winVP F) m2 mX -> frm0 fc ->
    evt psegs (fun ms' => implM psegs (bindD (znote ps_so set_so_ps (s"def_reset rc=" ++ sdecZ rcz ++ s" adler=" ++ DslZlib.hex8 (zs_adler z') ++ DslZlib.nl))
                                              (fun _ => DslPrimD.ret (rc_okZ rcz)) dX) stX
                 (fun r st' ms'' => implM psegs (accountD (Z.of_N 13) (fst r) (snd r)) st'
                                      (arm_postP librep hp F 13 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'') ms')
      (MS (mkR ra (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 rcz) (Z_to_bv 64 (nthN slot (pws cX) 0))
               a0 a1 a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (Z.of_N 13)) (Z_to_bv 64 (ac_sp F + P_VH_OFF))
               (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) s10 (Z_to_bv 64 1) t3 t4 t5 t6)
          FR (Z_to_bv 64 U13_RET_HS) fc None mX (seg_rom psegs)).
  Proof.
    intros F d m dX mX m2 cX stX slot z' ds' n' rcz scr sc2 sc3 h2 loc w ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc
           AOK NOK NLE NSK ROOM MCX DIX MFX SLT NTHX PVR RCR B0 B1 B2 B4 H2 HN PRW PRV FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3.
    assert (HPX : h_p (nthN slot (d_h dX) h_empty) = Some (ZO_def z' ds')) by (rewrite NTHX; reflexivity).
    pose proof (LibRepCur_def_align_r2 F dX stX mX cX slot z' ds' AOK MCX SLT HPX) as PV8.
    pose proof (LibRepCur_def_cnt_r2 F dX stX mX cX slot z' ds' AOK MCX SLT HPX) as (_ & _ & _ & ADL & _ & _ & ADR & _).
    pose proof (mf_out_bytes _ _ _ MFX) as OBX.
    set (line := s"def_reset rc=" ++ sdecZ rcz ++ s" adler=" ++ DslZlib.hex8 (zs_adler z') ++ DslZlib.nl).
    pose proof (reset_line_r2_len rcz (zs_adler z')) as LL. pose proof (reset_line_r2_bytes rcz (zs_adler z')) as LB.
    (* ==== +0x12d8 .. +0x12fc: alignment test, s->adler, the note's arguments, jal dsl_note ==== *)
    eapply (u13_s3 _ (ac_sp F) (nthN slot (pws cX) 0) rcz (Z_to_bv 64 (zs_adler z')) mX FR fc); [lia| lia| lia| exact PV8| exact RCR| exact ADL|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) dX stX mX cX ZF_def_reset_r2 line [PA_i rcz; PA_lu (zs_adler z')] U13_FMT [] []);
        [ exact AOK| exact MCX| | cbn; lia| exact A16| unfold P_VNOTE_DEPTH_r2; lia| | exact fmt_static_reset_r2
        | exact (args_reset_r2 rcz (zs_adler z') a4 a5 a6 a7 RCR ADR)| exact (zline_def_reset_r2 rcz (zs_adler z') RCR ADR)
        | exact (fp_calls_reset_r2 rcz (zs_adler z'))| exact LL| exact LB| unfold zlength; cbn [length]; lia| lia| exact FRM].
      - apply rw_cells_nilU. lia.
      - cbn. apply bytes_at_nilU. lia. }
    intros [] d5 st5 ms5 PO5.
    destruct PO5 as (y0 & y1 & y2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & y3 & y4 & y5 & y6 & FR5 & fc5 & m5 & -> & FRM5 & ED5 & MC5 & _ & PR5 & _ & _).
    cbn [snd] in ED5. subst d5.
    rewrite (ret_pc_even U13_RET_NOTE) by (unfold U13_RET_NOTE; cbn; lia).
    cbv beta. unfold DslPrimD.ret. apply implMD_ret. cbv beta.
    (* ==== +0x1300: the shared reload, then the accounting tail ==== *)
    pose proof MC5 as (LA5 & LBL5 & errv5 & _ & _ & _ & BAND5 & _).
    destruct (pconsts_cells F m5 BAND5) as [C136 C224].
    eapply (u13_s4 _ (ac_sp F) m5 FR5 fc5); [lia| lia| exact C136| exact C224|].
    apply evt_done. cbn [fst snd]. rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    rewrite <- (rc_okZ_eq rcz).
    assert (PRW5 : presP F (WD13 F) m m5).
    { eapply presP_trans; [exact PRW|]. eapply presP_weakenO; [| exact PR5]. intros a X. left. exact X. }
    assert (PRV5 : presP F (winVP F) m2 m5) by (eapply presP_trans; [exact PRV| exact PR5]).
    assert (PSC5 : pscratch F m5) by exact (pscratch_close F m m2 m5 scr sc2 sc3 h2 loc w AOK B0 B1 B2 B4 H2 HN PRW5 PRV5).
    assert (PRA5 : presP F (winArmP F) m m5).
    { eapply presP_weakenO; [| exact PRW5]. intros a [X|[_ X]]; right; right; right;
        unfold winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
    assert (DI5 : dinv (vnote_d_r2 true line dX)) by (apply vnote_d_r2_dinv; [exact (proj2 LL)| lia| exact DIX]).
    assert (AF5 : arm_frame d (vnote_d_r2 true line dX)).
    { apply (mf_arm_frame 7); [| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
      replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MFX| | lia| lia].
      apply vnote_d_r2_mf; [exact (proj2 LL)| exact (mf_pcfe _ _ _ MFX)]. }
    refine (acct_post_generic_r2 LR_FRAME LR_VM F 13%N d (vnote_d_r2 true line dX) m m5 st5 _ (rc_okZ rcz) (Z_to_bv 64 U13_RET_NOTE)
              y0 y1 y2 (Z_to_bv 64 rcz) (Z_to_bv 64 (nthN slot (pws cX) 0)) z0 z1 z2 z3 z4 z5 z6 z7 s2 y3 y4 y5 y6 FR5 fc5 _).
    refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSC5 (conj PRA5 (conj DI5 (conj AF5 FRM5)))))))))));
      [rewrite rc_okZ_eq; destruct (rcz =? 0); lia| cbn; lia].
  Qed.

  Theorem u13_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 13%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)). unfold P_S_OFF, P_LOCALS_OFF in SB3, SB4.
    (* the model: dtD_step 13 is zstepD 13 = op_def_reset_r2 *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d) with (zstepD 13%N d).
    rewrite Z13. unfold op_def_reset_r2P, op_def_reset_r2.
    change (ZArmsGen.want_def raw_malloc raw_free ps_so set_so_ps) with want_def_mP_r2.
    unfold arm_regsP. rewrite U13_ENTRY_arm. unfold wz in *.
    (* the S band at m: [264, 272) the hn word | [272, 504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB3 eq_refl) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h0 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBs) as [SH0 SH2]. cbn [cells_size csize Nat.add] in SH2.
    change (Z.of_nat 8) with 8 in SH2. replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h0 [] SH0) as N0. cbn [zcells zjunks app map firstn skipn] in N0.
    set (w264 := zjunk _) in N0. clear SBs SH0.
    (* ==== +0x1294: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix. eapply (u13_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact N0|].
    intros m1 N1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af & rp & PC1 & PC2 & PC3). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
      split; [| split].
      - eapply rw_cells_transport; [exact PC1| exact MU1| exact WM1| unfold const_cellsC; cbn; lia].
      - eapply rw_cells_transport; [exact PC2| exact MU1| exact WM1| unfold const_cells; cbn; lia].
      - eapply rw_cells_transport; [exact PC3| exact MU1| exact WM1| rewrite const_cellsB_size; cbn; lia]. }
    pose proof (arena_chain_blocks_of _ _ _ _ CH) as ABO.
    assert (MC1 : MemInvPc librep hp F d st m1 c).
    { eapply (minvc_reframe_r2 LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact ABO
                  | exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (repeat constructor; cbn; unfold P_LOCALS_OFF; lia).
      all: unfold zlength in *; lia. }
    assert (SH21 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (PR01 : presP F (WD13 F) m m1).
    { eapply (presP_of_munchU F st (LA ++ LBL) m m1 _ _ HP AOK MU1 WM1). constructor; [| constructor]. cbn. split; [lia|].
      intros a Ha. right. split; lia. }
    clear V REL CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 N0 MI1.
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_def (hn = SPF + 264) ==== *)
    eapply implMD_bind.
    { eapply (want_def_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact N1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U13_RET_WD) by (unfold U13_RET_WD; cbn; lia).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    destruct (HNC ltac:(lia)) as (w' & N2 & W'E). clear HNC.
    assert (PR02 : presP F (WD13 F) m m2) by (eapply presP_trans; [exact PR01| exact PR2]).
    assert (SH22 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (WD13 F) m1 m2); [exact SH21| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| cbn in Ha; lia]. }
    assert (MF02 : mf 6 d d2) by exact MF2.
    (* ==== +0x12a4: the NULL test ==== *)
    apply implM_prefix.
    eapply (u13_s1 _ (ac_sp F) pv m2 FR2 fc2); [exact PVR| |].
    - (* ===== want_def gave NULL: SKIP (+0x2178 li s10,2 ; j +0x2944) ===== *)
      intros PV0. destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (PSC2 : pscratch F m2).
      { eapply (pscratch_close F m m2 m2 scr sc2 sc3 h2 loc w');
          [exact AOK| exact SB0| exact SB1| exact SB2| exact SB4| exact SH22| exact N2| exact PR02| apply presP_refl]. }
      assert (PRA2 : presP F (winArmP F) m m2).
      { eapply presP_weakenO; [| exact PR02]. intros a [X|[_ X]]; right; right; right;
          unfold winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF02| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      refine (acct_post_generic_r2 LR_FRAME LR_VM F 13%N d d2 m m2 st2 c2 DSL_SKIP (Z_to_bv 64 U13_RET_WD) q0 q1 q2 s0 s1
                (Z_to_bv 64 pv) b1 b2 b3 b4 b5 b6 b7 s2 q3 q4 q5 q6 FR2 fc2 _).
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSC2 (conj PRA2 (conj DI2 (conj AF2 FRM2)))))))))));
        [unfold DSL_SKIP; lia| cbn; lia].
    - (* ===== a stream: deflateReset ===== *)
      intros PNZ. destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; apply PNZ; exact WRES].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst pv. unfold wz in W'E. subst w'.
      pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
      apply evt_done. cbn beta iota zeta.
      destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:ER. cbn beta iota zeta.
      (* ==== +0x12b0: deflateReset(s) (the slot re-filed at the old n: the site's post) ==== *)
      apply implM_prefix. eapply evt_cut.
      { eapply (deflateReset_siteO_r2 F d2 st2 m2 c2 slot z ds hnv); [exact AOK| exact MC2| exact DI2| exact SLT| exact NTH| | exact FRM2].
        unfold U13_RET_RS. vm_compute. reflexivity. }
      intros ms3 PO3. unfold dreset_postO in PO3. rewrite ER in PO3.
      destruct PO3 as (r0 & r1 & r2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3 & r4 & r5 & r6 & fc3 & m3 & -> & FRM3 & RCR & MC3 & DI3 & PR23).
      rewrite (ret_pc_even U13_RET_RS) by (unfold U13_RET_RS; cbn; lia).
      set (d3 := def_slot_set d2 slot (zr_strm zr) ds' hnv) in *.
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      assert (HL2 : length (d_h d2) = 16%nat) by exact (vw_h_len _ WF2).
      assert (N3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F _ m2 m3); [exact N2| exact PR23| lia| cbn; lia|]. cbn. intros a Ha X. unfold winVP, P_V_OFF in X. lia. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}).
      { unfold d3, def_slot_set. rewrite d_h_sd_h. apply nthN_set_nthN_same. rewrite HL2. lia. }
      assert (MF03 : mf 6 d d3).
      { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF02| | lia| lia]. unfold d3, def_slot_set.
        apply sd_h_mf. exact (mf_pcfe _ _ _ MF02). }
      assert (PRW3 : presP F (WD13 F) m m3).
      { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR23]. intros a X. left. exact X. }
      (* ==== +0x12b4: the rc test ==== *)
      eapply (u13_s2 _ (ac_sp F) (zr_rc zr) hnv m3 FR2 fc3); [lia| lia| exact RCR| exact HNR| exact MEMI3| exact N3| |].
      + (* ===== rc <> 0: the slot keeps n (no dsl_hset) ===== *)
        intros RNZ. apply evt_done.
        unfold ZArmsGen.hstore. apply implMD_modify_bind. cbn beta.
        destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [E|_]; [exfalso; unfold Z_OK in E; lia|].
        apply implM_prefix.
        exact (u13_tail F d m d3 m3 m2 c2 st2 slot (zr_strm zr) ds' hnv (zr_rc zr) scr sc2 sc3 h2 loc (Z_to_bv 64 hnv)
                 (Z_to_bv 64 U13_RET_RS) r0 r1 r2 (Z_to_bv 64 (zr_rc zr)) g1 g2 g3 g4 g5 g6 g7 s2 s10 r3 r4 r5 r6 FR2 fc3
                 AOK NOK NLE NSK ROOM MC3 DI3 MF03 SLT NTH3 PVP RCR SB0 SB1 SB2 SB4 SH22 N2 PRW3 PR23 FRM3).
      + (* ===== rc = 0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) (+0x12d4) ===== *)
        intros RZ. apply evt_done.
        unfold ZArmsGen.hstore. apply implMD_modify_bind. cbn beta.
        destruct (Z.eqb_spec (zr_rc zr) Z_OK) as [_|E]; [| exfalso; unfold Z_OK in E; lia].
        set (n4 := Z.land hnv (Z.lnot DEF_USED)).
        set (e4 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := n4 |}).
        assert (N4R : 0 <= n4 < 2^64).
        { unfold n4. change (Z.lnot DEF_USED) with (-257).
          assert (E : Z.land hnv (-257) = Z.land hnv (-257) mod 2^64).
          { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
            rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
          rewrite E. apply Z.mod_pos_bound. lia. }
        assert (WFC2 : vmc_wf c2).
        { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
          pose proof (vw_prog_len _ WF3) as PL. pose proof (vw_cfg_len _ WF3) as CL. pose proof ATOP_hi as AH.
          eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d3 c2 REL3 WF3);
            [unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia| unfold zlength in *; lia
            | exact (arena_head_range _ _ _ _ CH3)| exact (proj1 (VAT_lengths _ _ _ V3))]. }
        assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d3) h_empty) = h_kind e4 -> nthN j (pws c2) 0 <> nthN slot (pws c2) 0).
        { intros j Hj Kj. eapply (LR_WORDS_APART m3 d3 (pws c2) LA3 LBL3 j slot LR3); [lia| exact SLT| lia| |].
          - assert (INj : In (nthN j (d_h d3) h_empty) (d_h d3)).
            { rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF3). lia. }
            pose proof (LR_KINDS m3 d3 (pws c2) LA3 LBL3 _ LR3 INj) as ((KD & _) & _).
            destruct (KD Kj) as (zj & dsj & Ej). rewrite Ej. discriminate.
          - rewrite NTH3. discriminate. }
        apply implM_prefix. eapply evt_cut.
        { eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d3 c2 slot e4 (ac_sp F + 504) (nthN slot (pws c2) 0) n4 m3 FR2 fc3);
            [ exact V3| exact REL3| exact WF3| exact WFC2| lia| lia| unfold VSIZE; lia| exact MEMI3| exact SLT| reflexivity
            | rewrite NTH3; reflexivity| exact FIRST| reflexivity| apply LR_HP_SOME; lia| lia| exact N4R| unfold e4; cbn; unfold K_DEF; lia]. }
        intros ms4 PO4.
        destruct PO4 as (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m4 & -> & MU4 & WM4 & MEMI4 & V4 & REL4 & WFC4 & PWS4).
        set (c4 := VmCells.set_h c2 (set_nth (N.to_nat slot) (mv_h c2) (h_kind e4, nthN slot (pws c2) 0, n4))) in *.
        rewrite (ret_pc_even U13_RET_HS) by (unfold U13_RET_HS; cbn; lia).
        assert (ED4 : sd_h d3 (set_nthN slot (d_h d3) e4) = sd_h d2 (set_nthN slot (d_h d2) e4)).
        { unfold d3, def_slot_set. rewrite sd_h_twice, d_h_sd_h, set_nthN_twice. reflexivity. }
        rewrite ED4 in REL4.
        assert (STS : ds_status ds' = INIT_STATE \/ ds_status ds' = GZIP_STATE).
        { pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as RS. rewrite ER in RS. cbn in RS. apply RS. unfold Z_OK. lia. }
        assert (LR4 : librep m3 (sd_h d2 (set_nthN slot (d_h d2) e4)) (pws c4) LA3 LBL3).
        { rewrite PWS4, <- ED4. exact (LR_DEF_HN_CLEAR m3 d3 (pws c2) LA3 LBL3 slot (zr_strm zr) ds' hnv LR3 SLT NTH3 HNR STS). }
        assert (DI4 : dinv (sd_h d2 (set_nthN slot (d_h d2) e4))).
        { apply dinv_set_slot; [exact DI2| unfold e4; cbn; unfold K_DEF; lia| exact N4R| |].
          - unfold e4; cbn. unfold K_DEF. intros X. exfalso. lia.
          - intros bs [Eb|Eb]; unfold e4 in Eb; cbn in Eb; discriminate Eb. }
        assert (BAND4 : PCONSTS_any F m4).
        { destruct BAND3 as (af & rp & PC1 & PC2 & PC3). exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *.
          split; [| split].
          - eapply rw_cells_transport; [exact PC1| exact MU4| exact WM4| unfold const_cellsC; cbn; lia].
          - eapply rw_cells_transport; [exact PC2| exact MU4| exact WM4| unfold const_cells; cbn; lia].
          - eapply rw_cells_transport; [exact PC3| exact MU4| exact WM4| rewrite const_cellsB_size; cbn; lia]. }
        assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
        assert (MC4 : MemInvPc librep hp F (sd_h d2 (set_nthN slot (d_h d2) e4)) st2 m4 c4).
        { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d3 _ st2 m3 m4 _ c2 c4 LA3 LBL3 errv3);
            try first [exact V3| exact REL3| exact WF3| exact CH3| exact SCR3| exact HP3| exact LR4| exact AEF3| exact SO3| exact PAY3
                      | exact CFG3| exact IB13| exact IB23| exact IB33| exact ERR3| exact UP3| exact UR3| exact AUX3| exact AOK
                      | exact BAND4| exact MU4| exact WM4| exact MEMI4| exact ST4| exact REL4| exact (di_wf _ DI4)| exact V4| reflexivity].
          all: try (repeat constructor; cbn; unfold P_LOCALS_OFF; lia).
          all: try (unfold VAT, P_V_OFF; exact V4). }
        assert (PR34 : presP F (winVP F) m3 m4).
        { eapply (presP_of_munchU F st2 (LA3 ++ LBL3) m3 m4 _ _ HP3 AOK MU4 WM4). constructor; [| constructor]. cbn. split; [lia|].
          intros a Ha. unfold winVP, P_V_OFF. lia. }
        assert (PRW4 : presP F (WD13 F) m m4).
        { eapply presP_trans; [exact PRW3|]. eapply presP_weakenO; [| exact PR34]. intros a X. left. exact X. }
        assert (PRV4 : presP F (winVP F) m2 m4) by (eapply presP_trans; [exact PR23| exact PR34]).
        assert (MF04 : mf 6 d (sd_h d2 (set_nthN slot (d_h d2) e4))).
        { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF02| | lia| lia]. apply sd_h_mf. exact (mf_pcfe _ _ _ MF02). }
        assert (NTH4 : nthN slot (d_h (sd_h d2 (set_nthN slot (d_h d2) e4))) h_empty = e4).
        { rewrite d_h_sd_h. apply nthN_set_nthN_same. rewrite HL2. lia. }
        rewrite <- PWS4.
        exact (u13_tail F d m _ m4 m2 c4 st2 slot (zr_strm zr) ds' n4 (zr_rc zr) scr sc2 sc3 h2 loc (Z_to_bv 64 hnv)
                 (Z_to_bv 64 U13_RET_HS) y5 y6 y7 y10 (Z_to_bv 64 K_DEF) (Z_to_bv 64 (nthN slot (pws c4) 0)) (Z_to_bv 64 (nthN slot (pws c4) 0))
                 (Z_to_bv 64 n4) y15 y16 y17 s2 s10 r3 r4 r5 r6 FR2 fc3
                 AOK NOK NLE NSK ROOM MC4 DI4 MF04 SLT NTH4 ltac:(rewrite PWS4; exact PVP) RCR SB0 SB1 SB2 SB4 SH22 N2 PRW4 PRV4 FRM3).
  Qed.

  (** THE SEGMENT: U_A13_stmt = arm_stmtPxB 13 (the x form by ArmStmtP.arm_stmtPx_of, the budget lift by the published
      sites/du/ArmBud_r2.arm_stmtPxB_of0, RULING    ) *)
  Theorem U_A13_proof : U_A13_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A13_stmt. apply ArmBud_r2.arm_stmtPxB_of0; [apply arm_stmtPx_of; exact u13_core| exact BK13| exact BKK13].
  Qed.
End U13.
