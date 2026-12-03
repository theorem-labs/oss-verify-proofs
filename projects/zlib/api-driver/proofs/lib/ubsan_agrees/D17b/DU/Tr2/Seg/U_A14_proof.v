(*                        (successor of          ; api r2          UBSAN, pin             ubsan         , lps         ):
   THE PROOF OF ROW U_A14 = UBSan ARM 14 (OP_INF_NEW) of the r2 UBSan target_run: U_A14_stmt (               , tree
   D17b/DU/Tr2/Seg/U_A14.v) = D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 14, librep and hp FREE (R1, R7).
   ROUTE (        UBSan section: dsl_step is inlined in the r2 UBSan target_run, so the arm has the plain shape): the 11-15 plain
   proof w2                        (Section Arm14O, inf_new_O l.302-749), in the r2 form of          's published plain twin
   (c9d64b5354f6), with the r2 UBSan values; the r2 UBSan arm calls dsl_u8 (x2), dsl_flag, new_stream (dsl_zalloc + the hook
   stores), inflateInit_ / inflateInit2_, dsl_note, note_msg, dsl_hput OUT OF LINE (11-15 UBSan route D17b/DU/Sp/A14.v).
   The machine pieces: SegUA14b.U_A14_walk (symbol + offset). The budget lift: du/ArmBud_r2.arm_stmtPxB_of0 (   ).
   SECTION HYPOTHESES (R1,    , R3,    ,    ,    ; 11-15 source w2 D17b/DP/Sp/P_infnewO.v Section Arm14O unless noted):
   - LR_FRAME, LR_VM, LR_ARENA, LR_FA_READY: arm_machP field shapes lr_frame / lr_vm / lr_arena / lr_fa_ready (   ) for
     srep_def_frame l.279, srep_inf_frame l.281, trep_frame l.283, trep_fp l.285, trep_arena l.286, LibRepP.lux_fa_ready (l.434);
   - MALLOC : rmalloc_stmt (l.291), TW : towrite_stmt (l.292,    ), Z14 (l.296;         op 14 unchanged), BK14 / BKK14 (   );
   - R3 sites (                 ): dsl_flag_spec_r2 (11-15 UBSan D17b/DU/Sp/H_flag.v:65), new_stream_siteA_r2 (11-15 UBSan
     A_sites.v:168 zalloc_siteA + the inline hook stores; plain P_zinlO zinl_mallocO / zinl_grantO / zinl_close2O l.413-486),
     inflateInit2_siteO_r2 / inflateInit__siteO_r2 (   ; ZI l.293, ZI_INIT_ l.294 + A_pendCP pend_close / plain_close l.584 /
     l.660), note_siteG_r2 (A_noteGO.note_siteG l.592 / l.666), note_msg_siteO_r2 (PA_notemsg.note_msg_siteO l.703),
     hput_siteL_r2 = du/PendRep_r2.hput_siteL_stmt_r2 (   ; HPUT l.295), acct_post_generic_r2 (du/acct_post_r2; ACCT l.300 =
     P_infO_lib.acct_from_tailK + P_tails' tails l.406 / l.734).
   Library modules imported, BUILT in       (   ,    ): D17b/DU/Sp/U_u8 (dsl_u8_spec), D17b/DU/Tr2/Sp/{P_aflag, PA_fr_lib,
   PA_minv, PA_hnO, PA_model, PA_lib}, ArmD/A26D (choiceD, dsl_choice_run), DslSpec/ArmKitP (mf).
   Small pure lemmas restated by     (11-15 source at each). Every proof is closed with Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Cells Frame.   (* the machine pieces' frame vocabulary *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslRunD DslZlibD SpinePure ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_aflag PA_fr_lib PA_minv PA_hnO PA_model PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 LibRepGrant_r2 PendRep_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import inflateInit2_siteO_r2 inflateInit__siteO_r2 note_siteG_r2 note_msg_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import new_stream_siteA_r2.   (* 9c11f62f, placed in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A14.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** The machine pieces (merged from src/seg/U_A14_walk.v; its header follows) *)
(* ===================================================================== *)
(*                       THE MACHINE PIECES OF r2 UBSAN ARM 14 (OP_INF_NEW), INLINED in target_run (api r2         ,
   pin             ubsan         , lps         ). Raw fragments over mkR, each ending at a callee's entry or at the shared
   accounting tail target_run+0x2944 (P_ACCT); no invariant. The port of the 11-15 plain head D17b/DP/Sp/P_infnewO_head.v
   (n14_s0 / n14_modeC / n14_note1 / n14_note2 / n14_noted_ok / n14_noted_err / n14_put_back), with the r2 UBSan code: in
   r2 UBSan dsl_u8, dsl_flag, new_stream, dsl_note, note_msg and dsl_hput are OUT OF LINE calls (the plain 11-15 image
   inlined the flag and dsl_zalloc). Read off the r2 UBSan pin (objdump, function-relative):
     target_run+0x674  add a0,sp,504 ; jal dsl_u8 (ra +0x67c)                                         u14_w_entry
     target_run+0x67c  and s1,a0,7 (base k) ; add a0,sp,504 ; jal dsl_u8 (ra +0x688)                   u14_w_b1
     target_run+0x688  b2 mod 5 by the 205 multiply into s0 ; add a0,sp,504 ; jal dsl_flag (ra +0x6ac) u14_w_b2
     target_run+0x6ac  zext.b a1,s0 ; mv s0,a0 (plain) ; the mode switch (+0x6c0, +0x6d8, +0x1d2c, +0x2138, +0x2140)
                       -> s1 = windowBits ; +0x2144 add a0,sp,504 ; jal new_stream (ra +0x214c)          u14_w_mode
     target_run+0x214c beqz a0 -> +0x2178 li s10,2 ; j +0x2944 (SKIP)                                    u14_w_null
                       mv s2,a0 ; plain: inflateInit_(s, "1.4", 112) (ra +0x216c)                       u14_w_i1
                                  else : inflateInit2_(s, wb, "1.4", 112) (ra +0x2198)                  u14_w_i2
     target_run+0x216c mv s3,a0 ; li s1,15 ; j +0x219c ; dsl_note(V, fmt, wb, plain, rc) (ra +0x21b8)   u14_w_n1
     target_run+0x2198 mv s3,a0 ; dsl_note(V, fmt, wb, plain, rc) (ra +0x21b8)                         u14_w_n2
     target_run+0x21b8 beqz s3: rc = 0 -> +0x21d0 dsl_hput(V, 4, s, wb + 64) (ra +0x21e4)              u14_w_ok
                                rc <> 0 -> note_msg(V, s) (ra +0x21c8)                                 u14_w_err
     target_run+0x21c8 li s10,1 ; j +0x18b8 ; ld s3,224(sp) ; j +0x2944 (LIBERR)                        u14_w_msgback
     target_run+0x21e4 li s10,0 ; j +0x18b8 ; ld s3,224(sp) ; j +0x2944 (OK)                            u14_w_putback
   target_run+0x6d4 (j +0x2138 when the mode byte is neither 0 nor 1 after the 1 >= mode test) is never reached. *)

(** ** the cut points (symbol plus offset) *)
Definition U14_ENTRY : Z := (addr! (AddrU.f_target_run + 0x674)).      (** = P_ARM_ENTRY 14 *)
Definition U14_RET_B1 : Z := (addr! (AddrU.f_target_run + 0x67c)).     (** ra of the first jal dsl_u8 *)
Definition U14_RET_B2 : Z := (addr! (AddrU.f_target_run + 0x688)).     (** ra of the second jal dsl_u8 *)
Definition U14_RET_FL : Z := (addr! (AddrU.f_target_run + 0x6ac)).     (** ra of the jal dsl_flag *)
Definition U14_RET_NS : Z := (addr! (AddrU.f_target_run + 0x214c)).    (** ra of the jal new_stream *)
Definition U14_RET_I1 : Z := (addr! (AddrU.f_target_run + 0x216c)).    (** ra of the jal inflateInit_ *)
Definition U14_RET_I2 : Z := (addr! (AddrU.f_target_run + 0x2198)).    (** ra of the jal inflateInit2_ *)
Definition U14_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x21b8)).  (** ra of the jal dsl_note *)
Definition U14_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x21c8)).   (** ra of the jal note_msg *)
Definition U14_RET_HPUT : Z := (addr! (AddrU.f_target_run + 0x21e4)).  (** ra of the jal dsl_hput *)
Definition U14_FMT : Z := AddrU.a_target_run_67.                       (** "inf_new wb=%d plain=%d rc=%d\n" *)
Definition U14_ZVER : Z := AddrU.a_target_run_24.                      (** "1.4" (ZLIB_VERSION) *)

Lemma U14_ENTRY_arm : U14_ENTRY = P_ARM_ENTRY 14.
Proof. vm_compute. reflexivity. Qed.

Local Ltac unf := unfold U14_ENTRY, U14_RET_B1, U14_RET_B2, U14_RET_FL, U14_RET_NS, U14_RET_I1, U14_RET_I2, U14_RET_NOTE,
                         U14_RET_MSG, U14_RET_HPUT, U14_FMT, U14_ZVER, P_ACCT in *.

(* the windowBits of OP_INF_NEW from the base byte k (base = 8 + k) and the mode md (dsl.c fa6ddf48 l.1206-1212) is the
   model's own ZArmsGen.iwb_of (8 + k) (Z.to_N md) (11-15 DslSpec/ZArmsGen.v l.168; RULING      no copy under a new name) *)

(** a bit-vector equation in one byte variable [b], by enumeration of the 256 bytes *)
Ltac byte_eq b Hb :=
  apply bv_eq;
  lazymatch goal with
  | |- ?L = ?R =>
      let f0 := eval pattern b in (Z.eqb L R) in
      lazymatch f0 with
      | ?f _ =>
          let E := fresh "EB" in
          pose proof (byte_cases f ltac:(vm_compute; reflexivity) b Hb) as E;
          cbv beta in E; apply Z.eqb_eq in E; exact E
      end
  end.

(* ===================================================================== *)
(** ** target_run+0x674: the first operand byte *)
(* ===================================================================== *)
Lemma u14_w_entry : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_B1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf.
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x67c: back from dsl_u8 with byte 1: s1 = b1 & 7 ; the second byte *)
(* ===================================================================== *)
Lemma u14_w_b1 : forall (Q : machine_state -> Prop) (SP b1 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= b1 < 256 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_B2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (b1 mod 8)) (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_u8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_B1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB B1 K. unf.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall w9 : word, w9 = Z_to_bv 64 (b1 mod 8) ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 w9 (Z_to_bv 64 b1) x11 x12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x680))) fc None mx (seg_rom psegs))) end.
  { intros w9 ->. zstep. zstep. exact K. }
  eapply KK. clear KK K. byte_eq b1 B1.
Qed.

(* ===================================================================== *)
(** ** target_run+0x688: back from dsl_u8 with byte 2: s0 = b2 mod 5 (205 multiply) ; the flag *)
(* ===================================================================== *)
Lemma u14_w_b2 : forall (Q : machine_state -> Prop) (SP b2 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= b2 < 256 ->
  (forall z11 z12 : word,
     evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_FL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (b2 mod 5)) x9 (Z_to_bv 64 (SP + 504)) z11 z12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_flag) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_B2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB B2 K. unf.
  (* zext.b a1,a0 ; li a2,205 ; mul a1,a1,a2 ; srl a1,a1,10 ; sll a2,a1,2 ; subw a0,a0,a1 ; subw s0,a0,a2 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall w8 w10 z11 z12 : word, w8 = Z_to_bv 64 (b2 mod 5) ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 w8 x9 w10 z11 z12 x13 x14 x15 x16 x17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x6a4))) fc None mx (seg_rom psegs))) end.
  { intros w8 w10 z11 z12 ->. zstep. zstep. apply K. }
  eapply KK. clear KK K. byte_eq b2 B2.
Qed.

(** one step, then a branch if the step left one (the side refuted by zify_cond + lia) *)
Ltac zb := zstep; try (let B := fresh "BRK" in first [ br_t B; try clear B | br_f B; try clear B ]).

(* ===================================================================== *)
(** ** target_run+0x6ac: back from dsl_flag: s0 = plain ; the mode switch -> s1 = windowBits ; new_stream *)
(* ===================================================================== *)
Lemma u14_w_mode : forall (Q : machine_state -> Prop) (SP k md fl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= k < 8 -> 0 <= md < 5 ->
  (forall z11 z12 : word,
     evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_NS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fl) (Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N md))) (Z_to_bv 64 (SP + 504))
                      z11 z12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_new_stream) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 md) (Z_to_bv 64 k) (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_FL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K8 M5 K. unf.
  assert (KB : 0 <= k < 256) by lia.
  (* + 0x2144: add a0,sp,504 ; jal new_stream, from any s1 = the windowBits *)
  assert (KK : forall (w9 w10 z11 z12 : word), w9 = Z_to_bv 64 (ZArmsGen.iwb_of (8 + k) (Z.to_N md)) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 fl) w9 w10 z11 z12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2144))) fc None m (seg_rom psegs))).
  { intros w9 w10 z11 z12 ->. zstep. zstep. apply K. }
  clear K.
  assert (MD : md = 0 \/ md = 1 \/ md = 2 \/ md = 3 \/ md = 4) by lia.
  destruct MD as [->|[->|[->|[->| ->]]]].
  - (* mode 0: zext.b ; li ; mv ; bge (taken) ; add s1,s1,8 ; bnez a1 (not taken) ; j + 0x2144 *)
    zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  - (* mode 1: ... bnez a1 (taken) ; li a0,1 ; beq (taken) ; neg s1,s1 ; j + 0x2144 *)
    zb. zb. zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  - (* mode 2: bge (not taken) ; j + 0x1d2c ; li a0,2 ; beq (taken) ; + 0x2140 add s1,s1,24 *)
    zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  - (* mode 3: ... beq (not taken) ; li a0,3 ; bne (not taken) ; add s1,s1,40 ; j + 0x2144 *)
    zb. zb. zb. zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
  - (* mode 4: ... bne (taken) ; + 0x2138 li s1,0 ; j + 0x2144 *)
    zb. zb. zb. zb. zb. zb. zb. zb. zb. zb. zb.
    eapply KK. byte_eq k KB.
Qed.

(* ===================================================================== *)
(** ** target_run+0x214c: back from new_stream *)
(* ===================================================================== *)
(** the arena refused (a0 = 0): + 0x2178 li s10,2 ; j + 0x2944 *)
Lemma u14_w_null : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_NS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf.
  zb. zb. zb. exact K.
Qed.

(** granted (a0 = s <> 0), plain: s2 = s ; inflateInit_(s, "1.4", 112) *)
Lemma u14_w_i1 : forall (Q : machine_state -> Prop) (SP sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < sv < 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_I1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) x9 (Z_to_bv 64 sv) (Z_to_bv 64 U14_ZVER) (Z_to_bv 64 112)
                   x13 x14 x15 x16 x17 (Z_to_bv 64 sv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_inflateInit_) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_NS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SV K. unf.
  zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w11 : word), w11 = Z_to_bv 64 AddrU.a_target_run_24 ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 1) x9 w10 w11 x12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 sv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2160))) fc None mx (seg_rom psegs))) end.
  { intros w10 w11 ->. zb. zb. zb. exact K. }
  zb. zb. eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.

(** granted, not plain: s2 = s ; inflateInit2_(s, wb, "1.4", 112) *)
Lemma u14_w_i2 : forall (Q : machine_state -> Prop) (SP sv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < sv < 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_I2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 sv) x9 (Z_to_bv 64 U14_ZVER) (Z_to_bv 64 112)
                   x14 x15 x16 x17 (Z_to_bv 64 sv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_inflateInit2_) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 (Z_to_bv 64 sv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_NS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SV K. unf.
  zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w12 : word), w12 = Z_to_bv 64 AddrU.a_target_run_24 ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 0) x9 w10 x11 w12 x13 x14 x15 x16 x17
                       (Z_to_bv 64 sv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2188))) fc None mx (seg_rom psegs))) end.
  { intros w10 w12 ->. zb. zb. zb. zb. exact K. }
  zb. zb. eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.

(* ===================================================================== *)
(** ** back from the init: s3 = rc ; the note's arguments ; jal dsl_note *)
(* ===================================================================== *)
(** + 0x216c (plain): mv s3,a0 ; li s1,15 ; j + 0x219c ; the arguments *)
Lemma u14_w_n1 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 15) (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U14_FMT)
                   (Z_to_bv 64 15) x8 x10 x15 x16 x17 x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_I1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf.
  zb. zb. zb. zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w11 : word), w11 = Z_to_bv 64 AddrU.a_target_run_67 ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 15) w10 w11 x12 x13 x14 x15 x16 x17
                       x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x21a4))) fc None mx (seg_rom psegs))) end.
  { intros w10 w11 ->. zb. zb. zb. zb. zb. exact K. }
  zb. eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.

(** + 0x2198 (not plain): mv s3,a0 ; the arguments *)
Lemma u14_w_n2 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U14_FMT)
                   x9 x8 x10 x15 x16 x17 x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_I2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unf.
  zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w10 w11 : word), w11 = Z_to_bv 64 AddrU.a_target_run_67 ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 w10 w11 x12 x13 x14 x15 x16 x17
                       x18 x10 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x21a4))) fc None mx (seg_rom psegs))) end.
  { intros w10 w11 ->. zb. zb. zb. zb. zb. exact K. }
  zb. zb. eapply KK. apply bv_eq; vm_compute; reflexivity.
Qed.

(* ===================================================================== *)
(** ** target_run+0x21b8: back from the note: the rc test *)
(* ===================================================================== *)
(** rc = 0: + 0x21d0 dsl_hput(V, 4, s, wb + 64) *)
Lemma u14_w_ok : forall (Q : machine_state -> Prop) (SP wb : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= wb < 2^31 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb) (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 4)
                   x18 (Z_to_bv 64 (wb + 64)) x14 x15 x16 x17 x18 (Z_to_bv 64 0) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_hput) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 0) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB WB K. unf.
  zb.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    assert (KK : forall (w13 : word), w13 = Z_to_bv 64 (wb + 64) ->
      evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 wb) x10 x11 x12 w13 x14 x15 x16 x17
                       x18 (Z_to_bv 64 0) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x21d4))) fc None mx (seg_rom psegs))) end.
  { intros w13 ->. zb. zb. zb. zb. exact K. }
  zb. eapply KK. apply Z_to_bv_eqm. rewrite ?unsigned_lit_wrap, ?Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

(** rc <> 0: note_msg(V, s) *)
Lemma u14_w_err : forall (Q : machine_state -> Prop) (SP rc : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rc < 2^31 -> rc <> 0 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) x18 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rc) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 rc) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RCR RN K. unf.
  zstep.
  if_cases Br.
  { exfalso. zify_cond Br.
    rewrite ?Z_to_bv_unsigned in Br. unfold bv_wrap, bv_modulus in Br. change (2 ^ Z.of_N 64) with 18446744073709551616 in Br.
    try (change 18446744073709551615 with (Z.ones 64) in Br; rewrite Z.land_ones in Br by lia; change (2 ^ 64) with 18446744073709551616 in Br).
    revert Br. clear - RCR RN. intros Br. Z.div_mod_to_equations. lia. }
  zb. zb. zb. exact K.
Qed.

(* ===================================================================== *)
(** ** back from note_msg / dsl_hput: s10 = rc ; + 0x18b8 ld s3,224(sp) (the FNV basis, band B word 9) ; j + 0x2944 *)
(* ===================================================================== *)
Lemma u14_w_msgback : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> rw_cells psegs m (SP + P_BANDB_OFF) (const_cellsB k rep) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) x20 x21 x22 x23 x24 x25 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BB K. unf.
  unfold P_BANDB_OFF, const_cellsB, P_FNV_BASIS in *.
  zb. zb. zb. zb. exact K.
Qed.

Lemma u14_w_putback : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (rep : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> rw_cells psegs m (SP + P_BANDB_OFF) (const_cellsB k rep) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB BB K. unf.
  unfold P_BANDB_OFF, const_cellsB, P_FNV_BASIS in *.
  zb. zb. zb. zb. exact K.
Qed.

(* ===================================================================== *)
(** ** The proof *)
(* ===================================================================== *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the note's line (   ; 11-15 w2 D17b/DP/Sp/P_infnewO.v l.107-120) *)
(* ===================================================================== *)
Definition in_line14 (wb pl rc : Z) : list Z := s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ pl ++ s" rc=" ++ sdecZ rc ++ nl.
Lemma in_line14_len : forall a b e, 1 <= zlength (in_line14 a b e) <= 239.
Proof.
  intros a b e. unfold in_line14, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length a) as L1. pose proof (PA_model.sdecZ_length b) as L2. pose proof (PA_model.sdecZ_length e) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ a). generalize dependent (sdecZ b). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma in_line14_bytes : forall a b e, Forall (fun ch => 0 <= ch < 256) (in_line14 a b e).
Proof.
  intros a b e. unfold in_line14, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the r2 UBSan format string at target_run's literal U14_FMT (= AddrU.a_target_run_67) is dsl.c's "inf_new wb=%d plain=%d
    rc=%d\n" (Printf_zfmts.ZF_inf_new_wb), as note_siteG_r2 asks (11-15: [vm_compute; reflexivity] at P_infnewO.v:597) *)
Lemma u14_fmt_static : fmt_static_r2 U14_FMT ZF_inf_new_wb = true.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** the model (11-15 P_infnewO.v l.77-104; r2 text as          's)     *)
(* ===================================================================== *)
Definition n14_create_k (plain : bool) (wb0 : Z) : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  let wb := if plain then 15 else wb0 in
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb)) ;;
  let '(os, zr) := r in
  znote ps_so set_so_ps (s"inf_new wb=" ++ sdecZ wb ++ s" plain=" ++ sdecZ (if plain then 1 else 0) ++ s" rc=" ++ sdecZ (zr_rc zr) ++ nl) ;;;
  match os with
  | Some ist =>
      if zr_rc zr =? Z_OK then
        _ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free)) K_INF (Some (ZO_inf (zr_strm zr) ist)) (wb + WB_BIAS) ;; OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret DSL_OK
      else (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret DSL_LIBERR)
  | None => ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret DSL_LIBERR
  end.

Lemma op_inf_new14_unfold : ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps =
  (bs <- DslPrimD.dsl_choice 8 ;; md <- DslPrimD.dsl_choice 5 ;;
   plain <- DslPrimD.dsl_flag ;;
   ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
   if negb ok then OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP
   else n14_create_k plain (ZArmsGen.iwb_of (8 + Z.of_N bs) md)).
Proof. reflexivity. Qed.

Lemma n14_init_eq : forall (plain : bool) wb0,
  ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) req_fa G0
    (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else (if plain then 15 else wb0)))
  = ZHooksD.zliftD raw_malloc raw_free (T:=DslZlib.zt) (H:=DslZlib.zobj) req_fa G0
    (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb0)).
Proof. intros [|] wb0; reflexivity. Qed.

(* ===================================================================== *)
(** ** small pure lemmas (   )                                             *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_arm_lib.v l.76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v l.101 *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v l.111 *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v l.139: a note's signed 32-bit register argument as args_static_r2 wants it *)
Local Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].

(** the choice byte on the D-side is a 0-graded frame (11-15 PA_model.v l.151 u8D_prstep + l.158 prstep_mf, over du/PendRep_r2's
    u8D_r2;          's text) *)
Lemma u8D_r2_mf0 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8D_r2 d)).
Proof.
  intros d LE. unfold u8D_r2. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply mf_refl; lia|].
  destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** dsl_hput's D-state step, seen through mf (11-15 P_infnewO.v l.123 mf0_hput_shape14; over u8D_r2) *)
Lemma mf0_hput_shapeO : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D_r2 dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (u8D_r2_mf0 dA PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 P_infnewO.v l.131 *)
Lemma nodup_app3_14 {X} (l1 l2 : list X) : List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  revert l2. induction l1 as [|a l IH]; intros l2 N1 N2 D; [exact N2|]. inversion N1 as [|? ? Hn N1']; subst. cbn [app]. constructor.
  - intros Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (Hn Hin)| exact (D a (or_introl eq_refl) Hin)].
  - apply IH; [exact N1'| exact N2|]. intros x Hx Hy. exact (D x (or_intror Hx) Hy).
Qed.

(** (11-15 H_wantinfP.v:45) the create-path windowBits from the two choice bytes *)
Definition wi_wbP (v : vmc) (P : list byte) : Z :=
  ZArmsGen.iwb_of (8 + u8_val v P mod 8) (Z.to_N (u8_val (set_pc v (u8_pc v)) P mod 5)).

(** two program choices (11-15 A_wantdefO.v l.67-77, A_wantinfO.v l.59;          's r2 text over the free hp) *)
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma choices2_simO : forall (hp : option DslZlib.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
  let P := to_bytes (d_prog d) in
  vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 8 d)))) (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
  /\ vm_wf (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ dkeep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ prstep d (snd (choiceD 5 (snd (choiceD 8 d))))
  /\ ZArmsGen.iwb_of (8 + Z.of_N (fst (choiceD 8 d))) (fst (choiceD 5 (snd (choiceD 8 d)))) = wi_wbP c P
  /\ -15 <= wi_wbP c P <= 47.
Proof.
  intros hp PAY CFG d c REL WF P.
  assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
            fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
            /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
  { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
    unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
    split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
  destruct (STEP 8%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
  destruct (STEP 5%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
  rewrite F1, F2.
  pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (set_pc c (u8_pc c)) P) as B2.
  split; [exact R2|]. split; [exact W2|].
  split; [eapply dkeep_trans; [exact K1| exact K2]|].
  split; [eapply prstep_transW; [exact S1| exact S2]|].
  set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
  pose proof (Z.mod_pos_bound b1 8 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 5 eq_refl) as M2.
  split.
  - unfold wi_wbP. fold b1 b2. f_equal.
    + rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity.
    + rewrite Z2N.inj_mod by lia. reflexivity.
  - unfold wi_wbP, ZArmsGen.iwb_of. fold b1 b2.
    repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; lia.
Qed.

(** the grant's D-state (11-15 PA_zsite.v l.68-85, A_wantdefO.v l.80), over du/dsl_zalloc_spec_r2's zgrant *)
Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** the init's D-state move (11-15 P_infnewO.v l.555 MF71;          's one-lemma form) *)
Lemma mf_init_shape : forall (d : DS) nb n, d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + 1 ->
  mf 1 d (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n).
Proof. intros d nb n PC AN. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** the init's D-state keeps dinv (11-15 P_infnewO.v l.547 DI1;          's one-lemma form) *)
Lemma dinv_init_shape : forall (d : DS) nb n, dinv d -> d_alloc_n d <= n <= d_alloc_n d + 1 -> n < 2^31 ->
  (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < n) -> List.NoDup (map fst nb) ->
  (forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) ->
  dinv (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n).
Proof.
  intros d nb n DI AN ANB IDS NDnb FRS. destruct DI as [W L Ar H0 HB [FI ND]]. constructor; cbn; try assumption.
  - destruct W; constructor; cbn; try assumption; lia.
  - split.
    + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS (fst x) (in_map _ _ _ Hx)); lia|].
      eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
    + rewrite map_app. apply nodup_app3_14; [exact NDnb| exact ND|].
      intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex).
Qed.

(* ===================================================================== *)
(** ** frame facts over the r2 UBSan window (   ; 11-15 P_infnewO.v l.223 presP_W17V14's pattern) *)
(* ===================================================================== *)
(** a footprint in the stack below SPF (above the floor) or in V keeps what [presP F (winVP F)] protects *)
Lemma presP_headV {rc : runConstT} : forall F st L m m' W,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_V_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF + 648)) W ->
  presP F (winVP F) m m'.
Proof.
  intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ winVP F x)) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. unfold winVP, P_V_OFF in H1, F1. lia. }
  unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; assumption.
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. left. lia.
  - unfold ralloc_static in NU. apply OUT. left. lia.
Qed.

(** the five pscratch cells lie at/above SPF and outside V: a presP over winVP keeps them (         's pscratch_presV, the
    r2 UBSan five-band pscratch) *)
Lemma pscratch_presV {rc : runConstT} : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
Proof.
  intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
  split; [exists scr; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S0| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  split; [exists sc2; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S1| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  split; [exists sc3; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S2| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  split; [exists hl; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S3| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia]|].
  exists loc; eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S4| exact PR| lia| cbn; lia| intros a Ha X; unfold winVP, P_V_OFF in X; cbn in Ha; lia].
Qed.

Lemma presP_winVP_arm {rc : runConstT} : forall F m m', presP F (winVP F) m m' -> presP F (winArmP F) m m'.
Proof.
  intros F m m' PR. eapply presP_weakenO; [| exact PR]. intros a X. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia.
Qed.

(* ===================================================================== *)
(** ** two machine joins over the plain choice (11-15 P_infnewO.v l.142 n14_note_any's pattern) *)
(* ===================================================================== *)
(** back from new_stream with a0 = s <> 0: plain -> inflateInit_(s, "1.4", 112), else inflateInit2_(s, wb, "1.4", 112) *)
Lemma u14_w_init_any : forall (plain : bool) (Q : machine_state -> Prop) (SP sv wb : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < sv < 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 (if plain then U14_RET_I1 else U14_RET_I2)) (Z_to_bv 64 SP) x3 x4 x5 x6 x7
                   (Z_to_bv 64 (if plain then 1 else 0)) (Z_to_bv 64 wb) (Z_to_bv 64 sv)
                   (Z_to_bv 64 (if plain then U14_ZVER else wb)) (Z_to_bv 64 (if plain then 112 else U14_ZVER)) (if plain then x13 else Z_to_bv 64 112)
                   x14 x15 x16 x17 (Z_to_bv 64 sv) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (if plain then AddrU.f_inflateInit_ else AddrU.f_inflateInit2_)) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (if plain then 1 else 0)) (Z_to_bv 64 wb) (Z_to_bv 64 sv)
                   x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U14_RET_NS) fc None m (seg_rom psegs)).
Proof.
  intros [|] Q SP sv wb m F fc x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SP0 SPB SV K.
  - eapply u14_w_i1; [exact SP0| exact SPB| exact SV| exact K].
  - eapply u14_w_i2; [exact SP0| exact SPB| exact SV| exact K].
Qed.

(** back from inflateInit_ (plain) or inflateInit2_: the note's arguments, one statement for both returns *)
Lemma u14_note_any : forall (plain : bool) (Q : machine_state -> Prop) (SP wb0 : Z) (rcw : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (if plain then 1 else 0)) (Z_to_bv 64 (if plain then 15 else wb0))
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U14_FMT) (Z_to_bv 64 (if plain then 15 else wb0)) (Z_to_bv 64 (if plain then 1 else 0)) rcw
                   x15 x16 x17 x18 rcw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (if plain then 1 else 0)) (Z_to_bv 64 wb0) rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (if plain then U14_RET_I1 else U14_RET_I2)) fc None m (seg_rom psegs)).
Proof.
  intros [|] Q SP wb0 rcw m F fc x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 SP0 SPB K.
  - eapply u14_w_n1; [exact SP0| exact SPB| exact K].
  - eapply u14_w_n2; [exact SP0| exact SPB| exact K].
Qed.

Section ArmU14.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** laws of the free representation (     the arm_machP field shapes lr_frame, lr_vm, lr_arena, lr_fa_ready of
      D17b/DU/Tr2/ArmStmtP; 11-15 P_infnewO.v l.279-287 and LibRepP.lux_fa_ready used l.434) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]].
  (** the libc contract, towrite, the model equation, the budget lift (l.291, l.292 /    , l.296 / R4,    ) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z14 : zstepD 14%N = ZArmsGen.op_inf_new raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK14 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.
  Hypothesis BKK14 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 14%N.
  (** the shared sites (R3,    ,                       ) *)
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis new_stream_siteA_r2 : new_stream_siteA_r2_stmt librep hp.
  Hypothesis inflateInit2_siteO_r2 : inflateInit2_siteO_r2_stmt librep hp.
  Hypothesis inflateInit__siteO_r2 : inflateInit__siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.

  (** THE HEAD (machine): target_run+0x674 .. new_stream's entry: dsl_u8, dsl_u8, dsl_flag (the R3 site), the mode switch *)
  Lemma u14_head : forall (Q : machine_state -> Prop) (SP lo : Z) (v : vmc) (P : list byte) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
    VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
    flag_ok (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) ->
    stk psegs m lo SP -> lo + 16 <= SP -> mv_prog v + mv_prog_len v <= lo ->
    (forall (m' : mem) (z11 z12 z13 : word),
       munch [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       VAT psegs m' (SP + 504) (flag_vmc (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P) ->
       u8ro psegs m' (mv_prog v) P -> stk psegs m' lo SP ->
       evt psegs Q (MS (mkR (Z_to_bv 64 U14_RET_NS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7
                            (Z_to_bv 64 (flag_val (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P))
                            (Z_to_bv 64 (wi_wbP v P)) (Z_to_bv 64 (SP + 504))
                            z11 z12 z13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             FR (Z_to_bv 64 AddrU.f_new_stream) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 U14_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB V PB MI PRE FOK ST LO16 PLO K.
    pose proof (u8_val_range v P) as B1. pose proof (u8_val_range (set_pc v (u8_pc v)) P) as B2.
    (* + 0x674: the first byte *)
    eapply u14_w_entry; [exact SP0| exact SPB|].
    eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) v P m FR fc); [exact V| exact PB| exact MI| exact PRE]|].
    intros ms1 PO1. unfold dsl_u8_post in PO1. destruct PO1 as (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    replace (ret_pc (Z_to_bv 64 U14_RET_B1)) with (Z_to_bv 64 U14_RET_B1) by (apply bv_eq; vm_compute; reflexivity).
    (* + 0x67c: s1 = b1 mod 8 ; the second byte *)
    eapply (u14_w_b1 _ SP (u8_val v P)); [exact SP0| exact SPB| exact B1|].
    eapply evt_cut; [eapply (dsl_u8_spec (SP + 504) (set_pc v (u8_pc v)) P m1 FR fc); [exact V1| exact PB1| exact MI1| apply u8_pre_next; exact PRE]|].
    intros ms2 PO2. unfold dsl_u8_post in PO2. destruct PO2 as (y11' & y12' & y13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
    replace (ret_pc (Z_to_bv 64 U14_RET_B2)) with (Z_to_bv 64 U14_RET_B2) by (apply bv_eq; vm_compute; reflexivity).
    (* + 0x688: s0 = b2 mod 5 ; the flag *)
    eapply (u14_w_b2 _ SP (u8_val (set_pc v (u8_pc v)) P)); [exact SP0| exact SPB| exact B2|]. intros z11 z12.
    assert (ST1 : stk psegs m1 lo SP) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (ST2 : stk psegs m2 lo SP) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2 SP (SP + 504) (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P lo m2 FR fc);
        [exact V2| exact PB2| exact MI2| apply u8_pre_next, u8_pre_next; exact PRE| exact FOK| exact ST2| exact LO16| lia| exact PLO]. }
    intros ms3 PO3. unfold dsl_flag_post in PO3. destruct PO3 as (x1' & z11' & z12' & z13' & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3).
    replace (ret_pc (Z_to_bv 64 U14_RET_FL)) with (Z_to_bv 64 U14_RET_FL) by (apply bv_eq; vm_compute; reflexivity).
    (* + 0x6ac: s0 = plain ; the mode switch -> s1 = windowBits ; new_stream *)
    eapply (u14_w_mode _ SP (u8_val v P mod 8) (u8_val (set_pc v (u8_pc v)) P mod 5)
              (flag_val (set_pc (set_pc v (u8_pc v)) (u8_pc (set_pc v (u8_pc v)))) P));
      [exact SP0| exact SPB| pose proof (Z.mod_pos_bound (u8_val v P) 8 ltac:(lia)); lia
      | pose proof (Z.mod_pos_bound (u8_val (set_pc v (u8_pc v)) P) 5 ltac:(lia)); lia|].
    intros w11 w12.
    assert (S1 : sub_fp [(SP + 504 + 16, SP + 504 + 24)] [(SP + 504 + 16, SP + 504 + 24); (SP + 504 + 576, SP + 504 + 584); (SP - 16, SP)]).
    { intros x Hx. cbn in Hx |- *. tauto. }
    eapply (K m3 w11 w12 z13').
    - eapply munch_trans; [eapply munch_trans; [eapply munch_weaken; [exact S1| exact MU1]| eapply munch_weaken; [exact S1| exact MU2]]| exact MU3].
    - eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3].
    - exact MI3.
    - exact V3.
    - exact PB3.
    - exact ST3.
  Qed.

  (** the two init entries as one (11-15 P_infnewO.v l.168 n14_init, over the two r2 DU sites;          's n14_init_r2) *)
  Lemma n14_init_r2 : forall (plain : bool) (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (pv wb : Z)
      (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    pactx_ok F -> MemInvPc (librepG librep) hp F d st m c -> dinv d ->
    0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 ->
    Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    (exists (p : bptr) (tl : list (bptr * Z)), d_arena d = (p, 128) :: tl) ->
    pv = mv_arena c + 16 -> rw_cells psegs m pv ZiStmtDU.fresh_zstream_cells' ->
    -2^31 <= wb < 2^31 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    implM psegs (zliftD raw_malloc raw_free req_fa G0
                   (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) (if plain then DEF_WBITS else wb)) d) st
      (iinit_post librep hp F d m c pv ((if plain then DEF_WBITS else wb) + WB_BIAS) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 pv)
               (Z_to_bv 64 (if plain then ZiStmtDU.U_ZLIB_VERSION_STR' else wb))
               (Z_to_bv 64 (if plain then ZiStmtDU.ZSTRM_SIZE' else ZiStmtDU.U_ZLIB_VERSION_STR'))
               (if plain then a3 else Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE') a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz (if plain then P_INFLATEINIT__r2 else ZiStmtDU.U_INFLATEINIT2_)) fc None m (seg_rom psegs)).
  Proof.
    intros [|] F d st m c pv wb ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14.
    - eapply (inflateInit__siteO_r2 F d st m c pv); try eassumption; reflexivity.
    - eapply (inflateInit2_siteO_r2 F d st m c pv wb); try eassumption; reflexivity.
  Qed.

  (** EVERY EXIT: at the accounting tail (P_ACCT) with s5 = 14 and s10 = rcv, the arm's post from the relation at the last
      memory (du/acct_post_r2's generic entry; 11-15 ACCT l.300 = P_infO_lib.acct_from_tailK + P_tails); the scratch bands ride
      from the entry memory across V's window *)
  Lemma u14_exit : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MemInvPc librep hp F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    pscratch F m -> presP F (winVP F) m mn -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 14%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 14%N) rcv dn) stn)
      (MS (arm_regsP F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 14) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn PSCR PRn FRMn.
    eapply (acct_post_generic_r2 LR_FRAME LR_VM F 14%N d dn m mn stn cn rcv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
              x28 x29 x30 x31 FRn fcn).
    unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [exact RCB|].
    split; [cbn; lia|]. split; [exact MCn|]. split; [exact (pscratch_presV F m mn AOK PSCR PRn)|].
    split; [exact (presP_winVP_arm F m mn PRn)|]. split; [exact DIn|]. split; [exact AFn| exact FRMn].
  Qed.

  (** THE ARM, the arm_stmtP form (     the core; the xB form below by du/ArmBud_r2) *)
  Theorem inf_new_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 14%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
    pose proof (vw_cur _ WF) as (_ & PCd & _).
    set (P := to_bytes (d_prog d)) in *.
    assert (PB : u8ro psegs m (mv_prog c) P) by (rewrite F1; unfold u8ro; exact PAY).
    assert (FOK : flag_ok (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))).
    { unfold flag_ok. vmcbn. rewrite EB, ENB, NB0. pose proof (vw_bits _ WF). lia. }
    (* ==== + 0x674: the two choice bytes (dsl_u8 x2), the flag (dsl_flag), the mode switch, to new_stream's entry ==== *)
    unfold arm_regsP. rewrite <- U14_ENTRY_arm. unfold wz in *. change (Z.of_N 14) with 14.
    apply implM_prefix'.
    eapply (u14_head _ (ac_sp F) (ac_lo F) c P m FR fc);
      [lia| lia| unfold P_V_OFF in V; exact V| exact PB| exact MEMI| unfold P_V_OFF in PRE; exact PRE| exact FOK| exact ST| lia
      | rewrite F1, F2; clear -PTOP CE ALO AL; unfold zlength in *; lia|].
    intros m3 z11 z12 z13 MU3 WM3 MI3 V3 PB3 ST3. apply evt_done.
    (* ---- the model's head: the two choices and the flag are pure D steps ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 14%N d) with (zstepD 14%N d).
    rewrite Z14, op_inf_new14_unfold.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
    pose proof (choices2_simO hp (ac_pay F) (ac_cfg F) d c REL WF) as CS. cbv zeta in CS. fold P in CS.
    destruct CS as (REL2 & WF2 & K02 & PS02 & EQW & RW).
    rewrite EQW.
    set (d2 := snd (choiceD 5 (snd (choiceD 8 d)))) in *.
    set (v2 := set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) in *.
    eapply (implMD_run_bind DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|]. cbv beta.
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d2 v2 REL2 WF2) as (FV & REL6 & WF6 & K26).
    pose proof K02 as (KP2 & _). rewrite KP2 in FV, REL6 || idtac. fold P in FV, REL6 || idtac.
    destruct (flagD d2) as [plain d6] eqn:EF. cbn [fst snd] in FV, REL6, WF6, K26 |- *.
    set (c6 := flag_vmc v2 P) in *.
    (* ---- D-side facts for d6 ---- *)
    assert (MF02 : mf 0 d d2) by (apply prstep_mf; [exact PS02| exact PCd]).
    assert (DI2 : dinv d2) by (eapply prstep_dinv; [exact PS02| exact PCd| exact DI]).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF02); pose proof (mf_fe _ _ _ MF02); lia).
    pose proof (flagD_mf d2 PC2) as MF26. pose proof (flagD_dinv d2 DI2) as DI6. rewrite EF in MF26, DI6. cbn [snd] in MF26, DI6.
    assert (MF06 : mf 0 d d6) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF02| exact MF26| lia| lia]).
    assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF26); pose proof (mf_fe _ _ _ MF26); lia).
    assert (K06 : dkeep d d6) by (eapply dkeep_trans; [exact K02| exact K26]).
    pose proof K06 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
    assert (EHV6 : mv_h c6 = mv_h c /\ mv_arena c6 = mv_arena c /\ pws c6 = pws c)
      by (subst c6 v2; unfold flag_vmc, pws; vmcbn; repeat split; reflexivity).
    destruct EHV6 as (EHV6 & EAR6 & PWS6).
    (* ---- the relation re-packaged at m3 for d6 (the reads and the flag touched V's cursor and bit words, 16 stack bytes) ---- *)
    assert (BAND3 : PCONSTS_any F m3)
      by (eapply pconsts_transport; [exact BAND| exact MU3| exact WM3| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]).
    assert (MC3 : MemInvPc librep hp F d6 st m3 c6).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d6 st m m3 _ c c6 LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL6| exact WF6
                  | exact JA| exact JH| exact JT| exact JB| exact JP| exact JC| exact JS| exact JN| exact EAR6| exact EHV6].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR03 : presP F (winVP F) m m3).
    { eapply (presP_headV F st (LA ++ LBL) m m3 _); [exact HP| exact AOK| exact MU3| exact WM3|].
      unfold P_V_OFF. constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    clear V REL CH SCR HP LR ALLOCINJ SO PAY CFG ERR UP UR MEMI ST AUX PB BAND.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3' & REL3 & WF3 & BAND3' & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3' & AUX3).
    pose proof (LR_FA_READY _ _ _ _ _ LR3) as FAR3.
    (* ==== new_stream(&V): the site (dsl_zalloc 112, then the hooks) ==== *)
    eapply implMD_bind.
    { eapply (new_stream_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d6 st m3 c6 (ac_sp F) FR fc);
        [exact AOK| exact MC3| exact DI6| exact FAR3| unfold ZALLOC_STACK, RMALLOC_STACK; lia| lia| exact A16| vm_compute; reflexivity| exact FRM]. }
    cbv beta. intros ok d7' st5 ms5 PO.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & -> & SOE & FRK & PR34 & CASE).
    replace (ret_pc (Z_to_bv 64 U14_RET_NS)) with (Z_to_bv 64 U14_RET_NS) by (apply bv_eq; vm_compute; reflexivity).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP; + 0x2178 s10 = 2, the accounting tail ======== *)
      destruct CASE as (-> & -> & MC4).
      cbn [negb]. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u14_w_null _ (ac_sp F) m4 FR fc); [lia| lia|].
      eapply (u14_exit F d d6 m m4 st5 c6 DSL_SKIP);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI6
        | eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact PSCR| eapply presP_trans; [exact PR03| exact PR34]| exact FRM]. }
    (* ======== granted: the fresh 128-byte block (p, A) heads the arena, the z_stream at A + 16 has its hooks ======== *)
    destruct CASE as (p & A & -> & -> & BR & LOK & MG & FZ).
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [negb].
    pose proof (zgrant_fields d6 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
    set (d7 := zgrant d6 p (16 + 112)) in *.
    set (c7 := zgrow_c c6 A (16 + 112)) in *.
    assert (DI7 : dinv d7) by (apply zgrant_dinv; [exact DI6| clear; lia| exact LOK]).
    assert (PC7 : d_pc d7 <= d_fe d7) by (rewrite G_pc, G_fe; exact PC6).
    assert (MF07 : mf 0 d d7) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF06| apply zgrant_mfW; exact PC6| lia| lia]).
    pose proof MG as (LAg & LBLg & errvg & Vg & RELg & WFg & BANDg & CHg & SCRg & HPg & LRG & AEFg & SOg & PAYg & CFGg & IB1g & IB2g & IB3g & ERRg & UPg & URg & MEMIg & STg & AUXg).
    (* ==== the init (inflateInit_ / inflateInit2_ as one entry) ==== *)
    unfold n14_create_k. cbv zeta. rewrite n14_init_eq.
    set (wbp := if plain then 15 else wi_wbP c P) in *. set (pl := if plain then 1 else 0) in *.
    assert (WBP : -2^31 <= wbp < 2^31) by (subst wbp; destruct plain; lia).
    assert (WBP' : -15 <= wbp <= 47) by (subst wbp; destruct plain; lia).
    assert (PLB : -2^31 <= pl < 2^31) by (subst pl; destruct plain; lia).
    assert (EPL : flag_val v2 P = pl) by (rewrite <- FV; subst pl; destruct plain; reflexivity).
    rewrite EPL.
    apply implM_prefix'.
    eapply (u14_w_init_any plain _ (ac_sp F) (A + 16) (wi_wbP c P) m4 FR fc); [lia| lia| lia|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (n14_init_r2 plain F d7 st5 m4 c7 (A + 16) (wi_wbP c P));
        [ exact AOK| exact MG| exact DI7| exact (vw_sched32 _ WFg)| pose proof (vw_alloc_n _ WFg); lia| unfold ZiStmtDU.ZI_TICKS; lia
        | exact (vw_cfg _ WFg)| exact (di_ids _ DI7)
        | exists p, (d_arena d6); exact G_ar| reflexivity| exact FZ| lia| destruct plain; vm_compute; reflexivity| exact FRM ]. }
    cbv beta. intros [os zr] d1 st1 ms1 PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR1 & fc1 & mI & nb & -> & FRM01 & RCR
                    & ED1 & AN1 & IDS1 & NDnb & PRHI & OS).
    assert (Eob1 : d_out_bytes d1 = d_out_bytes d7) by (rewrite ED1; reflexivity).
    (* the D-state after the init (11-15 P_infnewO.v l.539-555) *)
    assert (E1 : d_h d1 = d_h d7 /\ d_t d1 = d_t d7 /\ d_blocks d1 = nb ++ d_blocks d7 /\ d_arena d1 = d_arena d7 /\ d_prog d1 = d_prog d7
                 /\ d_cfg d1 = d_cfg d7 /\ d_pc d1 = d_pc d7 /\ d_fe d1 = d_fe d7) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d7) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DI7) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { unfold ZiStmtDU.ZI_TICKS in AN1. pose proof (vw_alloc_n _ WFg) as AW.
      rewrite ED1. apply dinv_init_shape; [exact DI7| exact AN1| lia| exact IDS1| exact NDnb| exact FRS]. }
    assert (MF71 : mf 1 d7 d1) by (rewrite ED1; apply mf_init_shape; [exact PC7| unfold ZiStmtDU.ZI_TICKS in AN1; exact AN1]).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (rewrite Eob1, G_ob, JOB; clear - RM3; lia).
    (* ==== back from the init: the note's arguments ==== *)
    replace (ret_pc (Z_to_bv 64 (if plain then U14_RET_I1 else U14_RET_I2))) with (Z_to_bv 64 (if plain then U14_RET_I1 else U14_RET_I2))
      by (destruct plain; apply bv_eq; vm_compute; reflexivity).
    apply implM_prefix'. eapply (u14_note_any plain _ (ac_sp F) (wi_wbP c P) (Z_to_bv 64 (zr_rc zr)) mI FR1 fc1); [lia| lia|]. apply evt_done.
    fold wbp pl.
    assert (PR0I : presP F (winVP F) m mI).
    { eapply presP_trans; [exact PR03|]. eapply presP_trans; [exact PR34|]. eapply presP_weakenO; [| exact PRHI]. intros a []. }
    destruct os as [ist|].
    + (* ======== Z_OK: the stream is pending, the note, then filed ======== *)
      destruct OS as (RC0 & HZ0 & P0 & PL0 & MP1).
      eapply implMD_bind.
      { eapply (note_siteG_r2 P0 hp (pl_frame _ _ _ _ _ _ _ _ PL0) (pl_vm _ _ _ _ _ _ _ _ PL0) TW F (ac_sp F) d1 st1 mI c7 ZF_inf_new_wb _
                  [PA_i wbp; PA_i pl; PA_i (zr_rc zr)] U14_FMT [] []).
          1: exact AOK. 1: exact MP1. 1: (apply rw_cells_nil17; clear - AL CE ALO AAB AB47; lia).
          1: (cbn; clear; lia). 1: exact A16. 1: (unfold P_VNOTE_DEPTH_r2; clear - ALO; lia).
          1: (cbn [u64s map app]; apply bytes_at_nil; clear - AL CE ALO AAB AB47; lia). 1: exact u14_fmt_static.
          1: (cbn [args_static_r2 arg_static_r2 app]; split; [li17 WBP|]; split; [li17 PLB|]; split; [li17 RCR| exact I]).
          1: (unfold nl; apply U_zlines.zline_inf_new; lia). 1: (vm_compute; reflexivity).
          1: apply in_line14_len. 1: apply in_line14_bytes. 1: (unfold zlength; cbn [length Z.of_nat]; clear; lia).
          1: exact OB1. 1: exact FRM01. }
      cbv beta. intros [] dn st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & mN & -> & FRM02 & Ed2 & MP2 & FRc2 & PRIN & MU2 & WM2).
      cbn [snd] in Ed2. subst dn.
      set (l1 := s"inf_new wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply in_line14_len).
      assert (DI2n : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MF02n : mf 2 d (vnote_d_r2 true l1 d1)).
      { replace 2 with (0 + (1 + 1)) by reflexivity.
        eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| apply vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC7]| lia| lia]| lia| lia]. }
      cbv beta iota. rewrite RC0, Z.eqb_refl.
      (* ==== rc = 0: dsl_hput(V, K_INF, s, wb + 64) ==== *)
      replace (ret_pc (Z_to_bv 64 U14_RET_NOTE)) with (Z_to_bv 64 U14_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
      unfold Z_OK.
      apply implM_prefix'. eapply (u14_w_ok _ (ac_sp F) wbp mN FR2 fc2); [lia| lia| exact WBP|]. apply evt_done.
      eapply implMD_bind.
      { eapply (hput_siteL_r2 P0 F (vnote_d_r2 true l1 d1) st2 mN _ K_INF (ZO_inf (zr_strm zr) ist) (A + 16) (wbp + WB_BIAS) nb (ac_sp F) []);
          [ exact PL0| exact AOK| exact MP2| exact DI2n| apply rw_cells_nil17; lia| cbn; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; lia
          | right; split; [reflexivity| exists (zr_strm zr), ist; reflexivity]| unfold WB_BIAS; lia
          | vm_compute; reflexivity| exact FRM02 ]. }
      cbv beta. intros slot d3' st3 ms3 PO3. unfold hputL_post_r2 in PO3.
      destruct PO3 as (ra3 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR3 & fc3 & mE & dk & c3 & -> & FRM03 & MC3' & FRc3 & PRNE
                       & Eslot & KF3 & DK3 & Ed3 & DI3' & SL16 & PW3).
      apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (MF3 : mf 2 d d3').
      { rewrite Ed3. replace 2 with (2 + 0) by reflexivity. eapply mf_trans; [exact MF02n| eapply mf0_hput_shapeO; [exact KF3|]| lia| lia].
        pose proof (mf_pc _ _ _ MF02n) as X1. pose proof (mf_fe _ _ _ MF02n) as X2. lia. }
      assert (PR0E : presP F (winVP F) m mE) by (eapply presP_trans; [exact PR0I|]; eapply presP_trans; [exact PRIN| exact PRNE]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      replace (ret_pc (Z_to_bv 64 U14_RET_HPUT)) with (Z_to_bv 64 U14_RET_HPUT) by (apply bv_eq; vm_compute; reflexivity).
      pose proof MC3' as (_ & _ & _ & _ & _ & _ & BANDE & _). destruct BANDE as (afE & rpE & _ & _ & PCBE).
      (* + 0x21e4: s10 = 0 ; + 0x18b8 s3 = the FNV basis ; the accounting tail *)
      eapply (u14_w_putback _ (ac_sp F) (ac_k F) rpE mE FR3 fc3); [lia| lia| exact PCBE|].
      eapply (u14_exit F d d3' m mE st3 c3 DSL_OK);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; lia| exact MC3'| exact DI3'
        | eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact PSCR| exact PR0E| exact FRM03].
    + (* ======== the init failed: the note, note_msg, DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & MC1 & ma & ZM & MSG1).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d1 st1 mI c7 ZF_inf_new_wb _
                  [PA_i wbp; PA_i pl; PA_i (zr_rc zr)] U14_FMT [] []).
          1: exact AOK. 1: exact MC1. 1: (apply rw_cells_nil17; clear - AL CE ALO AAB AB47; lia).
          1: (cbn; clear; lia). 1: exact A16. 1: (unfold P_VNOTE_DEPTH_r2; clear - ALO; lia).
          1: (cbn [u64s map app]; apply bytes_at_nil; clear - AL CE ALO AAB AB47; lia). 1: exact u14_fmt_static.
          1: (cbn [args_static_r2 arg_static_r2 app]; split; [li17 WBP|]; split; [li17 PLB|]; split; [li17 RCR| exact I]).
          1: (unfold nl; apply U_zlines.zline_inf_new; lia). 1: (vm_compute; reflexivity).
          1: apply in_line14_len. 1: apply in_line14_bytes. 1: (unfold zlength; cbn [length Z.of_nat]; clear; lia).
          1: exact OB1. 1: exact FRM01. }
      cbv beta. intros [] dn st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR2 & fc2 & mN & -> & FRM02 & Ed2 & MC2 & FRc2 & PRIN & MU2 & WM2).
      cbn [snd] in Ed2. subst dn.
      set (l1 := s"inf_new wb=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply in_line14_len).
      assert (DI2n : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv; [lia| exact OB1| exact DI1]).
      assert (MF12 : mf 1 d1 (vnote_d_r2 true l1 d1)) by (apply vnote_d_mf; [lia| rewrite Epc1, Efe1; exact PC7]).
      assert (MF02n : mf 2 d (vnote_d_r2 true l1 d1)).
      { replace 2 with (0 + (1 + 1)) by reflexivity. eapply mf_trans; [exact MF07| eapply mf_trans; [exact MF71| exact MF12| lia| lia]| lia| lia]. }
      assert (OB2 : d_out_bytes (vnote_d_r2 true l1 d1) + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF12); lia).
      assert (MSG2 : rw_cells psegs mN (A + 16 + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]).
      { eapply rw_cells_transport; [exact MSG1| exact MU2| exact WM2|]. unfold noteW_G_r2, P_V_OFF. cbn. lia. }
      cbv beta iota.
      (* ==== rc <> 0: note_msg(V, s) ==== *)
      replace (ret_pc (Z_to_bv 64 U14_RET_NOTE)) with (Z_to_bv 64 U14_RET_NOTE) by (apply bv_eq; vm_compute; reflexivity).
      apply implM_prefix'.
      eapply (u14_w_err _ (ac_sp F) (zr_rc zr) mN FR2 fc2); [lia| lia| exact RCR| unfold Z_OK in RCN; exact RCN|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F (vnote_d_r2 true l1 d1) st2 mN _ (zr_strm zr) (A + 16) ma);
          [ exact AOK| exact MC2| exact ZM| exact MSG2| clear - BA2; Z.div_mod_to_equations; lia| lia| lia| exact OB2| exact FRM02 ]. }
      cbv beta. intros [] dm st3 ms3 PO3.
      destruct PO3 as (r0 & r1 & r2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & r3 & r4 & r5 & r6 & FR3 & fc3 & mE & -> & FRM03 & Ed3 & MC3' & FRc3 & PRNE & MU3' & WM3').
      cbn [snd] in Ed3. subst dm.
      set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
      assert (LL2 : zlength l2 <= 239).
      { subst l2. unfold nm_lineP_r2. match goal with |- context [if ?cc then _ else _] => destruct cc end; [unfold zlength; cbn; lia|].
        unfold zlength. rewrite length_firstn. lia. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (DI3 : dinv (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1))).
      { apply vnote_d_dinv; [lia| exact OB2| exact DI2n]. }
      assert (MF3 : mf 3 d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1))).
      { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF02n| apply vnote_d_mf; [lia|]| lia| lia].
        pose proof (vw_cur _ (di_wf _ DI2n)) as (_ & X & _). exact X. }
      assert (PR0E : presP F (winVP F) m mE) by (eapply presP_trans; [exact PR0I|]; eapply presP_trans; [exact PRIN| exact PRNE]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      replace (ret_pc (Z_to_bv 64 U14_RET_MSG)) with (Z_to_bv 64 U14_RET_MSG) by (apply bv_eq; vm_compute; reflexivity).
      pose proof MC3' as (_ & _ & _ & _ & _ & _ & BANDE & _). destruct BANDE as (afE & rpE & _ & _ & PCBE).
      (* + 0x21c8: s10 = 1 ; + 0x18b8 s3 = the FNV basis ; the accounting tail *)
      eapply (u14_w_msgback _ (ac_sp F) (ac_k F) rpE mE FR3 fc3); [lia| lia| exact PCBE|].
      eapply (u14_exit F d (vnote_d_r2 true l2 (vnote_d_r2 true l1 d1)) m mE st3 _ DSL_LIBERR);
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; lia| exact MC3'| exact DI3
        | eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact PSCR| exact PR0E| exact FRM03].
  Qed.

  (** THE ROW: U_A14_stmt = arm_stmtPxB 14 (     du/ArmBud_r2.arm_stmtPxB_of0 from the core and BK14 / BKK14) *)
  Theorem U_A14_proof : U_A14_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A14_stmt.
    exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 14%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 14%N inf_new_core) BK14 BKK14).
  Qed.
End ArmU14.
