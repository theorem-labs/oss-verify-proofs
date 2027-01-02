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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_A14_proof () := KReplay.lz_vm "##ntI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C!v0:5!ux$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!u]25Logic3and!w0@Z!t{@tC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Exec3evtC:!sgU4D17b2DU5DUImg5psegs!tW[6MState2MS!sh[5Frame3mkRC!{:@7Z_to_bvC<!uh]3Tr23Seg;U_A14_proof:U14_RET_N!u9X7DslSpec8ZArmsGen6iwb_of!xd<4to_NK!|BC2!vm[8PropExec7seg_rom!tW<>pow_pos_nonneg!{F84True00!sj<:pow!sf&!uI<4list01I4!sj&9micromega:ZM!s1';!t#%!u_$!#5R-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!wL<8B!uN&C!z=@CZ!sT$Checker_soundK!{w72eq01!xC=bool!#8^-!sF81I!t$;0!ttA=!tt0C!{M<4findC!t378eq_ind_r!#3e[StepFast;sf_evt_stepK!#?sC1!#8&@D!#8&%_obligation_1K!#>t?5Instr5instr08!sRHaluop0!s~B!#?t&4tree02!sSO1!#7|C1C!#DJX:fetch_word!yrB2!t0Z8is_ecall!{B=prod00I!w\M!{n>!sr$1!#DFADecodeC:d!s-$_any!ztd8sf_congTK!vEY>!#Hs&result!u9C3Sem5alu64!#G%H4sext!}o<trans!|WA;bv_unsigned!#?$c8alu_addi!#E|[StepD!t^'_!~C'add!u<A6!sK&!#Ej`;lit_add_lit!#3RM3!y{d:sf!wr%MR!zol1!spd7sf_btgt!#>lE6!#<dH!#:f9or00!z:d6v_andi!y>A9bv_!{R&!#H<;lan!z+B7bv_wrap!#9:M:!|jjn!|j]!vH0ddi!#47D2w0!|`b6w0_li!#4O87f_equal!wP<7add_0_r!}AN5!sRG;branch_cond04C!#9i;negb!#7+H6bv_lts!}$d<sf_!tk&pc!vS86!#Bm$!#Vv<leb!tU[7ZBridge=!uD%_zero_r!tU85proj1!#D~'4Bool!s'$=negb_true_if!#R1<6leb_gt!wtT2!wVMeqb!u189False!vcA!sb;3not!zm=eqb_neq!#Py?!#N]F7!sJF3!#6H75!uR$!#J3,!w_,>!w_$f!ur%!w`?eqb_eq!#b&=N00!#5u@5!wD$!#\VV2DU2Sp6USpTac:byte_cases!srd8zforallb!#E7;3nat!#Pk=!sE$1!{6Ale!}M>tb!sc>tb_ge!{sT1!#8Xc5v_su!tg=3opp!#3SbBinr64!#E9'_lit!syc6zr!#C$$!|44!#V&1!#VME7!us=sub!#=wM!#_eealu_!tCK!#;5$:!yjAlt!#d%{FL".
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
  ltac2:(KReplay.run1z (kr_t_U_A14_proof ()) [] "#/'%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2g0000S10p-0pB1000g0017S11Q!s%'g001US12g0028S13g002VS14Q!s%1g003;S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g003`S1=Q12Q13Q17O1O1O1!tP+4BQ!t7$4nS1>!t-$!s~&?O1S1@Q1<O2!sb'!t&$AO1S1BQ1<!s%qg005SS1Cg005oS1DQ!um4!s%C>!s%$!u4&E!u]%!s$?fQO2Q!t?$6MS1FfRQ!tD6>!s/'!v,$GO1S1HO!t0$I!sr-2g006jS1J!si'!tT&K!s6$!wT$LO2S1M!sP$7GS1N!tH%7bS1OfRO2S1Pg008@S1Q!tW&!xA$RO2O2Q1NQ1PQ!s@+!tY$S!s@%!vY&8\S1Tg009]S1UfXg00:eS1Vg00;gS1Wg00<iS1XQ1;g00=OO2Q!s3$fWO2S1YfOfNfMfLfK!s=&TO2S1ZQ!sW'>jS1[Q1FQ1RfV!u9$@6S1\fUO1!tT%XQ1;Q1FfW!va1>!s%'!wT&S1]!s/'^O1S1_O2O2f1f0fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6OOfR!t:'!y68>!s+1!s52!wZ&`O1S1aO1S1bO!y0:O1S1cO2S1dfQg00@TS1eQ1<O1S1ffSg00A6S1gQ1UO1O7O3i203z12pB1120i213z11!s3$1g00B?Q1KQ!xm%hQ1QQ1OQ1K!z8$!s1$LO2!s<'MO2!}M%!s+%S1i!sK'KO2S1jg00BgS1kg00CC!s|%f1O3pB0000i222HapB0122S1lQ1jQ1k!sf'!t$/!sF$m!#3t$CgS1ng00DGS1oO1g00E3S1pQ!s3'SQ11f1O2S1qg00F1S1rQ11!sB$FOS1sg00G3S1t!s;'G^S1ug00H=S1vQ1vg00H]S1wg00I=S1xQ!sQ&Q1uQ!sG$Q!sB%aS1y!sB:JES1z!t|%K0S1{Q11Q1OO2S1|g00KSS1}g00L:!s>$5O2S1~O4g00L]S20O7S21Q!t&9Q!s}$Q1~g00M=S22Q!t'&RO2S23O4Q20O7O7S24Q1eQ1vO1Q!u89Q!t2EQ!t,,!zx+:O1S25O1S26O1S27O2!tB+O8g00Md!sy,wO2S28g00NFf0f2g00O8S29g00ORS2:g00P2S2;O2S2<g00PRS2=Q!s>%lf0f2O2Q2;O3dg00QX!va%f1O3O4S2>i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!z%$6!sr$N!y~%f0O2S2?Q1Qf0!ve$O2S2@!sE,1!{Q$f1Q!ub$!zP/6f0fXf5O2i277__arith!t<$7i287__sat32!s7$8i29!s7&3!s7$9!t-,U!t-%U!t-&!#9W/2=Q1<f3!#3E&!#4|&ZO2Q1\fY!#4w$O3S2Ag00R7S2!#;$$!sT1[!sT%Z!sT%S2C!sJ$TQ1Uf^Q1VQ1WfV!#6@%]O2S2DfUfTfSfRfQ!s=&ZO2S2Ef0f4f3f2!#6t&fJfI!#5Y<OOfX!#5M3>!#6_04!#5J6`O1S2FO1S2GO1S2H!#57/2IO1S2JO1S2K!s;,LO2S2MfWQ1ffYQ!#5:/:2w9!xb$:g00RUS2NQ1Uf]Q1WfU!uT&\O2S2O!ui'fP!s=&YO2S2PQ2C!uj$1!ujGf;OOfWQ2MfVQ1ffX!tY'g00SbS2QQ1A!v'$!ut2!#8X7!#8p4!s%%^!v+/RO!#8P22S!s95Tg00TES2UQ1AQ2T!yH%Vg00U8S2Wg00UdS2XQ2QQ1@!tn$!w?$YQ2U!s7&!s{$2O3!sI'K!sA-R!sA-3Q!x#%ZQ1_Q2UQ!s/$!t=%[O4S2\!t+$6O1S2]Q1Vg00VPS2^!{P$!s+?g00W=!#:i$2_g00WjS2`Q1<f;O2Q2_O4Q!s5%KO2S2a!s8/PO2S2b!sr'_!s<&C!s]&S2c!sP+TO2S2d!tJ1!sV'G!sV+e!s8&2O2!sK3?!sK+fO4S2g!t$+UO2S2h!uR7!sa'I!sa+i!s8%Q2C!t/5A!sL+j!t&+RO2S2k!s|9E!sV+l!s8&MO2S2m!sN3=!sN+nO4S2oO4O4Q1f!wY=!s_'J!s_+p!u,'P!u,5B!sL+q!u,+SO2S2r!s|9F!sV+s!s8&1!s{5>!sK+t!t}$!tM&OO2S2u!u&?H!s_+v!s[&!#D5'\!zk%2S2w!t?5@!s^+x!u<+QO2S2y!t69D!sV+z!s8&LO2S2{!sN3<!sN+|O4!s$%fW!#D]6>Q!#5M$}!~6,~O2S30!#3r1O7Q29Q1=Q1BO1S31!t6$BQ2VO2S3!zu$=Q31g00XLS33Q1UQ2MO2Q32O3dQ29!#<m$YNS34O2S35Q!#=$&YnS36Q2VO1Q34!sR&1=g00Zng00[NS37Q11O2S38O1S39Q2`Q38g00\:S3:Q!sD$Q2\Q2]O!t$$;!tY&9g00\ZS3<!t&&!#>-%]KS3=Q!#JG&^US3>Q10Q1V!zU=!s+%|Q2{!~`&yQ2zO4Q!}2,!xa&f3O2Q2xO4S3?O4S3@!s=&!vA$A!su1p!y<1!#<B&\!#<B$[!#<p%2Q!{C%!{9+!zy'NO2S3BQ2tO4S3CO4S3DO4S3E!|nC!#4s$S3F!{@'!~'$cO4Q2dQ2gO4S3G!sA'DO2S3H!si1!#3N%f0O2S3IQ!#38$kQ!~;%O4fXQ30!#;v42i2;1tpB012;g00_]S3JQ2XQ2Og00`ES3KQ2ZQ1;Q2[O3O3S3LQ2wg00a0S3MQ1<Q3L!|]+g00aNS3N!sU$OO2S3O!|n&!sZ%b8S3PQ2OQ2Z!su$g00cBS3Q!}='6O5Q!#@]/FQ2~Q2]!#AZ&!#AQ$0!#?I5!|1,O2S3RO3i2<1b!uL$<!zt$<Q3RO2g00dTS3SQ1;Q3!sn'2]O2S3TO3S3Ug00e9!tC+6!t@%Q3UQ3RQ1<eO3Q!#?3$^!w;&!xD/3GQ!wY:!#3v+]!v-&O2!wf2S3V!wi9Q!#?%2!#Aq->!#>x3!#?/44!sG:>Q1a!#>v2!s$;S3W!s95XQ!#?D$3XO2O3S3Yg00fDS3Z!#?<,5O1!#>v+!sk$!#>v+1>Q1G!sq%[!#T<3!s/+!ub+?O1S3\O1S3]!tR,^!s,%_!s6'`Q2UQ3[Q3`!tb%aO2S3bQ2]!#3L2!~_'!y,$S3cQ3D!#;H$3VO4S3dfXQ1d!|<4S3eQ29Q!#6`'3YO2S3f!#6`&Q!#6[$30O2Q3fO3dQ!#6K&Q36Q3Y!#6F-!#6+&Q!#6#'!tv$!#6#$g!#6#&Q3<!s^&g!#5z$g0Q!#5l7!uF,UO2!uC0fXQ!{W+3KQ3[!s2$a!~'%h!~o6!t/,!u}$!sJ?3eO2Q!#7Z&Q!#7UJnQ2m!#7U%kQ2lO4S3iQ!#7'+!#4v&4!|3&O4S3jQ3I!uf1F!#7K8]!#7K$\!#7K+!#6?&!sc%!#CS&OO2S3kQ2fO4S3!tQ$m!#A8D!#9[$S3n!tJ/f[O2S3oO2S3p!#9s'3?!#@/'!sK%^O2S3qO2S3!#A91!#9c1Ff^!#3%,!#9W%3C!u|%sO4fYQ3hfXQ1ffZ!wW/!#7g$!#4X$f0O5g00h<S3tQ!w^;3jQ3cQ!ul'!t%%f0!t$6i2=1y!t,$=Q3hQ1dg00iFS3uQ2~Q1c!||$aQ29Q11Q1cO2O5O4O5f7f3f2O2OBi2>3sfEpB212>OBf4f0O6i2?1H!s{$?!s+$0!s+$1i2@3w1!s3%@!#O%$Q!#Rz/A!#Q{%]!#Q{%UQ!#O+/2P!#Qe%!#Ny_O7O3!#UI,!s+%!#^f$@!s+$:Q1hQ1iQ1lQ1m!un$nQ1oO1Q!#]#%Q1qQ!#\n%Q1s!#Ye8!#Z>eS!#Y~,!#[?&g00jOS3v!sj9!#\MCk3S3wQ1|!s~&Q!soYQ3w!#\2,5!#='$x!szlKO2S3y!tqo!#eJ'3zO2S3{!t&'!skL!#?&$!vU'!s$+8Q28Q2>!#]F$!#]:$!#]1$!#]%/!#\w'SO2O2S3}g00kZS3~Q2=Q11f1Q1OO3Q!s6/!vu&!s;1K!s613zO3!s3+2]O3!#3\$!#]e3Yf6O!#]I$7!#]O$!#]D%!sq+V!tN2V!tN7V!tN2V!tN/V!tN0!sK,W!t$2W!t$7W!t$2W!t$/W!t$-!~z&[!~z&SQ2E!~v%fOfN!#7-%XO2Q2PQ1Y!#3#Hf:f9OO!#[}&!#EI/!#Bg5!s5-3\!yf$40!#Ah,4!#Ay1O2S42fTQ1ffV!#4&-f0!uS&X!v=%2B!y?$OQ11Q3}!#5g0!#ac8`!#;L$5!#ac&!v8&c!v8&[!v'&bO2S43fZfYfXf!#aH+_O2S44!#6H'S!vc,!vS=OOf]Q2Mf\Q1ff^!#6HN!th$_!th&WQ3qfV!#bk&!t^&2O2S45Q2DQ3o!tXE!x,'OOfYQ42!#:p43i2A2KK!tN$Ai2B2M5!s2$Bi2C2md!}Q$C!#f&'Q1O!#o^+!#ty,!wGA_!wG$Q1O!wH2b!u^&!#t`%faO2S46!wF'fUQ3q!w>+!w<Ff@OOf\Q2Mf[Q1ff]!w>N2B!#Sm$l4S47!u5'OO2S48g00m<S49Q2ZQ2QQ2Z!#KD,]!{0%:O1S4;!#`~%4;O2O3S4<O2S4=O2S4>!v9,0Q48O3!#NH$S4?!#NK%48O2S4@!sJ%!tL%g00mdS4AQ!#PN$!sH%Bg00nB!s6$!t#$C!wG$48O3e!sb&4>!s5&3Jg00nhS4DQ48Q!#Qm'4<O3S4EO3S4Fg00oTS4GQ48!u-$<O3!#OJ'4FQ48Q1<eS4H!#OM'_!zR648!zHiQ!#gBA!#jA1!#OT4!s2$4:!#3g-I!#3g11S4J!s95!#fI$AQ4K!w~%LQ2WQ4D!#Nu+3\O1S4M!#Nx+!sl$!#g3,R!sA-I!sA&4<O4S4N!#N&5!#EG%!#IZ5!xT&O!#I^%!#Hj%WO2S4P!#Ie23H!#IB'3l!#c6<3nQ4O!#[K5b!#[D$4QO4Q!#HR43p!#H;1O4fY!#8C3!wA-4!vh$RO1S4SO1S4T!w#+2S4U!#3{3!#PD/4LO2S4V!#PD14!{@$VO3dS4W!#PG/4L!#PG&S4X!#PJ8!w>$O4O2S4Y!#PJ-!sa$4Y!sa$Z!#NhTtQ3B!#Nh%rQ2sO4S4[Q!wa,pQ3I!vV$S4\!x++XO2S4]!wZ33r!wZ+4QO4S4^!#N,D!#P3$S4_!x@$lO4S4`!yZ1y!yO$S4a!#N+'4!uz$b!tM1FQ2u!yS0S4cO4S4dO4fZQ4UfYQ1ff[!#Mf5!~t$f0!#]-&g010^S4eg011fS4fQ!#5{2!#X>%!s4,!|p%gO2S4h!#][:!#GG$4i!#5}+j!#^E%48!sX+Q4ef0Q!sk$!sP,!#^l21O!sH$O2Q4j!#6h&iO2S4k!sJ,4B!sJ&S4lQ3Q!sZ+!#5_'l!t/$!#6^'eQ48!tF,eQ4fg012KS4mO6Q!#ab$4f!#6n,gO3O3S4nQ3PQ4fQ2Z!s9%6S4o!sy'nQ4i!#6i$pO3S4q!#6l%`!xv6!z-24O!z-$O4Q4]Q4^O4S4rQ1fQ!x9;Q!#w#D!#6i,26O1S4sO1S4t!#6'&u!#6>4v!#6>&v!xL%wQ2WQ!#vK-2FO1S4x!#5{,u!#6>0O!sA,19!y;'yQ4gO4S4z!#6A/!uV%!v10`!#6G6!xU${!{v&|O4Q4bQ4cO4O4S4}!#?V&!#F?/!#4b0~!{k4!#4b0wO2S50!#4b2UO2Q50O3dS51!#4b0w!#4b'52!#4b9z!#4b&53!#4b/wO1Q53!sa$4!#4bTfQ3k!#4b%dQ2eO4S55Q!#4?'3F!yZ$c!#9e,YO2S56!w%1_Q4bQ2lO4Q3AQ4aO4S57O4S58!#4bA!#6,%S59!t5$sO4S5:Q4PQ!#5w+!#D$%`O2S5;O2S5!sk13nQ3H!#6&05=O4O4f[Q4~fZQ1ff\!#4X6nQ4i!#4X$!|[&!xe$!xF4!{xI!s82HO1S5>O1S5?!{o-5@!|&45A!|&&5A!{;$5B!|&1!#>w,!sd$!{z,!$#b'2Y!s`%C!#6U&O!#6P&O!s?%DO4S5E!|3B!x6+2u!x6,!{}15F!{}6!|$%SO1S5G!uL,HO2S5I!|0A5BO2S5J!|03~O2Q5J!{3$K!|005B!|0,L!|09!u\$!|0%M!|0/!sa$5M!sa$N!|0<!zk;59Q3I!zZ&O!#6\0{!#=d$5PO4Q5<Q!z7+5I!z7=!#s5&!#8Q+5DO3S5QO3S5R!s?$M!tE$!$@`'Ff\!#K1$5SO2S5T!sJ8Q3!#N9$O2Q5TQ!#s='5DO3Q!#s8$OO2O6g013QS5UQ11!|j+O1S5VQ5Sf\g013nS5Wf\O1O6!#sf$!|+&!xl$!xB4!|+:4!s57!s+$!#n9&!s$9S5!#p3&5!#p3$5Yg014OS5Zg015;!{b&!#8y-3^!{}0!#HT'4M!sg%[!#pL&aO1S5\!|a&!s/$!sG%]O4S5^!|,&!u\$2:!#@I$5mS5_g016KS5`Q1;Q4iQ48O3S5!sr$b!#Fn9>Q4RO1S5cO1S5d!uQ,eO2S5f!#9O5!|H/gO2S5hn010!s#$20000S5i!|YBYO2S5j!|Y25IO2Q5j!{\$k!|Y1!#ph'S5l!|Y:^!|Y+m!|Y0YO1Q5m!sa$nQ!#jN7!|V?H!|V$Q4PQ!|B3f0!|A;!u+$1<Q5b!#qO%5IQ3K!x1$;Q5]O3S5oO3S5p!sE-TO3S5q!ve-101Q5ig0178S5rQ5bQ5HQ5eQ5gQ2]Q5\Q5]!#kZ%!wn%s!s4'!wW$tO9O4Q5bQ2:Q29Q2:f0O2S5u!vq&5bf0O3S5v!s3$v!#Wb%d!#<kEqQ2!#<k%4PQ2pO4S5w!#<U%[O2S5xQ5:!#<g'\O2S5y!sm7_Q2b!#<7%!$/q%Q43O2S5{Q2vO4Q!#=E'3nQ2dQ2zO4S5|O4S5}!#JuDy!t$&~Q5<Q2i!t]+ZO2S60!sO&4_Q4{!#K;$61!#=Q1cO2S62O2S63!t19!#?g%S6!y$$2e!#F,$!u$&FQ2rQ2cO4S65O4S66O4S67O4f^!y-%f1Q5fQ!|B468f]Q1ff_!#]`0D3BR!#]a$Df1!x,+Q2;O3g018FS69!s9$a!xY$!sE%_f0O1!sI$!#Jd$f0g018bS6:Q1JQ!$Ty%]O1O2S6;!#Z,&iO2S6<O2S6=g019?Q4iO1S6>!#JV$!s}$Q6=O1S6?!t%$!#rp&!#LN'6!#[4$!s9+Q6<O3S6AdS6BQ6A!#cl%6<Q11!sx-:Q6;f0O2O1S6C!t#$i2E1z!u/$E!#j$+f0!tV0:Q6!#Mq,O1S6D!v1':MS6E!sQ01!$YxU!s%~!s%94sO1S6F!#9S/6GO1!s$~!t1$H!x0/IO1S6J!vh$S6K!vc&6IQ34O3S6L!#bP$Q6LQ6K!$_\&1:hS6MQ6I!wj$4Q6L!xq$!#o^$!sf%:f1f0O2S6N!so$Q1Qf1f!#ne'S6OQ1Qf0!$=h$!sX'2f!t_$P!tI&Q!tI'QQ1Qf2f3!sd'g01;I!t-%f1n20!|b'1!|c$00!#ya$=i2F1x!s1$F!tm&6O!|c$=!s+$Ff0Q!v$,f1O3S6RQ1Q!{1,HO2!#?@%i!#4&<!s+%eQ4P!#5y$5yQ64O4S6S!#40%`O2S6T!#4_3r!#3T%UQ4OQ3FO!sZ$V!sZ&aO2S6W!#5A9h!s`&X!#4n/gO2S6YO2S6ZQ4!$Fv+^O2S6[!sd&5~Q56Q2iO4S6\O4S6]!#6WC3A!t<&^!t<0eO2S6_O2S6`Q59!t<+!s8$a!u$4!#68&bQ4{Q2p!#Ne+!st&hO2S6cO2S6d!uj:d!sh&eQ6`Q3n!t?+]O2S6!u7'5zQ4]Q2vO4S6g!vo%hO4fcQ5ffbQ1ffd!#e}M!s/2!s>58!|^,i!|q5j!s95k!#Dd%6kO2O3S6l!#V`21>!$M&$6mO1S6n!#Dm+!st$!#Dm+!sA0i!sA,2Z!#Dg%!s/$!t3%oO4S6p!#f>56VQ!yx2!yg1Q1Ffg!$XU&6qO2!yl%6[Q6\!#f#&6hO4S6rfc!#D^6!#E'+6sO2S6t!wJ2!#DM16lO2S6u!#DM2fO2Q6uO3dS6v!#DM/6l!#DM'6w!#DM8!un$O4O2S6x!#DM-!sa$6x!sa$y!#W2Tv!y|$!v'$fQ5zO4S6z!vj,6e!~/$n!z>%{!zf&bO2S6|!w51^Q3I!|K%!|A+6bQ60!#BA$6}O!$N=D!#3{%S6~!|^0fO2S70O2S71Q64O4Q!#4-'6UQ4{!#3u%!sY0i!xV$72!y$371!xf2S73O4fdQ6tfcQ1ffe!#PL;6Y!#PL+6oO3S74O3S75Q6q!#P$%75!#P$,N!sN$YO2!z3&!sM$PQ6YQ2Z!sf$Q3Q!zP'!#OZ+iQ!z>$!yt4!#OZS14Q!$?&$S76!}r3!}|-77!}|&77!|o$78Q5Zg01;iS79Q!#O/%!#aC-!#X-$7:Q5]O4S7;!}A&!u+$!#JQ%_g01<[S7<Q1;Q48Q48O3O1S7=!|e61>Q5cO1S7>!ta,?O2S7@!#OO5!sK/AO2S7B!#EV17C!}KA78O2S7D!}K26tO2Q7DO3dS7E!}K078!}K+7F!}K9!ux$!}K$7G!}K/!sa$7G!sa$HQ!$:B=6{Q!|X5!#4g1h!#4g&7IO2!|r+6}O4S7J!|d%!{,%f0!{+;!#O7'_Q!w_,fO3O1!#O$%6tQ5!{<$K!s7,3TO3S7L!#O917CQ5rQ7=Q6sQ7?Q7A!#O42!x0%M!s4'!wq$NO9O4Q7!#FQ$!#O&&7=f0O3S7O!s3$O!#O&%m!#4cD3FQ5x!#4c%TQ6UO4S7P!#4J%dO2S7Q!vj'~Q4OQ64!#dy,eO2S7R!#4/856!#4/$7S!wI3k!wI&O2Q5~O4!wz,6XQ6fQ4!s\$TO4S7U!#5=C60!t4&VQ72Q6b!ti+cO2S7!#6x'^Q4{!x[$!#521l!xy%X!t'9!#7s%S7YQ72Q5zO4!#7s/5yQ3nO4S7Z!#5T$[O4fgQ!#O;&7@Q!|c5\ffQ1ffh!#O;-!#O417=!#L%&=HS7]!x7&l!#9tEp!v+'!{8$bO4Q!uw0O!uw'!x@+!s+%7Y!wg3j!wg-!uk&!uZ%!wS97SQ6d!x954{!x9&^!w;2k!w;%_!sk06~Q6d!#:145xQ3FO4S7`O!#}<$fQ7@feQ1ffg!vc/!#Q5&O!#3?$!$5V$4BO3S7adS7bQ7a!#Q$%4B!#Q$-g01=gS7cf0f0O2S7dO1S7e!#S3+ES7ff1!$ra$!#Q$,7c!$2I&S7gO1S7h!#M<$7iQ6EQ7i!x:'g!#Kw$7j!#Kw%7jQ7i!#L'&MQ7g!#M=%7j!#M=27c!#M=%7k!sj$g01>DS7l!uT%f2f1O3S7m!%-n&S7nQ!sC+1!~i%oO!yj+c!#MX%7p!t_&q!t_'q!s],3f2O3S7r!%/j+1>]!#McD!#M^$S7s!u9&7n!#Ma-S7tf0!vK%!u%%u!t?+!va&3S7vO1!$GI-p-0!$GI2g01?>S7w!$B;%!$GS?g01?\S7x!$CnU|Q!$FM-O6!$GM+1@@!s_7f2O6S7y!$C@<i2G4__p!$yK$Gp-0Q7vg01@dS7z!w,%f1!$6y,Gf0Q7zf3O2S7{!$BC4!s+$D!s+$?!s2-!s8&!#:>%D!#3P+34O3Q!{d;7e!sF$!{N'|!{N37h!yC&}!{;$}!{;,!{R%~!yZ'~Q7}!yI+AAS80!{@-~!{@4k!#[w$7m!zy&81Q7o!sC'p!t'%8!#U#%Q82Q7r!t',c!zN?i2H1m!uE$Hi2I1n!s1$IS83!tQ&8!$:q$H!s+$IS84Q7uQ7v!#D^%q!#6^A6!#H\$_!#6@$6~O4S85!#9d%hO2S8!#yJ02_!#<F&S87Q4OQ6U!#<$,iO2S88!t:7_Q6f!s]&9!#7?2o!#@K&8:O2Q6X!su+fO2S8;!#76,WQ5!to$<!#JIE6[!t>&=!#7M/mO2S8>O2S8?Q6!#7j'fgO2S8@!t9'VQ4{Q6bO4O4S8A!sf0p!tx%B!tC95!#em%8CQ8?Q6eO4Q!#?0'7YQ6T!#MV$8D!t%%EO4S8FfkQ7BfjQ1ffl!#IE;!$;O-!#{,@!s>5!sh-6mO1S8!#_YGS8H!s95I!#J+%8IO2O3S8JQ!$cp+!$+>,!sa$!#TT%!$c^/>!uF4!%7<%S8K!t81LQ!$cK$8L!t8%MO2S8!$<G&!vS$2M!vS2!#IC18JO2S8O!#IC17BO2Q8O!$bv28J!$bv@8!$9R'8P!#I=-!s^$8P!su$!#I:<!s+55zQ6T!}-&RQ7YO4S8QQ!|K+8C!|k$e!|k-jO2S8!#Em0!{B1Q1Ffp!|Z+SO2!{G%!{=/6|!{=$S8T!|PG!$qB%8U!{h0n!t-%VQ6~O4Q!~~+87!|C$!~m$S8W!sY0q!sY%!#Eg089Q8V!~M%8;Q!~2%O4flf0fkQ1ffm!#Ki5!#K?$7B!$fB+8MO3O3Q2MQ3uQ7AQ2L!yK$!#Jz&2LO2S8YO5O4fCQ8:Q8>Q48Q4ig01BCS8ZQ12f0O1Q12f1O!#7v&12f2O!#?X%!#=l%3N!$`Y$!s/%!$4[$8[!#7u%!sI+2f1!sI%2f0!{f%!ss$3O!#@j%!#8j&\Q8[!sB&4O!#@2%!#8]'Baf2!tJ%f0!#8_8J2b!v0%Ji2K2b!#<u$K!#8g&]Q!uM48\pB112J!s+$K!#8x&^f0!va$S!yV'!$Nw&p!$Nw0g01CES8_Q11Q7c!#W`%!z1+!%8J$S8`O!v=%!sC-!sv'0O2S8a!$Or/2!xB&ES8bQ2<!}?%g01DQS8cg01E[S8dQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg01F:!#<p2!s$~!s$~!s$~!s$~!s$~!s$LS8eQ1OQ8bO3!%IH$fpfJO4!#@F%8bfp!$%;%Q83Q84f0!#7D2r!#XD'S8f!#7D8r!$`512S8gf1!#;@'8fQ8gO3f0i2L2EBpB212L!#Nk,LO!#O{$?O5OB!#O1@!#O/$n0112<01!#ad$f0O1!sJ-<OB!slE!s2%!#O{,5b!#O{%]!$fc-!#B`@2j!$/l&Q3A!#xs$8hQ60Q4`O4Q5x!sS06!#[3&46O2S8i!$/6'65O4S8j!#B':5zQ4b!$1e44{!$1e$8kO4Q5{!sY19!sY$!$6P%!s@&pQ2k!$?}$8lO4S8mO4S8nO4f]Q5h!$h>5Q!$/X;!#R{'<f0Q6=Q!$-{,6?!vd%!$-I:6C!#Sa,!$-576D!sh&!$,s&6J!#St$8!#Ri&6I!#Ri%p!#Ri&pQ8o!s2'0!$&B+8p!#Si26N!{P%1C!#BF$!#B'&qQ1C!#SG$!sO'P!t2&!#Si%Q8rQ1C!#CF$!#BD'FY!#[KC!$}2$I!#Sn&q!#Sn-Q6RQ1CQ!$,1/8s!#[6AQ!#[1H!#ZmA{!w^$HO2Q1}Q!$yH+!%W[&!#ZV>!#ZN+8s!#Z@0Q!#Z7T!s2%!#Z=&!~4E!~6&>!s-'!s^$A!s+$BfYf0f6f3O8!s6$?!zi%!$uC&X!w'+3!s;0!$uh/X!$uh-X!$uh-!sI+Y!sn7Y!sn2Y!sn/Y!sn+!%&RAEQ3oQ2!$j&I!%&T'42!%&T5!$uP'!$^~+!$uU'!$0y%!$uZKb!$uZ8e!u<&]!#N_%dO2S8tf\f[!$u^$Q46!$q8'!%Wz'!$lX>OOf_Q2Mf^Q1ff`!#lw1!$uPDa!t^&YQ5;!$rd&fTQ45Q44Q2D!$v|Hf@f?OOf[Q42!$EL4!#nO$A!s+$B!yz$!$u4-!}y'!$4}-!$u>La!#</%!sl&1S8u!w40d!uT&\Q62!w$'fWQ5;!w&+!w$FfBOOf^Q2M!$A85!w&B!$du%7Q4i!$sH$8vQ4jQ4k!uG%!uE&4AQ6<Q!$sc&!$d',8v!s5&3JQ4D!sk$EO3S8wQ4GQ4i!$sK38wQ4pO!$sD&a!xF7i!xFiQ4LQ!$p{=!$^12{!$EH$8x!#<|$57!#=L;9!sS$sO4S8yQ4PQ8l!$Ub14U!yy4Q4WQ4XQ!$mxVx!$I`&Q2h!$76$8z!#>n/3I!#>n%{O4Q!$Hm'!t{+5<!#>n'!#>]$|!uP;64!uP$eO4S8}!#@N&Q8!$=F04_Q3r!$a/08~O4S90O4f\Q4U!$|W4!$/0&8w!$_g&4oQ!$iJ'b!tX6!uX%8k!uG%8|O4S91Q1fQ!t4;Q4wQ!$g=1!sW%!s|0!uK$!xP$8iQ8~O4O4S92f\Q4~!u+4Q51Q52Q!$e6I!#DK$61!#DK$8jO4S93!#C|<!$Nc$S9!z%$!w~$5{Q8m!yV$]Q4~!#C;4!$cK:bQ!u79Q5BQ!$a91!v/5!s+%6!$x=$!#F2%!v=35f\Q5I!v=6KQ5LQ!$_C=!uv>3I!uv&6!xU+!uv/5I!uv=!$5d$3qQ5QO3S97Q3!$5V&9!%'&'Ff^!#zG$98O2S99!sJ8!#L]%3qO2!$_+&99Q3PQ3q!$_+-!sp%O6Q!$_#'5VQ98f^Q5Wf^!$^r1bQ!vM9Q5YQ!$\_'!sI$!$/u'!$\U+iO3O1S9:!$R:79;!wH6kQ5lQ!$Z2:!wE%!#I}$f0!vo;=!tX&9:Q5pQ!$Y639;Q5r!sC$!$Y135sQ!$Xs%9:Q!$0e-9:f0O3S9<!s3$!%oz&f!#5@Ez!$Eq&Q56!$,>$9=Q6fQ94!$;z$!zs0b!#N2%8tO2S9>Q2p!#NW-59Q3A!#7K$9?O4S9@!#5K;UQ5!$=[$Q5yQ8}O4Q6!$ve05~Q5{!$XU$!$XK-2h!$XK$9AO4S9BO4S9CO4f`Q68f_Q1ffa!#?H3!$-q+9:!#Ku$!$UI349Q!$VJ&9DO3S9EdS9FQ9E!#Ck%9DQ!$'R0G9S9G!$'R$O1S9H!$'O,!$US:9G!#@V+!#Kf'9IO1S9!$Qq%9KQ6EQ9!$Qw&9!$Qw%9!$Qw&9LQ9!$Qw%Q6MQ9!#NV&9!$Qr39G!$'[%9M!#Od$1C!$Qr/9NQ1C!$Qr/9G!$'@%9O!tD&P!tD'P!#OE$!$Qr-GV!$'5K9Q!tk&9N!wT$!$'5&9Rf0!v/3f1O3S9SQ1C!vI5!~K&j!yc7!$F:1{!{,&TO4S9U!$<Y56d!$<?09V!$<?-Q5f!$<@1Q6lQ!$KH7!t+%!$<~-S9W!$E08Q6vQ6wQ!$H|Vi!$:B&Q6[!$4m'7^O4S9X!$69+!uT&~Q3I!$4M'!$4<$!$5d9YQ6Z!$66'9T!$5S1jO2O2S9Y!vZ4Z!vZ0O4S9ZO4feQ6tfdQ1fff!#96;6cQ7!yq$[Q7I!#8j&[!#8j26c!$Gf+7IQ3PQ6c!$Gf-h!$Gf2jQ!w:9Q78Q!$F''!sI$!$AE2i!$E~&9\!$;M79]!x557EQ7FQ!$Cf@!w]8!#xe1i!$:Z+!wt5!vq%f0!vp;=!uA7!$C`$7KQ!$CD39]Q5rQ9\!$CD57MQ!$C-%9\!#9G0\!#9G$^!s3$^!#9G%n!zmE3n!$&R&Q6WQ6eO4S9_!$&R/4{!$&R$9`!#y_$!zT0V!vG3l!vG-!$>j26[!zK$S9a!{N=87Q9YQ6U!$?7-6~Q4{!$]{$9bO4Q8?!tS1SQ9Y!|x,T!{M%cO4fhQ7\fgQ1ffi!#9^>\!#9^%!$gg<7cf0Q4B!#95$d!#95E7c!#:L+!s]&!$>=$!$65;!s[0!#:H&f!t92O!t4<!#CR$gO1S9!$>s%9iQ6EQ9!$>s&9!$>s%9!$>s&9jQ9!$>s,9!$6Y&9jQ7sQ!$<N$!t'+!#8:$k!$<S,!tF,3S9lO1!#Kv/u!z4B6U!y/$_!$%6$87O4S9m!$',%lO2S9n!x}'U!xi$~O4S9o!$'P'mO2S9p!t+7_Q6!s~%S9q!zY3s!zY,7SO4Q!$+:'89Q7RQ6XO4S9r!yT%s!$'aB|!t4&tQ8XQ7V!ti+kO2S9!uu'8=!u4$^!sz%!%~5/ftO2S9wO2S9x!t1:!$-\$S9y!t1$YO4!$-\/7Q!}d&z!$'~%oQ7@fnQ1ffp!#6R'2!&1oH!%9^'9{!#pN39|!$3x%9|O2O3S9}!$a|/!&0{-!sd$2O3Q!%9;&9~!#Ms0!vt-9vQ!uo29yQ4{!$1?$:0Q88Q!uP'S:1fo!x5'!$ptC>Q!%X<-!u9$:2O1S:3!s6,4O2S:5!vK2!$4k19}O2S:6!$4k2@O2Q:6!$4k29}!$4k@!v#$O!tE$7!$4k-!s^$:7!su$!#?NQ6eQ7Q!|Q&8Q8CO4S:8Q9pQ:0!zK+nO2S:9!w+1t!{}3t!{}-VO4Q!z|/8;!z|$S::!wO%;!{}B!~3&S:<!{R0rO2O2S:=!~H$Q9nQ9oO4S:>!sK0u!sK%!#8&09qQ3I!}e+!}T%O4fpQ:5foQ1ffq!#@N5!#UV2uQ!yX$!x`4!$`AQ!sD2I!yb%!%9t3!s$3S:!%:+&:!%:+$:B!$`P$H6S:C!%0o21DQ:!%:1&5C!$`R$:D!|U&!u=$!#?2$!#?/+iO3S:E!|-7>Q!{`%!$x>'S:GO2S:H!sS4>Q!|,/IO2S:J!#B<1:K!|>A:BO2S:L!|>2:5O2Q:L!|>3:B!|>A!uh$!|>%!%9i/!s^$:M!$>';!z_/:>Q!yc54{!yc$S:N!yf1f0!ye;!#CC&:E!$;C%:5Q5oO3!s4,3TO3!#CI1:KQ5rQ:EQ:4Q:GQ:I!$_g2:GO2!s1'IO2O9O4Q:E!#CY/:Ef0O3S:O!s3$!$_a&y!~xF~Q8@!~x%9nQ8U!~m+pO2S:!#{X&:<Q4{!#<i$:Q!sI+qO2S:!$_a97R!~;&!$_a3w!#3I+8!u@$9!w8,88!w8$O!$@}D8;!t-&TQ:?Q8=!tc+oO2S:U!sy't!x3$VO4S:V!#Lt1x!#3I$!$zf9!#6,%S:X!up$CO4S:YQ!#?-'9yQ86!#9v%Z!y-&sQ!$_^&:HQ!{y3frQ1fft!#E0=:E!#E0@7!#Dy-S:[!#D|7!#Ck-!#W0':\!$-3,Q9S!#Bt2!sO&3S:]!%V2'HhS:^Q4!%;r'Ffz!$>x$:_O2S:`!%Uo7FQ1Og01IoS:aQ1Ff{!sY&b!#ug$S:c!$%D&S:d!%V-5:^!sr+:bO2S:eO2Q!s[,!%V95:a!#Pi%:`O2S:fO1S:g!t:%hQ!t2&1Q:_!ve&!sd4f0!ti%!t4,E!|x$!t44:_!u:'iO2Q:fg01JLQ:_g01K_!t/$!%|Mb!&WpD!$[~B1}g01Lf!s4$~Q23O3S:jO!%xfF:jQ22g01MIQ11Q3yQ1;O!&Y[+!%xbF!&VI,Q1Ff!&ZH%:k!#x4$:kQ1MO!%wn4}fZO!%wn5!~}$!#u7&:hQ:iO3e!wX,4BQ!xS%!%[R%!s3$6!xN/g01Ml!sN$f!xL%!#v_,:^Q48!yF$!s=&4fQ!%[_%g01NIS:lQ4fQ:`O3S:mg01O5!s6&!tb-mQ:i!&;d/}!#4[<!s+$87Q9u!#6f$:PQ:<!#4^'tO2S:n!#553!#7:$S:oQ4{Q8UO4S:pO4S:!#Ko%fuO2S:r!#5r98!sc&!&B}%Q!|V$9!&K^+rO2S:t!sW&:SQ9pQ89O4S:u!#6xF!#8$&!#Ki0y!|+%wQ9t!t6+sO2S:!#I/&:T!uA$=O!$og2|!s`%!%B498!$qz%:zQ4{Q9yO4S:{Q!#9m':XQ9n!#7F%|!#EN$}O4fwQ:HfvQ1ffx!#LND>!#C>0!$Z=:4!sM4:!#A9$~!s,$;!%{~-;!#C`4;2!s953!#Cs%;3O2O3S;4g01P>Q:l!%/r5!sf$!%_w8!t<$!%0P8!td$2O3O4S;5!#cm5:qQ!y]2!yL,c!yL':tQ!y1,:}O4S;6fw!#DG6!#Dl+;7O2S;8!wK2!#D61;4O2S;9!#D62HO2Q;9!#D62;4!#D6@!uV$O!sx$:!#D6-!s^$;:!#MNV8CQ9n!}l&RQ:XO4S;;Q:rQ:{O4S;!#L#%fvO2S;=!vd1vQ3I!{r%!{h/:9!{h$S;>!|xF!#37%S;?!|>0z!|>$;@!#3L$:nQ!~x$;!$d$0}!sK%B!xI34{!xA2S;CO4fxQ;8fwQ1ffy!#fb8!#5k%eO3Q:c!#ME,}Q!xy$!xW4!$dAo!s/'!$d9I;D!s95E!|x'E!|x%F!$d98!sa$!$d96!tQ+!$d#0;G!$d#%;G!s~%HO2S;I!|w&!v9$2M!{jBFO2S;!%_k2;8O2Q;J!{j4F!{jBI!{j+K!{j0FO1Q;K!$d#A;<Q!{,5!#I50!#AE%1Ff|!#I>$!#AL$;LO2!{T+!{C,!yr%f0!yq;!$aZ&;8!$aZ+;H!$aZ,;7!$aZ%;HQ!$aO%MQ:c!#R&$Q4iQ8]Q!$^X&;!&TD'!$89&|O2Q!$8+$Q!$^N9!uE&8`!$<a%!$^Q38a!sh&O!$^B+;M!$^B'Q8cQ!$O[$;M!$O['|fVO!$O[&;Mf|!$O[@!vp,~!vp-O2S;N!$Oh8~!uL+O2S;O!$Oc,;NQ;OO3f0pB!$O]>!$CY+!$D_7!$O_%Q!#K]'!$Nk0x!#PcE^!#N^&Q9u!#N[$:UQ:V!#A3$!yv0!%Bt3v!#P,,CO4Q9pQ:!%+#=:SQ9x!#PW':N!#?B1w!vC%!#Q~'QQ!#gT-8@!#gT$;Q!#O%%rQ:JfqQ1ffs!#Nh-!#NR>!$Mz+S;R!#NR7:\!v`&sQ7tQ9SQ7lQ:]O1!$KEi!%#KV3xQ3w!$KT+!%#K+!$KVI:]Q!$~y8!$K_N?!$KSL!s0$!zn;!{$C9\!{$2!%9H97PQ7QQ9b!$rC%!%7_%!%5i%7B!%5M5!y-<9d!$T&B9!%%/$!#r@;9f!sh2!#r+-9!%%L%;SQ6EQ;S!s='!%%L%;T!#q`%;TQ;S!$S\&0!#ql+;T!#Ub&kQ9l!$Re~!$Re&!z/%!&M{+!z,Q9l!$R]i!s2%!z6R!sz>!y|/:!y|2e!$+,Ec!%Xx&Q4]!%8s$;U!$5L+!#5F05~Q63!$5L'9AO4S;V!$6C;bQ8i!$7%'8yO4Q9>!su1z!sH$!$^&%5|O4S;WO4S;XO4f_Q5h!$P+5Q!$5O:9H!{VD!$\I%;Y!zq$Y!s='!$\O%;Z!zq'ZQ;Y!zq-!$4w&;ZQ!$4w2M!#<D$1Q!$\O/;[!%_t$!$\O+9O!t2&\!t2'\Q1Q!$\O1Pj!$\OJS;]!tY&;[!zM$!%1B&;^Q9S!$QJ/!#_h';_!|s~!|s/22!$\R[;_!|sdO!$\Lh[f0f8f5!$\L8Z!$[G1Z!$[G-Z!$[G+!sG+[!sW2[!sW/[!sW&!&NR@2O!&NHl!$[v'\!tf%!$[q%KQ!$[lKd!$[l8g!u2&_Q70f^f]!$[f$Q62!$W^'W!uI,!u@=OOfaQ2Mf`Q1ffb!#h~1!$[bD!&Sv+!&Sl/45Q46Q44!$]6H!&Sd'42!&Sd8!$[b6j!}1$K!$[PMc!$[P%KO1S;`!vk0f!u=&^Q6_!vi'fYQ43!vk+!viFfDOOf`Q2M!$EU8!$[KG!u%&KO2S;a!$[V$;b!uJ,0Q;a!#jr';c!#i2%;aO2S;dQ!#ih-!&Pt'!sC%e!$\&&;a!#dI+;b!s5&!$\&$;a!$\&$;fQ4GQ;a!$\&3;fQ;aQ1<eS;g!#d8'c!xm6;a!xmi!$\1A!$UK$!s2%4!',Q%!uf&!$J:$!$Ud+Q!$Ri:;h!#;[/!$U^0U!zM4!$\6P5wQ5xQ5O!$LJ$!%~8<5~!tV$iO4S;i!#>,&Q63Q66O4S;jO4f^Q4U!$b;4!#ZP&!w`$!$Zx3d!ta<!s2&9!tE$s!vG%!to%S;kQ1fQ!tB;!$[-5!sW%!t2/!u:%61!u:,O4S;lf^Q4~!u:4!$[-P!#Af$!s2%64!u5$!%<5$6fQ;VO4S;m!#AX;;h!%h[$;n!w\+9>Q;W!x\$_Q4~!#A94!$+d:dQ!uE9!$[<5!v=%67O4S;of^Q5I!uy6!$ZjB!uL>3I!#C~3!uI+5I!uI=!$HW$5;!$Zg$;pQ5;!$HW%;p!#TM+`!$>;$;qO2S;r!sJ8!#3n%5;!$Zg+;rQ3PQ5;!$Zg-`!$Zg6;qf`Q5Wf`!$Zg1dQ!vJ9!$Zg/!sI$!$Zg4;aO3O1S;s!$Zg7;t!wE6!$Zg?!wB%!#GN$f0!vo;=!tX&;s!$Zg7;tQ5r!sC$!$Zg=;sQ!$'k-;sf0O3S;u!s3$u!#:I%h!#K-Es!%{0&!{O$!$Nb%;nO!%]?,!yV&eQ71!%yy$6fQ!%y^$!z$:XQ9>!%pL'!s:%5~Q4!$Z7$O4Q6Z!sV1UQ9>!$Zu'!s:&!%%k$eO4S;v!#Yy%bQ68faQ1ffc!#>33!$%c+;s!$F_%]!#A4-!u|Bl!&#D&Q60!%`f$;wQ6[Q;iO!%tT,!t}+6`!t}+;vO4S;x!v&<eQ63!vT+94O4Q71!sH1bQ63!}N+9?O4S;yO4S;zO4faQ5f!#BN5!#N+;5_Q9Gf0!$]1%!#:~${O2O1S;|!$JME!$\\,!s]'}!vl%!%b_%KO2S;!#GU%Q1KQ;{O3S<0dS<1Q<0!t_&;{!t_2!t;-2O1S<2!$-,-<3f1Q1K!$^5<KO2S<4O1S<5!#Nl$<6Q6EQ<!sU'<4!#PN$<7!#O'%<7Q<6!$Jp+<4!#P7%<7Q9QQ!$\10Kf1O3S<8Q1C!&8:&!#NV$<9!#NV~!#NV'y!%+&^<9!#XKw!|W,34!z&>;|!#U0B;}!sh%!y3;<2!#dR-<:!xw3<5!xH&;!x_$;!x_,!xv%<!x_'<Q<;!#Up+!x_,<Q;]Q;^Q<8!#T'/K!$aO'n!}i6!$Vv1;hQ5zO4!$Vs77X!$V\'!$VK+9cO4S<=fhQ5h!$UL1!#uQi!sJ2>Q2!&;BIS<>!s95?!#uV%<?O2O3S<@!#uV8!sa$!#uV9!tV'!&#$2S<A!#u[%<!$EJ$<BO2S<C!#=+%!vC$!#>Z%!%[`4!#x23!']`-S<!#wp1S<EO2S<F!$Y^3!#vP/<@O2S<G!#vP15hO2Q<GO3dS<H!#vS/<@!%}n'<I!#vV8!uD$O4O2S<J!#vV-!sa$<J!sa$K!%[ZP4!%dT'Q6|!%Xh'!z4&S!zP$~!zP%@!s^087Q8?!$]K46a!$]K$<LO!s,$M!#:I88CQ7_!%c2'9`O4S<NQ8V!{[4_!{[2O4S<Ofif0fhQ1ffj!#A#5!&Nz%h!#wr+<BO3O3S<PQ<FQ3uQ5gQ<E!y@$B!#9c%<EO2O5S<QO4!#RS&!$6P$!&m|-KQ!&7]%!&wd$<RO2S<SO2Q;c!$>D54ef0Q!sE%a!$>9=<!#U~$;cQ;d!s?,4B!s?&S<T!$8m%!s6$!#RQ&<T!#S8/!&mA$!t;+!$8[-!&m<2<R!v&%U!&m<+!s9$6S<V!t''UQ;gO3S<W!#4h%oQ<OfiQ<F!w;2!$YbJ1>Q!&Gg+S<X!|\1O1S<Y!~v'!&ba$<Z!$Yg;!sd$!$3F6L!s<$<RO4S<[!#LY/!zC/!y|8;h!%c$$<\!z#1]fi!#393!uP-<DO1S<^O1S<_O1S<`!uF,aO2S<b!zb4!~~1ZO2S<c!~~2<FO2Q<c!~%$!$&S0<Z!~~,e!~~:[!~~+f!~~0ZO1Q<f!sa$g!$3ES59!%o?&Q7W!$Xk$<hQ8@Q<\!%ec-!~8+8V!~8+8DO4S<iO4S<j!~h:9Q7X!#3~44{!#3~%S<k!#|9/o!{|%l!sk17Q3I!#4;'!#4&$O4fjQ<bfiQ1ffk!#Px5<U!#WC&!{L+]fiQ!w}4!$Y%K4!sD:!|#-!$<S%<m!{c/n!s,%o!{}3!s$/S<p!|1'p!|1%qQ5ZQ!$YC7!sw$!sJ$r!|O7m!sD'sQ2QQ5\!#<M69!tJ1tQ!&cp$<t!s`%uO4S<v!#<H&]fiQ!$Z@-;aQ;aO3S<!$<J44Q!'rh,<xO2S<y!#=+5!|Y/zO2S<{!#S51<|!|jBqO2S<}!|j3bO2Q<}!{m$~!|j1q!|j+=0!|j:v!|j'=1!|j0qO1Q=1!sa$2!#<j8!{b/<kQ!z{5;h!z{6f0!zz;=!w5&<w!#;3%<b!&cN+<uO3O3S=3!sB-TO3S=4!#UR1<|Q5rQ<wQ<aQ<xQ<z!#UR%<u!#;[&xO2S=5!s4'zO2S=6O9O4Q<wQ!#Uh-<wf0O3S=7Q2:Q=7!#Rj%s!#3`E~!$nz&Q8;!$n`4;h!$n`$=8!$ez-!sE&UQ8X!%rm47W!&<#$=9O!#V2;9yQ<l!$mt44{!%uR&:!$9408=!tX$!%u-%!%tu$O4fmQ!$Xw&<yQ!z`4=:flQ1ffn!#V==<w!#RO$!#RD/eO3S=;dS=<Q=;!#L7&eQ!$Xx$K!$Xs1K!#Qi$==!$7A0!s>$f1O3S=>!t%,1KO3S=?!#5E%v!v86!$jl$!vD+;h!$[b$=@O4S=AQ!$jv49x!$j_'!$jN$!w8,!$bj7;h!$bj$=B!$bj+S=CO4fpQ<y!$bn1!#?EB!#?W7!s>72FO1S=DO1S=!+<b'S=!&`a/!s9%!#LI3S=H!#6u%=HO2O3S=I!#@$/!$Kj-!sd$!$L,8!t:$!&UW,DQ!t\%J!#E$%=J!t'%KO4S=L!#mo5!wC8!$9i1t!sm%2S=M!$o>,!w],!w,&2M!$fu3!#69/=IO2S=N!#692yO2Q=N!$CO2=I!$CO@!uC$!#63$O!#63-!s^$=O!$rcWX!$el&Q8R!$;y'=B!$=4$!sP/:<Q3I!$q6'!$;d$!~p9!$=V0fs!ve%P!$=Q+0!$=#1vO2O2!wV3;h!w<2O4fqQ2MfpQ1ffr!#?i5!#Hm$9w!#Hm+=K!#7d$QQ=M!#iJ%=Q!#iJ29wO2!x[&!sM$PQ9w!y]$K!#iJ$!xx&6O5fDQ=M!#=#$!$E=1!yM+u!sp'!s8&!#z5&uO2Q!#z,$Q!%|t<!sa%!$EF7!#zi%!$EF+=R!$EF5=R!$EF'ufO!$EF'=Rfu!%m{Aw!tK+S=S!$E98w!u9+O2S=T!$E9,=SQ=T!$E9D!#]T:!#]R/<w!$611r!{'9!&091;h!%$[$=U!#;<-!sE&=Q8B!#9h/S=!$5{/8WQ!&-X'=8!&-J+S=WO4flQ<{!&-N43Q!#9I1!$Co$!#9I-=!&@6&sQ7tQ=>Q7lQ=?O!$Cj~!$CjCyQ3wQ!'ak'!$CjS=?!$Cj~!$Cj:!%sUJ!yc,!$3sa]f0f:f7!$3s8\!$32-\!$32&!sE+]!sE/]!sE$!%dQ@3q!%dQl!$3O'^!tT&!z\$3!xj%!$3OGf!$3O8i!u2&aQ6cf`f_!$3S$Q6_!$/b'!'ZZ'!$+<>OOfcQ2M!&_i3!$3OI!%ik+!%ia05Q62Q46!$4{H!%ic'42!%ic8!$3O1S=X!$o,+3z!$n{$3z!$3ZMeO2S=YQ1!yP$1S=Z!vy0h!uK&`Q6Y!vw'f[Q8t!vy+!vwFfFOOfbQ2M!#ve5S=[!$3`P3zO2S=\!$3`$=]!uP,0Q=\!$3`'=^!$3`%=\O2S=_!sJ%!si&!$3`'!sC%`!$3`&=\!#_N+=]!s5&!$3`$=\!$3`$=aQ4GQ=\!$3`3=aQ=\Q1<eS=b!$3`'e!x~6=\!x~i!$3`A!$,}1!#@`$!uf%c!$-01!$'_;=c!#y7/!$-&0U!z^4!$3`P!%Z7%6!#}e$9@O4S=d!tY:UQ=c!$K4$=e!#{d&Q6`Q9BO4S=fO4f`Q4U!$:S4!#B[&!wc$!$3c3f!td<!s2%5z!ux$v!vJ%!tr'gQ1fQ!tB;!$3c5!sW%!t2/!u:%!%[n&9B!#=d$hf`Q4~!u:4!$3cQw!$%R/=c!$%R'aQ;xO4S=i!$#7;=c!%Vi$=j!w_+71Q;y!x_$aQ4~!#~p4!$3c:fQ!uE9!$3c5!v=%9CO4S=kf`Q5I!uy6!$3cB!uL>3I!$%]3;yO4S=l!$%>$I!uL=!#jp%3!$3f$=mQ43!#Hv&m!#Es+b!$3f$=nO2S=o!sJ8!#3t%43!$3f+=oQ3PQ43!$3f-b!$3f6=nfbQ5Wfb!$3f$S=p!w+/!vP8!$3i/!sI$!$3i4=\O3O1S=q!$3i7=r!wK6!$3i?!wH%!$,3$f0!vr;!#]d&=q!$3i7=rQ5r!sC$!$3i==q!#]#/=q!#]#$s!s3$s!#:U%j!|,9!%_C$=j!#uX$!%^h168!&t&4!#Ze2=q!$1|1i!t7:SQ6TQ=eO!%V6$!'1N%!'-}:!$0JM!#7h$tO2O1S=u!$0JP!s]'v!$0J-!#<=$w!#Bx$Q3zQ=tO3S=xdS=yQ=x!t_&=tQ<3f1Q3z!t+<!so%zO1S={!$&#$=|Q6EQ=|!vZ'z!$&U$=!&c=%Q=}Q=|!$/w+=z!$&>%=}!$/w33z!#]y$~Q1CQ3z!s>'O2S>0!$/w~!$/w'{!$/w^>0!$/w~=q!$/w@=u!$/wB=v!sh%!x`3:!x`3={!x1%>1Q6EQ>!t0+z!x_%>!&gf&>2Q>1!$/`+!xH+>2!$/`%=~!$/`-3z!$/`'!%W]6!#t0$!s2%7VQ=c!&d&%Q86Q<i!#@N-!#k877X!#k81S>3O4S>4fjQ5h!#k?1Q<@Q!$+w'!sI$<F!#kb3Q<HQ<IQ!$&^F85!#i&/=c!&h`&!&hV189Q<l!&\\/S>5O4S>6Q1fQ8EO4S>7fkf0!&b23!#6Y'!$%&$<QO4Q<VQ!#}h'qQ>7fkQ<F!&fA2<ZQ!#|+1!t;%!t_&AQ!&gl'=U!#x/&O4S>8O4S>9fkQ<b!&cg4<dQ<eQ!#ypI!#Xu1=c!#k\&8RQ=VO4S>:!#XV8!vR+3I!&`01S>;!#Xd$b!&`4:!#x\4qQ!uE9Q<qQ!#uQ'!sI$!#uQ-=\!#uQ$><!#m'7>=!v;6~Q=0Q!#sA:!uc%!#Zt$!&bC>!tS%><Q=3Q!#rH3>=Q5rQ><!#rH5=5Q!#r2%><!#<1/><f0O3S>>!s3$>!#:x%u!#I,9m!$z//=cQ6!$2S$!%bP19qQ=P!%WA/S>?!}b/!%]y-=@!%]h+S>@O4foQ=:!%SX3!#<}3><!#<}1tQ!#g{Db!%b}&Q8@!%M@$>A!%Zu/=c!%bs%!u`,!u%&yQ:=!#sT'9zO4S>B!#t%;qQ8B!#u?44{!zp$O4Q=!%#?08UQ;h!#u<'!#u'$S>CO4fnQ<yfmQ1ffo!#>p/!#=L/`O3S>DdS>EQ>D!#7j&`!#8T+7cf0Q;eO2S>F!$Ff->G!#8327cQ3z!sQ&!%~J$!#b+2!s{-!sa%2S>I!#?r1K!sx41KO2S>J!#fh1z!#tm&>K!uD,1KO3S>L!#=p~!#=p,!#bS-!#=pRL!#bH]!#=j=><!#=$$!x<;>F!$Ey->M!x23>!$u5$!x#<>I!#>R1!wu/>J!#gA->KQ7lQ>LO1!$;5;3z!#u3%3zO2O3S>NO2S>OO2Q=^!$;5:!sE%\!$;5=>!#M@%^Q=_!s?,4B!s?&S>P!$;5%!s6$!#Y~&>P!#Ze/!$;5$!t;+!$;5>>NO3O3S>Q!$;5+!s9$6S>R!t''QQ=bO3S>S!#91%{!#3sA7S!%Kb&Q:9Q9qO4S>TQ!%KP-=cQ8!$$O$:!%l_0:oQ:w!%]6$!%]+-9u!%]+$>UO4S>VO4S>W!#4/8:zQ;PQ9y!%CQ%YO4S>XQ;!$Bz0:TQ;h!%4_'!s:%9tQ8R!#5p%Y!#45$ZO4fuQ<{ftQ1ffv!#;h'!$=lL!#}M/4Q=EO1S>[!#|s3>\!s95]!#}-%>]!yt%^!$>0;!sd$!%JP8!t:$2O3Q>NO4S>_!#A/0!va-!vB8=c!%FD$>`Q:UQ!v4'aO4S>bfu!z\'!%Ar0<_O1S>c!u>,dO2S>e!va2!#}%1>^O2S>!+bK2<{O2Q>fO3dS>g!#}+/>^!$4<'>h!#}/8!ub$O4O2S>i!#}/-!sa$>i!sa$j!#}2S7V!%Rv&Q:UQ9tO4S>kQ:xQ>`!%Hr$!zI3@!zI,|O4S>lO4S>!$g;9:sQ:W!%I,'!s:&SQ4{!|:&S>!+`+0{!~o%o!sk1oQ3I!|O+>!&~8$>pO4fvQ>efuQ1ffw!#DM5>Q!#ac&!~B'!xR$!x$4!$>'N!y#%!$=M@>q!{N'q!{N%rQ5ZQ79Q<rQ!$<o-6FO1S>s!$<V%>s!sS%!wG$u!#F'&bfuQ!&/|1=\!#[;&>v!zo914Q2!%qm$>w!td,xO2S>!$<h6!{A/zO2S>!#G%3|!{RBrO2S>!$<h2>eO2Q>}!zU$!$<h0>r!{R+?!$<h9!ux$!{R$?!$<h/!sa$?1!sa$!#HM:!zJ->nQ!yc5=c!yc3?3O4fvf0!yb;!#Hz'v!$<O%>e!$<k+>tO3O3S?4!sB-TO3S?5!#II2|Q5rQ>vQ>dQ>xQ>!#II&>t!#Za%!wi$?6!s4'zO2S?7!#I_$!'xk$!#I_'vf0O3S?8Q2:Q?8!#GZ$p+01@!~NE89Q9p!~N&tQ:SO4S?9!%MS+:sQ=c!#;#$?!'y3+wO2S?!$]50;?Q;B!%Tw'!v{+:U!v{$O4S?<!#Gx:!s+&_!%WH&S?=Q>oQ:XO4!%WH&!~t0~O!$102:v!tt$!%Nt/S?>O4fyQ!$=8&>yQ!{04??fxQ1ffz!#KR>v!#KR1~!vs9!%YE$!t^&z!t^$yO4O4!%Q?5:y!tz0S?!&Ja/;AQ!%X<'?:!%X-,?AO4fxQ>y!%Q;4!#E$37f!#`d5!#H~$3!y_$BO1S?!'w{$S?DQ6EQ?!#E{&?B!#[T$?E!#[1%?EQ?D!#`_+?B!#[=%?E!&5J'!s~$f1O3S?F!&5E+!t<%3S?GO!$,W~!$,WC!#J&${!$,WZ?G!$,We!#J/9v!#J/77|!x,3?!&u[$S?H!wr$H!wr,!x1%I!wr'IQ?H!#`1+!wr,I!%GP%?FQ?G!#;I$p+01D!}G=!s+$9qQ:!#>N%;=Q:s!~b+!y\$J!sX1_!#3R&S?KQ=cQ:S!zw%L!sZ&{O2S?M!t:7_Q:U!s`&N!~K/p+01BO2S?OO2Q:!&:j+xO2S?!#Ge&;?Q:xQ:<O4S?!$=y=!t9,!'kU%?R!t93@O2O2Q:z!t6+yO2S?S!}D'=Q4{Q:!#U=$!s`2CO2O2S?T!t@:9!t@&U!v5$TO4S?VQ!#6A':vQ:t!~r$!vN%WO4f}Q>{f|Q1ff~!#HeJ!$G4E!+D2+S?!$_k4?Y!s95Z!#@L%?ZO2O3S?[!$F|;!sd$!$F|8?X!$F|25>O1S?\!#Po%?\!t'%]O4S?^!$%35?LQ!yO2!y>1Q1F!yA$!sp%2S?_!yF'?PQ!y',?WO4S?`f}!#A`6!#CS$^!uu1aO2S?b!wO2!#A#1?[O2S?!$`U2>{O2Q?c!$GV2?[!$GV@?!+;3'?d!#@y-!s^$?d!$GVV9tQ:t!}z%?;Q:vO4Q?MQ?VO4S?!,&2&|O2S?!|D1?RQ3I!{s%!{i/:n!%mV$?g!|yG!%vb%?h!|?3A!|y%sO4Q!#3M'?K!|o$S!|o7D!xF%i!xs3=c!xV2S?jO4f~Q?bf}Q1f!#A>%!#J,3!#V#$?!+Fy,?]!#C@$kQ?_!#~'%?k!#~'2?OO2!y{&!sM$PQ?O!{$$]O3Q3Q!zC-!%2R'!#6e$!z4$!y`4!~14!$ai-!#K34!s%A>Q25!zv'l!~$3!{;/m!s95n!~E'n!}@%o!$w=8?m!$w=2?lO1S?pQ!$vw$?!$by$?qO2S?r!~#&!uq$2M!|SBoO2S?s!|S2?bO2Q?s!|S4o!|SBr!|S+t!|S0oO1Q?t!%mTA?eQ!{q5!#3s4C!#3s'u!#9'&?SQ!{},!zF%f0!zE>!$tY&?b!$tY+?q!%mM,?a!%mM%?q!%mM&OQ?_!#O\$!$O61?!#WW'!$=Z%!#:6%Q!$=R$!$O&=!u>%!$O&7!$>6%!$O&+?v!$O&5?v!$O&&!tB$f\!$O,'?v!tT%!$O0?p+01E!tT+S?w!$O37!sL$!uE+O2S?x!$O6,?wQ?x!%mIK!#}#=!%fGe?!sx]!$JU~!$JU7_f0f<f9!$JU/!$H]&2]!$H]'2]Q!$E%-2]!$E%$2]!$E%G!$Dw$2]O1S?y!x+$3Q!$CgL3T!$C\$?z!t',0Q3T!#h3+!,I[$T!~I%1!$CV33TO2S?{!$CV&3T!#go+?z!s5&!$CV$3T!$CV$?|Q4GQ3T!$CV3?|Q3T!&5G/!$CS63T!$CS~!$CS@!uc%}!$CSJ?}!$CSq!$C4=?}!$C4$?~!$C43@0!$C4C!wA$!$C4V?}!$C42@1Q1fQ!tB;!$C45@!'$p3!u:%!$C41@2!$C4u?}!$C42@!'%796e!w%$nO4S@4!$C4e!uE9!$C45!v=%9CO4S@5!$C4Z!uL%!$B_E!$BQ$!$A$/!tD9!$A$/!sI$!$A$43TO3O1S@6!$A$7@7!$A$R!u<%!$A$J@6!$A$7@7Q5r!sC$!$A$=@6!#a</@6f0O3S@8!s3$8!$A$F@4!$A$[@6!$A$N?~!$A$s3TO2S@9O2O1S@:!$A$P!s]';!$A$-2]O2S@!#9V$1Q2]Q@9O3S@=dS@>Q@=!t_&@9!$A$$2]!t+<!so%?O1S@@!#Z<$@AQ6EQ@A!vZ'!'Qg$S@B!#ZG%@BQ@A!#_G+@?!#ZS%@B!$A$32]f1O3S@CQ1!$:,$!$A$'@D!$&6~!$&6'|!$A$^@D!$A$~@6!#_3$!yW;@:!$%T1!y=4@;!sh%!x`3:!x`3@@!x1&E!xH$E!xH,!x_%F!xH'FQ@E!#_u+!xH,F!$A$%@C!$A$-2]!$A$N?}!$A$5>3O4S@G!$@SC!sI$!$@So?}!$@S,>5O4S@HQ!$@4&@I!$@4Y@I!$@4I!t;%>8O4S@J!$?mu?}!$?m2@K!t@$!$?@V!tp9!$?@/!sI$!$?@-3!%C8$S@L!$?@7@M!$?@R!u6%!$?@J@L!$?@7@MQ5rQ@L!$?@?@L!#:I0L!#:I$N!s3$N!$?@O?}!$?@,!$>y&!$>ZM@L!$>ZH!$>;1?}!$>;,!$=t&!$<u?!#9A-?{O3S@OdS@PQ@O!#3_%?{Q>G!#3_27cQ2]!$<T$@Q!$<TC!sa$2S@R!$<T@2]!$<T$@S!#T40!s>$!#9F$T!t{,1KO3S@U!#9D~!#9D,!$<T]@U!$<Tx@L!#8T%!ws2M!#8T3Q!$<=@@R!$<==@S!$<=-@TQ7lQ@UO1Q>RQ!$9??!$8x1?}!$8x,>VO4S@V!z[$!$7C:>^Q!$5>1!sW&aO4S@W!$/:6O7Q>gQ>hQ!$2pI!$2Q$!tq&T!tq$!&^,$:nQ>lO4S@X!t@$!$1+V!tp9Q>rQ!$/N'!sI$!$/N13T!$/N&@Y!#~K7@Z!uk6~Q?0Q!$,1:!u;%!$+\J@YQ?4Q!$+53@ZQ5rQ@Y!$+55?6Q!$'w%@Y!#6>0Y!#6>$[!s3$[!$'wC!$'X1?}Q9!,B#$?;Q!$&v&!$%e%!$%IF@Y!#3M$!|-2!#Hw-7cf0Q=`!#H5$\!#4L0!#Ga2!#4O$!sS']!t&%!$F`:5_Q@RO1S@^!s{1!$$z52]!$$z$@_O1S@`!#Bx%aQ6EQ@a!uA'_!#CN%b!#C7&bQ@a!#HY,_!#C7&b!$$z'!s~$!#64$c!$$z+!t<%3S@d!$G875DO2S@eO2Q4?!sE'!$Fz2!sE%8!$Fz=@eO2!si%4!+a?'FQ4B!s?&S@f!$Fz%!s6$!#]J&@f!,Y+0eQ48!t;,!$Fz55QO3S@g!$Fo+5D!#^A,@gQ!,Xu+p+01G!z16!s+/:XQ:!&as%?SQ?!&zA+}O2S@!,TW&?RQ?}Q:!$UC$@!,xW&~O2S@!'L?62_!#u'&S@k!#s32E!vE$!#u@&!t-&UQ;=!#|j$@!,VB=!t+,!+Ig%@mQ?TQ;?O4!#m++?NQ4{Q:!-;A$!tJ2FO!$3e2?hQ=c!#uA4:r!#uA%O4S@nO4p+01AQ>y!~#&f!#sR$!#56&!#~:@6!#r14@o!#r1%@oO2O3S@p!#}P86nO2O3Q7:Q5DO4S@qQ!#bM4@iQ!wK2@kQ4O!w$+!vo,@nO4S@r!uB%!#|S2>Q!$?$,@sO2S@t!ud8!#rz1@pO2S@!+s;2>yO2Q@u!#rz2@p!#rz@!uW$O4O2S@v!#rz-!s^$@v!#|OV:SQ:!&L,%?JQ?KO4!vM,?h!{=$s!xU%!,5g%!uk$O2S@!$OB0@mQ3I!z%5?;!z%$S@y!zuG!|x'i!|x%!|n/4{!|n&!zr3G!zr4@k!zr$!xN0S@z!zd%BQ!w~%A!w~&C!#=O5@g!,Y4'!#3-+!y/'!xe:!#{TA!,/Z4S@{!{K'{!{K%|!#zV86G!#zV0R!#zN%1R!s]%}O2S@!'An&!tt'2M!z[H|O2SA!,R|2@tO2QA0!z[4|!z[B!'@A'A!$F#/!s^$A1!#zWA@wQ!yh54O!yh+!yW,!x8+f0!x7A!#z@&@t!#z@+@}!#z@,@s!#z@%@}!#z@&RQ48Q=\Q3T!#z@148!#wy5FO2Q!#rs$!#z@+4B!#z%5!#s@%!#z%+A2!#z%5A2!#z%-Ff_!#z%'A2!t=%!#z%1!t:5!ti+H!ti+O2SA3!#yd,4BQA3!&h/c!#wz;!#@+&Y!#JA%!$DjP?}!$Dj,!$DK&!$D+&{!$D+6!#CP:@\!#L/0!#Ll0]!tl%!#C1:@^!sc1!#C%/@`!#BW$A4Q6EQA!wj'@_!#C,$A5!#Bb%A5QA4!#_#,!#Bn&A5!$?v%@cQ@d!#Qb~!#Qb1{!#QbYd!&`H~!&`HB!$$7~!$$7~!$$7A!&]8'10211000!s'$!sF~!sF$i2M2M!u+%M!s+$Ai2N2K!u&%!#]c&WQ!%F_$O!#3]$fVO!-d6,Q!-s|&!-fK$!s0$SO2!+68@!-s$+f5OO!-eB&g01QJO2fPQ1ffR!~3/ei2O1!+Xl$O!va%i2P2K!v]%Pi2Q3SP!%Id$Qi2R3SP!uo%Ri2S3x3!+YS$Si2T3x3!s@%Ti2U3x2!-dM$Ui2V3x2!st%Vi2W3x27!s3$Wi2X3x26!s3$Xi2Y3x!{o&Yi2Z3x24!s3$Zi2[3x2!~}%[i2\3x2!{;%\i2]3x2!tP%]i2^3x!-=z%^i2_3x1!tP%_i2`3x1!tP%`i2a3x1!tP%ai2b3x1!tP%bi2c3x1!tP%ci2d3x1!tP%di2e3x1!tP%ei2f3x1!tP%fi2g3x1!tP%gi2h2x!t$%hi2i2x!t#%ii2j2x!s~%ji2k2x!s}%ki2l2x!s|%li2m2!-m[%mi2n2fc!s2$ni2o1F!s1$o!s+$Hi2p2fl!s2$p!s+$Ci2q1k!s1$qi2r2SP!s2$ri2s1Q!s1$so").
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
