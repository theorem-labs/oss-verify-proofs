(*                       PROOF of the fixed statement U_A16_stmt (                                  = D17b/DU/Tr2/Seg/U_A16.v):
   ARM 16 (OP_INF_SETDICT) of target_run on the r2 UBSAN pin (api r2         ,             ubsan         , lps         ; dsl_step
   inlined), entry target_run+0x5fc (P_ARM_ENTRY 16), exit target_run+0x29a0 (P_ARM_EXIT). ONE self-contained file: (1) the arm's
   own machine walk on the r2 UBSan pin (us16_s0 .. us16_s5), (2) small pure lemmas proved here under RULING    , each naming its
   11-15 source, (3) the arm theorem setdict_U_r2 : arm_stmtP .. 16 and the closing theorem U_A16_proof : U_A16_stmt (the B form by
   the shared lift sites/du/ArmBud_r2,    ). Port of the 11-15 D17b/DP/Sp/P_setdictO.v (setdict_O, l.206-642) and
   D17b/DP/Sp/P_setdictO_head.v (os16_s0 .. os16_s5) over the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP} (       's UBSan
   section: in r2 dsl_step is inlined, so the UBSan walk has the plain shape), with the FREE librep / hp (        R1,    , R7) and
   the shared r2 DU sites as Section hypotheses (R3,    ,    ,    ,    ); it follows          's plain r2 port.
   r2 UBSan listing (symbol + offset only):
     target_run+0x5fc add a0,sp,504 ; li a1,0 ; jal want_inf                                                       (us16_s0)
     target_run+0x608 li s10,2 ; bnez a0 ; [j +0x2944] ; ld a1,24(s8) ; bnez a1 ; [j +0x2944] ; mv s0,a0 ;
                      add a0,sp,504 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes                                       (us16_s1)
     target_run+0x634 ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal inflateSetDictionary                (us16_s2)
     target_run+0x648 mv s2,a0 ; auipc+add a1 = fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note           (us16_s3)
     target_run+0x664 add a0,sp,504 ; mv a1,s0 ; jal note_msg                                                      (us16_s4)
     target_run+0x670 j +0x778 ; snez s10,s2 ; j +0x2944 (the accounting tail, sites/du/acct_post_r2)              (us16_s5)
   r2 UBSan changes against 11-15 (plain): offsets; V 536 -> 504; no op spill word (the arm writes nothing of its own at / above
   SPF: its window is V alone; the op index stays in s5); the statics stay in s8; both skip exits set s10 := 2 and go straight to
   the accounting tail target_run+0x2944, the done exit sets s10 := (rc != 0). R6: the arm reloads nothing (no PK_CFG);      no
   stack-bound premise (LO_FRAME) is used. R4: dsl.c fa6ddf48 l.1253-1263 = ZArmsGen.op_inf_setdict (Z16 unchanged).
   Section hypotheses (11-15 source in w2 D17b/DP/Sp/P_setdictO.v unless named):
   - LR_FRAME, LR_VM (sites/du/note_siteG_r2's LR_FRAME_law / LR_VM_law), LR_ZSTRM: D17b/DU/Tr2/ArmStmtP.arm_machP fields lr_frame,
     lr_vm, lr_zstrm (   ; they carry srep_def_frame l.93, srep_inf_frame l.95, srep_def_map l.97, srep_inf_map l.99,
     trep_frame l.101, trep_fp l.103 and the LibRepP slot_rep use l.358-363, l.599);
   - LR_INF_MSG : sites/du/LibRepMsg_r2.LR_INF_MSG_stmt (   ; SREP_INF_MSG_P l.113 + the alignment l.591);
   - TW : towrite_stmt l.109 (   );
   - want_inf_site_stmtO_r2 : sites/du/want_inf_site_stmtO_r2 (WI l.111; A_wantinfO_stmt.v:141);
   - stage_siteP_stmt_r2 : sites/du/stage_siteP_stmt_r2.stage_siteP_stmt (STAGE l.115; A_stageO.v:132);
   - inflateSetDictionary_siteP_r2 : sites/du/inflateSetDictionary_siteP_r2 (ZI_SD l.116 + ZI l.110 + the re-file l.415-545; R7);
   - note_siteG_r2 : sites/du/note_siteG_r2 (A_noteGO.v:74); note_msg_siteO_r2 : sites/du/note_msg_siteO_r2 (PA_notemsg.v:117);
   - acct_post_generic_r2 : sites/du/acct_post_r2 (acct_from_tailK P_infO_lib.v:243 + the tail, l.121 / l.635-641; row P_H1_ACCT);
   - Z16 l.117; BK16, BKK16 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmKitP BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import note_siteG_r2 note_msg_siteO_r2 LibRepMsg_r2 acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2 inflateSetDictionary_siteP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** (1) the arm's own machine walk on the r2 UBSan pin                *)
(* ===================================================================== *)
Definition U16_ENTRY : Z := (addr! (AddrU.f_target_run + 0x5fc)).       (** = P_ARM_ENTRY 16 *)
Definition U16_RET_WI : Z := (addr! (AddrU.f_target_run + 0x608)).      (** ra of the jal want_inf *)
Definition U16_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0x634)).   (** ra of the jal stage_bytes *)
Definition U16_RET_ISD : Z := (addr! (AddrU.f_target_run + 0x648)).     (** ra of the jal inflateSetDictionary *)
Definition U16_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x664)).    (** ra of the jal dsl_note *)
Definition U16_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x670)).     (** ra of the jal note_msg *)
Definition U16_FMT : Z := AddrU.a_target_run_17.                         (** .rodata "inf_setdict n=%lu rc=%d\n" *)

(** the V bytes the accounting tail writes: n_ok .. last_rc (V+88 .. V+120) and digest (V+160 .. V+168) *)
Definition utail_fp (SP : Z) : list (Z * Z) := [(SP + 592, SP + 624); (SP + 664, SP + 672)].

Lemma U16_ENTRY_arm : U16_ENTRY = P_ARM_ENTRY 16.
Proof. vm_compute. reflexivity. Qed.

(** target_run+0x5fc: want_inf(V, NULL) *)
Lemma us16_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U16_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_want_inf) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U16_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U16_ENTRY, U16_RET_WI in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** target_run+0x608: back from want_inf (a0 = the stream word): s10 := 2 ; the two NULL tests (s, sc_dict) ;
    stage_bytes(V, sc_dict, 32768, K_RAW) *)
Lemma us16_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: the accounting tail with rc 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_dict = NULL: the accounting tail with rc 2 *)
  (pv <> 0 -> sdict = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> sdict <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U16_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2)
                      x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U16_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR SDR MI SD KS0 KS1 KC.
  unfold U16_RET_WI, U16_RET_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 24) with AddrU.d_sc_dict in SD by reflexivity.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2944 *) zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* ld a1,24(s8) ; bnez a1 *)
    zstep. zstep.
    destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
    + subst sdict. br_f B1. try clear B1. (* j +0x2944 *) zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* mv s0,a0 ; add a0,sp,504 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.

(** target_run+0x634: back from stage_bytes (n in a0): a1 := sc_dict ; s1 := n ; a2 := (int) n ; a0 := s ;
    jal inflateSetDictionary *)
Lemma us16_s2 : forall (Q : machine_state -> Prop) (SP sdict n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U16_RET_ISD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 n) x8 (Z_to_bv 64 sdict)
                   (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_inflateSetDictionary) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U16_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SDR NR MI SD K.
  unfold U16_RET_STAGE, U16_RET_ISD, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 24) with AddrU.d_sc_dict in SD by reflexivity.
  (* ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal inflateSetDictionary *)
  zstep. zstep. zstep. zstep. zstep.
  replace (n + 0) with n by lia. rewrite (swrap32_id n) by lia. exact K.
Qed.

(** target_run+0x648: back from inflateSetDictionary (rc in a0): s2 := rc ; dsl_note(V, fmt, n, rc) *)
Lemma us16_s3 : forall (Q : machine_state -> Prop) (SP : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U16_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U16_FMT) n rc x14 x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U16_RET_ISD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U16_RET_ISD, U16_RET_NOTE, U16_FMT in *.
  (* mv s2,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note *)
  do 7 zstep. exact K.
Qed.

(** target_run+0x664: back from the note: note_msg(V, s) *)
Lemma us16_s4 : forall (Q : machine_state -> Prop) (SP : Z) (pv : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U16_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 pv x9 (Z_to_bv 64 (SP + 504)) pv x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 pv x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U16_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U16_RET_NOTE, U16_RET_MSG in *.
  (* add a0,sp,504 ; mv a1,s0 ; jal note_msg *)
  do 3 zstep. exact K.
Qed.

(** a nonzero int rc read as a u64 is nonzero (         's land64_nzU /          's snez_rc) *)
Lemma snez_rcU : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? Z.land rcz 18446744073709551615) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz RC. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  assert (0 < rcz mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcz 0).
    - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** target_run+0x670: back from note_msg: j +0x778 ; snez s10,s2 ; j +0x2944 (the accounting tail, rc != 0 in s10) *)
Lemma us16_s5 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U16_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U16_RET_MSG, P_ACCT in *.
  (* j +0x778 ; snez s10,s2 *)
  zstep. zstep.
  rewrite (snez_rcU rcz RC).
  (* j +0x2944 *)
  zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** (2) small pure lemmas (RULING    )                                *)
(* ===================================================================== *)
(* ===================================================================== *)
(** ** the frame at / above SPF (r2 UBSan vocabulary)                    *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/PA_hnO.v:42) *)
Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  unfold pclient in *. destruct HC as [[H1 H2]|H]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact H].
Qed.

(** V lies in the arm's window (11-15 P_infO_lib.v W17_arm, for V alone) *)
Lemma winVP_arm : forall F a, winVP F a -> winArmP F a.
Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *. lia. Qed.

(** want_inf with hn = NULL writes V only (A_wantdefO_stmt.hnWinO at hn = 0) *)
Lemma hnWin0_winVP : forall F a, want_inf_site_stmtO_r2.hnWinO F 0 a -> winVP F a.
Proof. intros F a [H|[H _]]; [exact H| exfalso; apply H; reflexivity]. Qed.

(** (11-15 D17b/DP/Sp/PA_hnO.v:67, word for word) *)
Lemma rw_cells_presP_keepO {rc : runConstT} : forall F (Wn : Z -> Prop) m m' A cs,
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

(** the five pscratch bands ride across a [presP F (winVP F)]: none meets V (11-15 P_infO_lib.v:288 pscratch_W17, r2 UBSan
    bands) *)
Lemma pscratch_winVP {rc : runConstT} : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
Proof.
  intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [| split; [| split]]].
  - exists scr. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
  - exists sc2. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S1| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
  - exists sc3. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S2| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
  - exists hl. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S3| exact PR| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
    intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in X, Ha. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact S4| exact PR| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
    intros a Ha X. unfold winVP, P_V_OFF, P_LOCALS_OFF in X, Ha. cbn in Ha. lia.
Qed.

(* ===================================================================== *)
(** ** monad and arithmetic helpers                                      *)
(* ===================================================================== *)
(** (11-15 P_arm_lib.v:76) *)
Lemma implMD_bind_cps {rc : runConstT} : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 P_infO_lib.v:111) *)
Lemma rw_cells_nil17 {rc : runConstT} : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
(** (11-15 P_infO_lib.v:101) *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(* ===================================================================== *)
(** ** the D-state lemmas                                                *)
(* ===================================================================== *)
(** the note D-state of note_siteG_r2 (vnote_d_r2, its text = 11-15 PA_model.vnote_d): P_infO_lib.v:119, PA_model.v:172/183 *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d
  /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l /\ d_h (vnote_d_r2 fold l d) = d_h d.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
Lemma vnote_d_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add DslBytes.fnv_fold zlength].
  - constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
(** (11-15 PA_model.v:183, over note_siteG_r2's vnote_d_r2) *)
Lemma vnote_d_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

(** (11-15 D17b/DslSpec/ArmGrowP.v:38, :48; ArmGrowP is not built for r2) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply SpinePure.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** (11-15 PA_model.v, the renderers' lengths;       's Tr2/Sp/PA_model.v has the same text, not built yet) *)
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

(** P_setdictO.v l.124-145, the note's lines *)
Definition setdict_lineO (n rcx : Z) : list Z := s"inf_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma setdict_lineO_len : forall n r, 1 <= zlength (setdict_lineO n r) <= 239.
Proof.
  intros n r. unfold setdict_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length n) as L1. pose proof (sdecZ_length r) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma setdict_lineO_bytes : forall n r, Forall (fun ch => 0 <= ch < 256) (setdict_lineO n r).
Proof.
  intros n r. unfold setdict_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma zline_inf_setdictO : forall n rcx, 0 <= n < 2^64 -> -2^31 <= rcx < 2^31 ->
  renders ZF_inf_setdict_n [PA_lu n; PA_i rcx] (s"inf_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ [10]).
Proof. intros. pp_zline. Qed.
Lemma nm_lineO_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

(** P_setdictO.v l.146-182, the grant's D-state facts *)
Lemma nodup_app_intro_sO : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
Qed.
Lemma ids_ok_grant_sO : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
  (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
Proof.
  intros nb bl n0 n [FA ND] Hn HB NDb. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
  - rewrite map_app. apply nodup_app_intro_sO; [exact NDb| exact ND|].
    intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
    rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
Qed.
Lemma dinv_hook_sO : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hook_sO : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
(* ===================================================================== *)
(** ** (3) ARM 16                                                        *)
(* ===================================================================== *)
Section Arm16U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields the proof uses *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
            
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.
  Hypothesis TW : towrite_stmt.
  (** R3 /     sites (UBSan twins) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis inflateSetDictionary_siteP_r2 : inflateSetDictionary_siteP_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  (** the model (R4) and the budget keep facts (   ) *)
  Hypothesis Z16 : zstepD 16%N = ZArmsGen.op_inf_setdict raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK16 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.
  Hypothesis BKK16 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.

  Theorem setdict_U_r2 : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 16%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 16%N d) with (zstepD 16%N d).
    rewrite Z16. unfold ZArmsGen.op_inf_setdict.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- U16_ENTRY_arm. unfold wz in *.
    (* ==== target_run+0x5fc: want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (us16_s0 _ (ac_sp F) m FR fc). apply evt_done.
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO
              | exact PAY| exact CFG| exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST
              | exact DI| exact RM1| (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U16_RET_WI) by (unfold U16_RET_WI; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    (* the window from the entry: V alone *)
    assert (PR02 : presP F (winVP F) m m2) by (eapply presP_weakenO; [exact (hnWin0_winVP F)| exact PR2]).
    (* the statics' sc_dict cell *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== target_run+0x608: s10 := 2 ; the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply implM_prefix'.
    eapply (us16_s1 _ (ac_sp F) pv (A3 + 16) m2 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact SD24| | |].
    - (* ===== want_inf gave NULL: SKIP, the accounting tail with rc 2 ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      pose proof (pscratch_winVP F m m2 AOK PSCR PR02) as PSCR2.
      assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_weakenO; [exact (winVP_arm F)| exact PR02]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      unfold P_ACCT. change (addr! (AddrU.f_target_run + 0x2944)) with P_TAIL_GENERIC.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 16%N d d2 m m2 st2 c2 DSL_SKIP).
      unfold acct_pre. refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC2 (conj PSCR2 (conj PRA2 (conj DI2 (conj AF2 FRM2)))))))))));
        [unfold DSL_SKIP; lia| lia].
    - (* sc_dict = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* ===== the stream at pv: stage, inflateSetDictionary, the note, note_msg ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      (* ==== d <- stage SC_DICT K_RAW (sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A3 + 16) 2%nat K_RAW FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24
          | clear - Y1 Y4 AH; lia | left; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even U16_RET_STAGE) by (unfold U16_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (zlength_nonneg' inb); zlen; lia).
      unfold STAGE_DEPTHP in MU3.
      (* ---- re-open at m3 ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      assert (SDm3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      (* ==== target_run+0x634: a1 := sc_dict ; inflateSetDictionary(s, sc_dict, (uInt) n) ==== *)
      apply implM_prefix'.
      eapply (us16_s2 _ (ac_sp F) (A3 + 16) nst m3 FR2 fc2); [clear - Y1 Y4 AH; lia| exact NR| exact MEMI3| exact SDm3|].
      apply evt_done.
      eapply implMD_bind.
      { rewrite <- PWSL3. subst nst.
        eapply (inflateSetDictionary_siteP_r2 F d3 st2 m3 c3 slot hnv z ist (A3 + 16) inb);
          [ exact AOK | exact MC3 | exact DI3 | exact SLT | exact NTH3 | exact SDm3 | exact DICTB3 | exact IBY | lia
          | unfold ZI2_TICKS_r2; pose proof (vw_alloc_n _ WF3); rewrite J3N; pose proof (mf_alloc_n _ _ _ MF2); lia
          | unfold U16_RET_ISD; vm_compute; reflexivity | exact FRM2 ]. }
      cbv beta. intros [ist' zr] d' st' ms4 PO4. cbv beta iota in PO4.
      destruct PO4 as (u0 & u1 & u2 & p1x & p2x & p3x & p4x & p5x & p6x & p7x & u3 & u4 & u5 & u6 & FRR4 & fc4 & m4 & nb
                       & -> & FRM4 & RCR & ED' & AN4 & NBF & NBND & MC5 & PR34).
      remember (d_alloc_n d') as n4 eqn:EN4. subst d'.
      set (d4h := sd_alloc_n (sd_blocks d3 (nb ++ d_blocks d3)) n4) in *.
      set (rcv := zr_rc zr) in *.
      rewrite (ret_pc_even U16_RET_ISD) by (unfold U16_RET_ISD; cbn; lia).
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d5 := sd_h d4h (set_nthN slot (d_h d4h) e1)) in *.
      (* ---- the D-states ---- *)
      assert (DI4h : dinv d4h).
      { subst d4h. apply dinv_hook_sO; [exact DI3| | unfold ZI2_TICKS_r2 in AN4; rewrite J3N in AN4 |- *; pose proof (mf_alloc_n _ _ _ MF2); lia].
        eapply ids_ok_grant_sO; [exact (di_ids _ DI3)| lia| exact NBF| exact NBND]. }
      assert (MF34 : mf 2 d3 d4h) by (subst d4h; apply mf_hook_sO; [lia| exact PC3| unfold ZI2_TICKS_r2 in AN4; lia]).
      assert (DI5 : dinv d5) by (subst d5 e1; apply hstore_dinv; [exact DI4h| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF05 : mf 3 d d5).
      { replace 3 with (1 + 0 + 2 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]| subst d5; eapply hstore_mf0; exact MF34| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      (* ==== the model: hstore ; the note ==== *)
      apply implMD_modify_bind.
      apply implM_prefix'.
      eapply (us16_s3 _ (ac_sp F) (Z_to_bv 64 nst) (Z_to_bv 64 rcv) m4 FRR4 fc4). apply evt_done.
      unfold U16_FMT.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st' m4 c3 ZF_inf_setdict_n _
                  [PA_lu nst; PA_i rcv] AddrU.a_target_run_17 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply zline_inf_setdictO; [exact NRU| exact RCR]
          | vm_compute; reflexivity
          | apply setdict_lineO_len
          | apply setdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB5; lia
          | exact FRM4 ].
        split; [split; [exact NRU| apply unsigned_lit; exact NRU]|].
        split; [li17 RCR| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"inf_setdict n=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply setdict_lineO_len).
      pose proof (vnote_d_pcfeO true l1 d5) as (P6 & F6 & O6 & EH6).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5)).
      { apply vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]. }
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d5)).
      { replace 4 with (3 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d5) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      assert (PWS6 : pws c6 = pws c3) by (subst c6; unfold pws, vnote_vmc_f_r2; vmcbn; reflexivity).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite O6; clear - OB5 LL1; lia).
      (* ---- the msg cell of the stream at m6 (    LR_INF_MSG), its placement (lr_zstrm) ---- *)
      pose proof MC6 as (LA6 & LBL6 & errv6 & _ & _ & _ & _ & _ & _ & HP6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _).
      assert (NTH6 : nthN slot (d_h d6) h_empty = e1).
      { subst d6. rewrite EH6. subst d5. cbn [d_h sd_h]. rewrite nthN_nth, set_nthN_set_nth. apply nth_set_nth_same.
        rewrite (vw_h_len _ (di_wf _ DI4h)). lia. }
      destruct (LR_INF_MSG m6 d6 (pws c6) LA6 LBL6 slot (zr_strm zr) ist' hnv st6 (ac_lb F) LR6 HP6 SLT NTH6) as (ma & ZM & MSG6 & PV8).
      rewrite PWS6, PWSL3 in MSG6, PV8.
      destruct (LR_ZSTRM m6 d6 (pws c6) LA6 LBL6 slot (ZO_inf (zr_strm zr) ist') LR6 SLT ltac:(rewrite NTH6; reflexivity) eq_refl)
        as (pz & Az & tz & INz & ZLO & ZHI).
      rewrite PWS6, PWSL3 in ZLO, ZHI.
      assert (INzL : In (pz, Az, tz) (ac_lb F ++ LA6 ++ LBL6)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INz).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 INzL) as (SB1' & SB2' & SB3' & SB4' & SB5'). cbn in SB1', SB2', SB3', SB4', SB5'.
      (* ==== target_run+0x664: note_msg(V, s) ==== *)
      rewrite (ret_pc_even U16_RET_NOTE) by (unfold U16_RET_NOTE; cbn; lia).
      rewrite PWSL3.
      apply implM_prefix'.
      eapply (us16_s4 _ (ac_sp F) (Z_to_bv 64 pv) m6 FR6 fc6). apply evt_done.
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d6 st6 m6 c6 (zr_strm zr) pv ma);
          [ exact AOK | exact MC6 | exact ZM | exact MSG6 | exact PV8 | lia
          | clear - SB1' SB2' SB3' SB4' SB5' ZLO ZHI CE AL; lia
          | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; apply nm_lineO_len).
      assert (DI7 : dinv (vnote_d_r2 true l2 d6)).
      { apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]. }
      assert (MF07 : mf 5 d (vnote_d_r2 true l2 d6)).
      { replace 5 with (4 + 1) by reflexivity. eapply mf_trans; [exact MF06| apply vnote_d_mf; [exact LL2| subst d6; rewrite P6, F6; exact PC5]| lia| lia]. }
      set (d7 := vnote_d_r2 true l2 d6) in *.
      rewrite (ret_pc_even U16_RET_MSG) by (unfold U16_RET_MSG; cbn; lia).
      (* the window: V alone, from m to m7 *)
      assert (PR07 : presP F (winVP F) m m7).
      { eapply presP_trans; [exact PR02|]. eapply presP_trans; [exact PR23|]. eapply presP_trans; [exact PR34|].
        eapply presP_trans; [exact PR6| exact PR7]. }
      pose proof (pscratch_winVP F m m7 AOK PSCR PR07) as PSCR7.
      assert (PRA7 : presP F (winArmP F) m m7) by (eapply presP_weakenO; [exact (winVP_arm F)| exact PR07]).
      assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rcv), the accounting; target_run+0x670 j +0x778 ; snez s10,s2 ; j +0x2944 ; the accounting tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      set (c7 := vnote_vmc_f_r2 true l2 c6 (zlength l2) (vnote_emitted_r2 c6 (zlength l2))) in *.
      eapply (us16_s5 _ (ac_sp F) rcv m7 FR7 fc7); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      unfold P_ACCT. change (addr! (AddrU.f_target_run + 0x2944)) with P_TAIL_GENERIC.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 16%N d d7 m m7 st7 c7 (rc_okZ rcv)).
      unfold acct_pre. refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MC7 (conj PSCR7 (conj PRA7 (conj DI7 (conj AF7 FRM7))))))))))).
      lia.
  Qed.

  (** THE STATEMENT (U_A16.v): the B form, by the shared lift (   , sites/du/ArmBud_r2) *)
  Theorem U_A16_proof : U_A16_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A16_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 16%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 16%N setdict_U_r2) BK16 BKK16).
  Qed.
End Arm16U.
