(*                     (api r2          PLAIN, pin            , lps         ): P_A06 = ARM 6 (def_setdict) of target_run,
   PROVED over the fixed statement Tr2/Seg/P_A06.P_A06_stmt (arm_stmtPxB 6), never edited.
   ROUTE: the 11-15 proof D17b/DP/Sp/A6PO.v (unit-d; Section Arm6O l.88-131, Theorem dsetdict_O l.266) and A6PO_head.v,
   the same steps with the r2 offsets (entry target_run+0xd50), frame (Tr2/PSpFrame: V @SPF+520, op spill @SPF+264) and
   registers (statics pointer reloaded into s8). The machine pieces are ApiArm2.P_A06_head (built, rc 0).
   SECTION HYPOTHESES (        R1,    , R3, R7,    ), each with its 11-15 source:
   - LR_FRAME, LR_VM: the arm_machP fields lr_frame / lr_vm over the free librep (   ); 11-15 Lets A6PO.v l.133-134
     (lr_frame_ok / lr_vm_ok from srep_def_frame l.99, srep_inf_frame l.101, trep_frame l.107, trep_fp l.109).
   - TW : towrite_stmt (A6PO.v l.115;      proved on r2 by       , towrite_proof_r2).
   - want_def_site_stmtO_r2 (WD, A6PO.v l.130; site                                       ).
   - stage_siteP_stmt_r2 (STAGE, A6PO.v l.128; site                                    ,       ).
   - deflateSetDictionary_siteO_r2 (R7: ZD2 l.129 + SREP_DEF_ADLER_P l.120 + SREP_DEF_RDI_P l.126 + the re-file l.411-602;
     site                                              ,         ).
   - note_siteG_r2 (R3: the 11-15 proved lemma A_noteGO.note_siteG, used at A6PO.v l.616; site note_siteG_r2.v,       ).
   - cnt_skip_r2, tail_generic_r2, acct_from_tailK_r2 (R3.5, row P_H1_ACCT: 11-15 P_tails.cnt_skip / tail_generic used through
     tail_rc2 l.361 / tail_3788 l.668, and ACCT = P_infO_lib.acct_from_tailK, Let l.135; site acct_tailK_r2.v,       ).
   - Z6 : zstepD 6 = ZArmsGen.op_def_setdict .. (A6PO.v l.131; R4: dsl.c fa6ddf48 l.957-966 has the same behaviour).
   - LR_PSD : LibRepBud_r2.LR_PSD_stmt (    ,            ; site LibRepBud_r2 PROVED         ; 11-15 MPS of ZdBudLift). r1 (        ) carried BK6 / BKK6 at (fun _ => True); BKK6 does not hold there (zlib 1.4's deflateSetDictionary keeps dsk_blk only with dsk_rdi:       BlkConc.blk_keep_setdict), so r2 PROVES BK6 (BudKeepB.kb_op6) and BKK6 at BudKeepC.PSd (BlkKeepPs.kk_op6) here and lifts by ArmBud_r2.arm_stmtPxB_of PSd 6, as          's U_A06 r2 (        ).
   Not used by the arm 6 proof (so not carried): ZI l.116, WI l.117 (inflate), srep_def_map / srep_inf_map (only in the
   inline re-file, now inside deflateSetDictionary_siteO_r2).
   The r2 walks of the shared tails this arm runs through (target_run+0x2470 rc-2 tail, +0x3964 pre-tail) are proved in
   P_A06_head (og_t2470, og_t3964); the accounting tail itself (+0x3acc..+0x3b28) is row P_H1_ACCT's (R3.5). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A6_line.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure ArmKitP BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudKeepB BudKeepC BlkKeepPs.   (* kb_op6, PSd, kk_op6: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 acct_tailK_r2 want_def_site_stmtO_r2
     stage_consts_r2 stage_siteP_stmt_r2 deflateSetDictionary_siteO_r2 ArmBud_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require LibRepBud_r2.   (* LR_PSD_stmt: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A06.   (* LAST *)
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
(** ** Part 1: the machine pieces (formerly ApiArm2.P_A06_head)            *)
(* ===================================================================== *)
(*                     (api r2          PLAIN, pin            , lps         ): the machine pieces of ARM 6 (OP_DEF_SETDICT,
   def_setdict) INLINED in target_run on the r2 plain image.                 11-15 text                        (unit-d, plain
   tactic source in w2): the same steps with the r2 offsets, frame (Tr2/PSpFrame: V @SPF+520, op spill word @SPF+264, the
   statics pointer @SPF+256 = the last word of band A, the FNV prime @SPF+272) and registers (the statics pointer is reloaded
   into s8, not s6). Read off the r2 listing (             target_run; 31 + 4 + 14 instructions of the 73):
     +0xd50 sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_def                                            (op6_s0)
     +0xd60 bnez a0 ; [j +0x2470] ; mv s0,a0 ; ld a0,256(sp) ; ld a1,24(a0) ; bnez a1 ; [j +0x2470] ;
            add a0,sp,520 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes                                            (op6_s1)
     +0xd8c ld s8,256(sp) ; ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal deflateSetDictionary      (op6_s2)
     +0xda4 ld a4,96(s0) ; mv s0,a0 ; auipc+add a1 = fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note  (op6_s3)
     +0xdc4 snez s11,s0 ; j +0x3964                                                                           (op6_s4)
     +0x3964 li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc (the accounting tail, row P_H1_ACCT)          (og_t3964)
     +0x2470 the rc = 2 tail: digest fold with rc 2, last_rc := 2, s8/s5/s4 re-established, j +0x3b08          (og_t2470)
   (11-15: op6_s0..op6_s4 = A6PO_head.v l.40-166; og_t3964 = P_infO_lib.og_t3788's r2 twin (P_infO_lib.v l.188);
    og_t2470 = P_infO_lib.og_t26c0 (l.205) + P_tails.tail_rc2 (l.131) up to its counter entry: on r2 the two are one block.) *)

Definition P_D6_ENTRY : Z := (addr! (AddrP.f_target_run + 0xd50)).       (** = P_ARM_ENTRY 6 *)
Definition P_D6_RET_WD : Z := (addr! (AddrP.f_target_run + 0xd60)).      (** ra of the jal want_def *)
Definition P_D6_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xd8c)).   (** ra of the jal stage_bytes *)
Definition P_D6_RET_DSD : Z := (addr! (AddrP.f_target_run + 0xda4)).     (** ra of the jal deflateSetDictionary *)
Definition P_D6_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0xdc4)).    (** ra of the jal dsl_note *)
Definition P_D6_FMT : Z := AddrP.a_target_run_20.                         (** "def_setdict n=%lu rc=%d adler=%08lx\n" *)
Definition P_T2470 : Z := (addr! (AddrP.f_target_run + 0x2470)).         (** the rc = 2 tail (want_* NULL) *)
Definition P_T3964 : Z := (addr! (AddrP.f_target_run + 0x3964)).         (** li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j P_ACCT *)
Definition P_CNT_SKIP2 : Z := (addr! (AddrP.f_target_run + 0x3b08)).     (** the accounting tail's rc = 2 counter entry *)

Lemma P_D6_ENTRY_arm : P_D6_ENTRY = P_ARM_ENTRY 6.
Proof. vm_compute. reflexivity. Qed.

(** +0xd50: the op word saved at sp + 264 ; want_def(V, NULL) *)
Lemma op6_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI OPC K. unfold P_D6_ENTRY, P_D6_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xd60: back from want_def (a0 = the stream word): the two NULL tests (s, sc_dict), stage_bytes(V, sc_dict, 32768, K_RAW) *)
Lemma op6_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: +0x2470 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs))) ->
  (* sc_dict = NULL: +0x2470 *)
  (pv <> 0 -> sdict = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> sdict <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI ST SD KS0 KS1 KC.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STp].
  unfold P_D6_RET_WD, P_D6_RET_STAGE, P_T2470, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2470 *) zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* mv s0,a0 ; ld a0,256(sp) ; ld a1,24(a0) ; bnez a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec sdict 0) as [DZ|DNZ].
    + subst sdict. br_f B1. try clear B1. (* j +0x2470 *) zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,520 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.

(** +0xd8c: back from stage_bytes (n in a0): s8 := statics ; a1 := sc_dict ; s1 := n ; a2 := (int) n ; a0 := s ;
    jal deflateSetDictionary (r2: the statics pointer goes to s8, the loop's own s8 value; 11-15 used s6) *)
Lemma op6_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_DSD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                   (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_deflateSetDictionary) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR NR MI ST SD K.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STp].
  unfold P_D6_RET_STAGE, P_D6_RET_DSD, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* ld s8,256(sp) ; ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal deflateSetDictionary *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (n + 0) with n by lia. rewrite (swrap32_id n) by lia. exact K.
Qed.

(** +0xda4: back from deflateSetDictionary (rc in a0): a4 := s->adler ; s0 := rc ; dsl_note(V, fmt, n, rc, adler) *)
Lemma op6_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (n rc aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 aw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_D6_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc n (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_D6_FMT) n rc aw x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_DSD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 CAD K. unfold P_D6_RET_DSD, P_D6_RET_NOTE, P_D6_FMT in *.
  pose proof (rw_cells_bound _ _ _ _ CAD) as CB. cbn [cells_size csize] in CB.
  (* ld a4,96(s0) ; mv s0,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s0 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** +0xdc4: back from the note: snez s11,s0 ; j +0x3964 *)
Lemma op6_s4 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3964) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_D6_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_D6_RET_NOTE, P_T3964 in *.
  (* snez s11,s0 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x3964 *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** +0x3964: li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc (P_ACCT, the shared accounting tail) *)
Lemma og_t3964 : forall (Q : machine_state -> Prop) (SP op : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 op) (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T3964) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR MI OPC K. unfold P_T3964, P_ACCT in *.
  (* li s5,1 ; add s4,sp,712 ; ld s3,264(sp) ; j +0x3acc *)
  zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x2470: the rc = 2 tail (11-15: og_t26c0 + tail_rc2 up to cnt_skip):
      ld a0,680(sp) ; ld a1,264(sp) ; xor a0,a0,a1 ; li a1,2 ; ld a2,272(sp) ; mul a0,a0,a2 ; xori a0,a0,2 ; mul a0,a0,a2 ;
      sw a1,636(sp) ; sd a0,680(sp) ; ld s8,256(sp) ; li s5,1 ; add s4,sp,712 ; j +0x3b08
    V's last_rc (V + 116) and digest (V + 160) are written: [set_digest_rc v (acct_digest (mv_digest v) op 2) 2] *)
Lemma og_t2470 : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (op : Z) (k : pconst) (af rp : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + 520) v -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 op)] -> PCONSTS m SP k af rp ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 520) (set_digest_rc v (acct_digest (mv_digest v) op 2) 2) ->
     munch [(SP + 520 + 88, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19
                      (Z_to_bv 64 (SP + 712)) (Z_to_bv 64 1) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_CNT_SKIP2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_T2470) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR MI WF V OPC PC K. unfold P_T2470, P_CNT_SKIP2 in *.
  pose proof (wf_digest v WF) as R0. unfold zu64 in R0.
  pose proof (acct_digest_range (mv_digest v) op 2) as R2.
  pose proof (munch_refl [(SP + 520 + 88, SP + 520 + 120); (SP + 520 + 160, SP + 520 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF, P_FNV_PRIME, PDSL_STATICS in PC. destruct PC as [PC PCp].
  unfold P_FNV_PRIME, PDSL_STATICS in K.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| exact MU| exact WM| assumption].
  unfold set_digest_rc, acct_digest, P_FNV_PRIME. vat_close. rewrite ?Z_to_bv_mod64'.
  replace (Z.land (Z.lxor (mv_digest v) op * 1099511628211) 18446744073709551615)
    with ((Z.lxor (mv_digest v) op * 1099511628211) mod 18446744073709551616) in V.
  2: { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. }
  exact V.
Qed.

(* ===================================================================== *)
(** ** Part 2: small pure lemmas, RULING     (formerly ApiArm2.A6_loc)     *)
(* ===================================================================== *)
(*                     (api r2          PLAIN, lps         ): small PURE lemmas arm 6 needs that have no built r2 twin
   (RULING      proved here under their 11-15 names, each with its 11-15 source). Over the r2 vocabulary (Tr2/ArmStmtP,
   Tr2/PSpFrame) and the published r2 note site's copies of the note definitions (note_siteG_r2: vnote_d_r2). *)

(** 11-15 D17b/DP/Sp/P_arm_lib.v:76 *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/PA_fr_lib.v:105 *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v:111 *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DP/Sp/PA_hnO.v:67 *)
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

(** the arm 6 window on r2: V and the op spill word [SPF+264, SPF+272) (the r2 twin of 11-15 P_infO_lib.v:145 W17) *)
Definition W6 {rc : runConstT} (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_HN_OFF <= a < ac_sp F + P_PRIME_OFF).

(** 11-15 A6PO.v:68 presP_W17V, at the r2 op word: a munch of the op spill word keeps what [presP F (W6 F)] protects *)
Lemma presP_W6 {rc : runConstT} : forall F st L m m',
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch [(ac_sp F + 264, ac_sp F + 272)] m m' -> wmono psegs m m' ->
  presP F (W6 F) m m'.
Proof.
  intros F st L m m' HP AOK MU WM a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  unfold pclient, W6, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  cbn. split; [| exact I].
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5). lia.
  - unfold ralloc_static in NU. lia.
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:67-79 (udigits_aux_length, udecZ_length, sdecZ_length) *)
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

(** 11-15 D17b/DP/Sp/P_fr_mut2.v:54-74 (hexdigits_aux_length, hexw_length, bytes_ok_hexdigits_aux, bytes_ok_hexw) *)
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

(** 11-15 A6PO.v:199-214: the note's line, its length and its bytes *)
Definition sdict_lineO (n rcx adler : Z) : list Z :=
  s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ nl.
Lemma sdict_lineO_len : forall n rcx adler, 0 <= adler < 2^64 -> 1 <= zlength (sdict_lineO n rcx adler) <= 239.
Proof.
  intros n rcx adler HA. unfold sdict_lineO, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length n) as L1. pose proof (sdecZ_length rcx) as L2. pose proof (hexw_length 8 adler) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sdict_lineO_bytes : forall n rcx adler, Forall (fun ch => 0 <= ch < 256) (sdict_lineO n rcx adler).
Proof.
  intros. unfold sdict_lineO, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexw| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** 11-15 A6PO.v:163 *)
Lemma mod64_mod32_sO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof.
  intros x. assert (H64 : 2^64 <> 0) by (vm_compute; discriminate). assert (H32 : 2^32 <> 0) by (vm_compute; discriminate).
  rewrite (Z.div_mod x (2^64) H64) at 2.
  replace (2^64 * (x / 2^64)) with ((x / 2^64 * 2^32) * 2^32) by (change (2^64) with (2^32 * 2^32); ring).
  rewrite Z.add_comm, Z.mod_add by exact H32. reflexivity.
Qed.

(** 11-15 D17b/DslSpec/ArmGrowP.v:38 and :48 (ArmGrowP is not yet built on r2) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma hstore_mf0 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v:172 and :183, over the published note site's vnote_d_r2 (= PA_model.vnote_d, body word
    for word) *)
Lemma vnote_d_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

(* ===================================================================== *)
(** ** Part 3: the arm (Section Arm6r2) and the closing theorem            *)
(* ===================================================================== *)

(** the W6 window inside the arm's own write set (the r2 twin of 11-15 P_infO_lib.W17_arm) *)
Lemma W6_arm {rc : runConstT} : forall F a, W6 F a -> winArmP F a.
Proof.
  intros F a [X|X]; unfold winArmP, winVP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia.
Qed.

(** the four pscratch bands across a [presP F (W6 F)], the op word handed in as a word cell (the r2 twin of 11-15
    P_infO_lib.pscratch_W17, P_infO_lib.v:288) *)
Lemma pscratch_W6 {rc : runConstT} : forall F m m' scr hl loc w,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 280) [CB 240 hl] ->
  rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] -> presP F (W6 F) m m' -> rw_cells psegs m' (ac_sp F + 264) [C8 w] ->
  pscratch F m'.
Proof.
  intros F m m' scr hl loc w AOK S0 S1 S2 PR OW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split]].
  - exists scr. eapply (rw_cells_presP_keepO F (W6 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W6, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
  - exists (le8 w). eapply rw_cells_recast; [exact OW| split; [exact (length_le8 w)| exact I]| reflexivity| reflexivity].
  - exists hl. eapply (rw_cells_presP_keepO F (W6 F) m m'); [exact S1| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W6, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (W6 F) m m'); [exact S2| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W6, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF in X. cbn in Ha. lia.
Qed.

Section Arm6r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis TW : towrite_stmt.
  Hypothesis WD : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis DSD : deflateSetDictionary_siteO_r2_stmt librep hp.
  Hypothesis NOTE : note_siteG_r2_stmt.
  Hypothesis CNT_SKIP : cnt_skip_r2_stmt.
  Hypothesis TAIL_GEN : tail_generic_r2_stmt.
  Hypothesis ACCT : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict raw_malloc raw_free ps_so set_so_ps.

  Theorem dsetdict_r2 : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn & SB1) & (hl & SB2) & (loc & SB3)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SB1, SB2, SB3.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 6%N d) with (zstepD 6%N d).
    rewrite Z6. unfold ZArmsGen.op_def_setdict.
    unfold arm_regsP. rewrite <- P_D6_ENTRY_arm. unfold wz in *.
    (* the op spill word [SPF+264, SPF+272) as one word cell *)
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn [] SB1) as SBw. cbn [zcells zjunks app] in SBw.
    set (w264 := zjunk _) in SBw.
    (* ==== +0xd50: the op word saved ; want_def(V, NULL) ==== *)
    apply implM_prefix'. eapply (op6_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact SBw|].
    intros m1 OPC1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { destruct BAND as (af0 & rp0 & PB0 & PP0). exists af0, rp0. split.
      - eapply rw_cells_transport; [exact PB0| exact MU1| exact WM1| unfold P_BAND_OFF; rewrite const_cells_size; cbn; lia].
      - eapply rw_cells_transport; [exact PP0| exact MU1| exact WM1| unfold P_PRIME_OFF; cbn; lia]. }
    assert (MC1 : MemInvP librep hp F d st m1).
    { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    destruct MC1 as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_def (hn = NULL) ==== *)
    eapply implMD_bind.
    { eapply (WD F d st m1 c1 LA1 LBL1 errv1 0);
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1
              | exact CFG1| exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI
              | (unfold ZD_TICKS_P_r2; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_D6_RET_WD) by (unfold P_D6_RET_WD; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* the window from the entry *)
    assert (PR01 : presP F (W6 F) m m1) by (eapply (presP_W6 F st (LA ++ LBL) m m1); [exact HP| exact AOK| exact MU1| exact WM1]).
    assert (PR02 : presP F (W6 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_mono; [| exact PR2].
      intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    (* the op word at m2 *)
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 6))]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F 0) m1 m2); [exact OPC1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    (* the constant band and the sc_dict cell *)
    pose proof BAND2 as (af2 & rp2 & PC2').
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== +0xd60: the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply implM_prefix'.
    eapply (op6_s1 _ (ac_sp F) pv (A3 + 16) (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact PC2'| exact SD24| | |].
    - (* ===== want_def gave NULL: SKIP (+0x2470, then the rc-2 counter +0x3b08) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      pose proof (pscratch_W6 F m m2 scr hl loc _ AOK SB0 SB2 SB3 PR02 OPC2) as PSCR2.
      assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_mono; [exact (W6_arm F)| exact PR02]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (ACCT LR_FRAME LR_VM F 6%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PRA2 DI2 AF2)
        as (WFC2 & V2'' & MEMI2' & SP0 & SPB & PRM2 & TK).
      eapply (og_t2470 _ (ac_sp F) c2 6 (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| lia| exact MEMI2'| exact WFC2| exact V2''| exact OPC2| exact PC2'|].
      intros m' y10 y11 y12 Vm' MUm' WMm' MIm'.
      eapply (CNT_SKIP _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m' 6); [exact Vm'| | exact WMm'| exact MIm'| eapply TK; exact FRM2].
      unfold tail_fp, P_V_OFF. exact MUm'.
    - (* sc_dict = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* ===== the stream at pv: stage, deflateSetDictionary, the note ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      (* ==== d <- stage SC_DICT K_RAW (the stage site, sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (STAGE F d2 st2 m2 c2 (ac_sp F) (A3 + 16) 2%nat K_RAW FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24
          | clear - Y1 Y4 AH; lia | left; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBOK & IBY & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P_D6_RET_STAGE) by (unfold P_D6_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; zlen; lia).
      unfold STAGE_DEPTHP in MU3.
      (* the op word and the statics cell at m3 *)
      assert (OPC3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 6))]).
      { eapply (rw_cells_presP_keepO F (winVP F) m2 m3); [exact OPC2| exact PR23| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (SDm3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof BAND3 as (af3 & rp3 & PC3').
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      (* ---- the model: deflateSetDictionary (Api14) is pure; then hstore ---- *)
      lazymatch goal with |- context [Api14.deflateSetDictionary14_m ?a ?b ?cc] =>
        destruct (Api14.deflateSetDictionary14_m a b cc) as [ds' zr] eqn:ER end.
      cbv beta iota.
      apply implMD_modify_bind.
      set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}) in *.
      set (d5 := sd_h d3 (set_nthN slot (d_h d3) e')) in *.
      (* ==== +0xd8c: s8 := statics ; jal deflateSetDictionary(s, sc_dict, n) ==== *)
      apply implM_prefix'.
      eapply (op6_s2 _ (ac_sp F) pv (A3 + 16) nst (ac_k F) af3 rp3 m3 FR2 fc2);
        [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact NR| exact MEMI3| exact PC3'| exact SDm3|].
      rewrite <- PWSL3.
      eapply evt_cut.
      { eapply (DSD F d3 st2 m3 c3 slot hnv z ds (A3 + 16) inb);
          [ exact AOK | exact MC3 | exact DI3 | exact SLT | exact NTH3 | exact SDm3 | exact IBY | exact IBOK | exact ILEN
          | unfold P_D6_RET_DSD; vm_compute; reflexivity
          | exact FRM2 ]. }
      intros ms4 PO4. rewrite ER in PO4. cbn beta iota in PO4.
      destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m4 & -> & FRM4 & RCR & MC5 & PR34U & ADL & ADR).
      set (rcv := zr_rc zr) in *.
      assert (DI5 : dinv d5) by (subst d5 e'; apply hstore_dinv; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
      assert (MF05 : mf 6 d d5).
      { replace 6 with (6 + 0 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| subst d5; eapply hstore_mf0; exact MF23| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      (* ==== +0xda4: a4 := s->adler ; s0 := rc ; dsl_note(V, fmt, n, rc, adler) ==== *)
      rewrite (ret_pc_even P_D6_RET_DSD) by (unfold P_D6_RET_DSD; cbn; lia).
      eapply (op6_s3 _ (ac_sp F) (nthN slot (pws c3) 0) (Z_to_bv 64 nst) (Z_to_bv 64 rcv) (Z_to_bv 64 (zs_adler (zr_strm zr))) m4 FR4 fc4);
        [rewrite PWSL3; clear - PVP; lia| exact ADL|].
      apply evt_done.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m4 c3 ZF_def_setdict_n _
                  [PA_lu nst; PA_i rcv; PA_lu (zs_adler (zr_strm zr))] AddrP.a_target_run_20 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply A6_line.zline_def_setdict; [exact NRU| exact RCR| exact ADR]
          | vm_compute; reflexivity
          | apply sdict_lineO_len; exact ADR
          | apply sdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB5; lia
          | exact FRM4 ].
        split; [split; [exact NRU| apply unsigned_lit; exact NRU]|].
        split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [exact ADR| apply unsigned_lit; exact ADR]| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      pose (l1 := sdict_lineO nst rcv (zs_adler (zr_strm zr))).
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply sdict_lineO_len; exact ADR).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]).
      assert (MF06 : mf 7 d (vnote_d_r2 true l1 d5)).
      { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d5) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      rewrite (ret_pc_even P_D6_RET_NOTE) by (unfold P_D6_RET_NOTE; cbn; lia).
      (* the op word at m6 *)
      assert (OPC6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 6))]).
      { eapply (rw_cells_presP_keepO F (winVP F) m3 m6); [exact OPC3| eapply presP_trans; [exact PR34U| exact PR6]| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      (* the window: W6 from m to m6 *)
      assert (PR06 : presP F (W6 F) m m6).
      { eapply presP_trans; [exact PR02|].
        eapply presP_mono; [| eapply presP_trans; [exact PR23| eapply presP_trans; [exact PR34U| exact PR6]]].
        intros a X; left; exact X. }
      pose proof (pscratch_W6 F m m6 scr hl loc _ AOK SB0 SB2 SB3 PR06 OPC6) as PSCR6.
      assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_mono; [exact (W6_arm F)| exact PR06]).
      assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      (* ==== ret (rc_okZ rc), the accounting; +0xdc4 snez s11,s0 ; j +0x3964 ; the shared tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (ACCT LR_FRAME LR_VM F 6%N d d6 m m6 st6 c6 (rc_okZ rcv) AOK NOK NLE NSK RCB MC6 PSCR6 PRA6 DI6 AF6)
        as (WFC6 & V6' & MEMI6' & SP0 & SPB & PRM6 & TK).
      eapply (op6_s4 _ rcv m6 FR6 fc6); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      eapply (og_t3964 _ (ac_sp F) 6 m6 FR6 fc6); [lia| lia| lia| exact MEMI6'| exact OPC6|].
      eapply (TAIL_GEN _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR6 fc6 WFC6 m6 6 (rc_okZ rcv)); [lia| exact RCB| exact V6'| exact PRM6| exact MEMI6'|].
      eapply TK. exact FRM6.
  Qed.

  (** op 6's step at the instance, through Z6 *)
  Lemma zstep6_all : zstepD 6%N = ZArmsGen.z_stepD_all raw_malloc raw_free ps_so set_so_ps 6%N.
  Proof. rewrite Z6. reflexivity. Qed.

  (** BK6 (   's BK<k>, now proved here): the budget keep at 6 with no stream fact, from       BudKeepB.kb_op6 (as
      D17b/DslSpec/BudConc.bud_keep_df proves it at the instance);          's U_A06 r2 text, plain names *)
  Lemma BK6 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 6%N.
  Proof.
    intros d s B HB _ _ BD. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    unfold dtD_step, zlib_targetDP, zlib_targetD, z_stepD. rewrite zstep6_all.
    exact (BudKeepB.kb_op6 raw_malloc raw_free ps_so set_so_ps B H0 d s BD).
  Qed.

  (** BKK6 at the stream facts: from       BlkKeepPs.kk_op6 (as D17b/DslSpec/BlkConc.blk_keep_setdict proves it at the
      instance): zlib 1.4's deflateSetDictionary keeps dsk_blk only for a stream with dsk_rdi *)
  Lemma BKK6 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 6%N.
  Proof.
    intros d s B HB DI PS BD KD.
    unfold dtD_step, zlib_targetDP, zlib_targetD, z_stepD. rewrite zstep6_all.
    apply (BlkKeepPs.kk_op6 raw_malloc raw_free ps_so set_so_ps B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.

  (**       the librep field that gives PSd from the memory invariant (site LibRepBud_r2, PROVED e90ebb08) *)
  Hypothesis LR_PSD : LibRepBud_r2.LR_PSD_stmt librep hp.

  (** THE ROW: the x form, then the budget lift at the stream facts (ArmBud_r2.arm_stmtPxB_of BudKeepC.PSd,     /     ) *)
  Theorem P_A06_proof_lemma : P_A06_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A06_stmt.
    apply (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 6%N).
    - exact LR_PSD.
    - exact (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6%N dsetdict_r2).
    - intros d s B HB DI _ BD. exact (BK6 d s B HB DI I BD).
    - exact BKK6.
  Qed.
End Arm6r2.
