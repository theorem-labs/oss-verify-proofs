(*                      (api r2          UBSAN, pin                     , lps         ): THE PROOF of row U_A06 = ARM 6
   (OP_DEF_SETDICT) of the r2 UBSan target_run: U_A06_stmt (D17b/DU/Tr2/Seg/U_A06.v,           ) over the FREE
   zstepD / zkill_* / zser_* / librep / hp.
   ROUTE: the 11-15 plain proof w2 D17b/DP/Sp/A6PO.v (dsetdict_O, l.266-670), the same steps with the r2 UBSan offsets, frame and
   registers (        UBSan section: in r2 UBSan dsl_step is inlined, so the plain shape is ported). The machine pieces are
   in this file (u6_s0 .. u6_s4, the twins of 11-15 A6PO_head.op6_s0 .. op6_s4; ONE self-contained file, no import of a
   seat-local root). The library calls are the published R3 sites
   (their DU twins,    ): want_def, stage_bytes, deflateSetDictionary (with the re-file of the slot), dsl_note, and the
   accounting tail; the budget lift is the shared DU ArmBud_r2 (   ).
   SECTION HYPOTHESES (R1,              s.2; each with its 11-15 source, A6PO.v unless said):
     LR_FRAME, LR_VM : the arm_machP fields lr_frame / lr_vm (   ; A6PO.v:133-134 Let LR_FRAME / LR_VM from the srep laws l.99-109);
     TW : towrite_stmt (A6PO.v:115;    );
     want_def_site_stmtO_r2 : sites/du/want_def_site_stmtO_r2.v (A6PO.v:130 WD : A_wantdefO_stmt.want_def_site_stmtO);
     stage_siteP_stmt_r2 : sites/du/stage_siteP_stmt_r2.v (A6PO.v:128 STAGE : A_stageO.stage_siteP_stmt);
     deflateSetDictionary_siteO_r2 : sites/du/deflateSetDictionary_siteO_r2.v (A6PO.v:129 ZD2, :120 SREP_DEF_ADLER_P,
       :126 SREP_DEF_RDI_P and the LibRepP re-file l.411-608, by R7 one site over the free librep);
     note_siteG_r2 : sites/du/note_siteG_r2.v (A6PO.v:616 note_siteG);
     acct_post_generic_r2 : sites/du/acct_post_r2.v (A6PO.v:135 ACCT := P_infO_lib.acct_from_tailK and P_tails, R3.5);
     Z6 : zstepD 6 = ZArmsGen.op_def_setdict .. (A6PO.v:131; R4: dsl.c fa6ddf48 l.957-967 has the same behaviour);
     LR_PSD : sites/du/LibRepBud_r2.v LR_PSD_stmt (    's field; 11-15 D17b/DU/Zd/ZdBudLiftU.v MPS_U).
   r2 (      , the     's        word: the budget modules are built in      ): BK6 / BKK6 are no longer hypotheses. BK6 (at
   True) is PROVED here from Z6 and       BudKeepB.kb_op6; BKK6 is PROVED at BudKeepC.PSd from Z6 and BlkKeepPs.kk_op6 (zlib
   1.4's deflateSetDictionary keeps dsk_blk only with dsk_rdi: BlkConc.v's header and blk_keep_setdict), so the row lifts by
   ArmBud_r2.arm_stmtPxB_of PSd with LR_PSD, as arms 4 and 10 (    ); the r1 text (        ) had BKK6 at True, which the
   composition could not discharge.
   Local lemmas (   ), each with its 11-15                         (P_arm_lib.v:76), presP_trans / presP_mono
   (P_fr_lib.v:336, :345), hstore_dinv / hstore_mf0 (D17b/DslSpec/ArmGrowP.v:38, :48), vnote_d_mf / vnote_d_dinv over the note
   site's vnote_d_r2 (PA_model.v:172, :183), the renderer length lemmas (U_fr_note.v:98-111, P_dpushO.v:117-133), the line
   lemmas (A6PO.v:199-213); and three of my own over the vocabulary (rw_cells_presP_out, pscratch_presP_V, winVP_winArmP). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepB BudKeepC BlkKeepPs.   (* kb_op6, PSd, kk_op6: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A6_line.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A06.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2
     deflateSetDictionary_siteO_r2 note_siteG_r2 acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require LibRepBud_r2.   (* LR_PSD_stmt: qualified only *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** The machine pieces of arm 6 (were src/U_A06_head.v; see its header text below) *)
(* ===================================================================== *)
(*                      (api r2          UBSAN, pin                     , lps         ): the machine pieces of ARM 6
   (OP_DEF_SETDICT) INLINED in the r2 UBSan target_run (entry P_ARM_ENTRY 6 = target_run+0x1304, exit to the shared
   accounting tail P_ACCT = target_run+0x2944).                 11-15 plain                        (op6_s0 .. op6_s4):
   the same steps with the r2 UBSan offsets, frame (D17b/DU/Tr2/PSpFrame: V @504, statics word @SPF+136, FNV basis word
   @SPF+224) and register roles (s8 = statics at entry, the op word stays in s5: no op spill store). r2 UBSan listing
   (             ubsan target_run, symbol plus offset):
     +0x1304 add a0,sp,504 ; li a1,0 ; jal want_def                                                        (u6_s0)
     +0x1310 li s10,2 ; bnez a0 ; [+0x1318 j +0x2944] ; ld a1,24(s8) ; bnez a1 ; [+0x1324 j +0x2944] ;
             mv s0,a0 ; add a0,sp,504 ; lui a2,0x8 ; li a3,1 ; jal stage_bytes                              (u6_s1)
     +0x133c ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal deflateSetDictionary                  (u6_s2)
     +0x1350 and a1,s0,7 ; beqz a1 ; [+0x1358 j +0x2c80 = unimp, the UBSan alignment trap] ;
             mv s2,a0 ; ld a4,96(s0) ; auipc+add a1 = fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note (u6_s3)
     +0x137c snez s10,s2 ; ld s8,136(sp) ; j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ;
             ld s3,224(sp) ; j +0x2944                                                                     (u6_s4)
   Differences from 11-15 plain: no op-word store at entry (the op stays in s5); rc goes to s10 (11-15: s11); the UBSan
   alignment check of s before the s->adler load (11-15 UBSan A6_head.t6_s3 had the same check, premise pv mod 8 = 0);
   the shared re-load block +0x1380 / +0x18a8 restores s3 s4 s6 s7 s8 s11 of the loop register file before the tail. *)
Definition U6_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1304)).       (** = P_ARM_ENTRY 6 *)
Definition U6_RET_WD : Z := (addr! (AddrU.f_target_run + 0x1310)).      (** ra of the jal want_def *)
Definition U6_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0x133c)).   (** ra of the jal stage_bytes *)
Definition U6_RET_DSD : Z := (addr! (AddrU.f_target_run + 0x1350)).     (** ra of the jal deflateSetDictionary *)
Definition U6_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x137c)).    (** ra of the jal dsl_note *)
Definition U6_FMT : Z := AddrU.a_target_run_39.                          (** "def_setdict n=%lu rc=%d adler=%08lx\n" *)

Lemma U6_ENTRY_arm : U6_ENTRY = P_ARM_ENTRY 6.
Proof. vm_compute. reflexivity. Qed.

(** +0x1304: want_def(V, NULL) *)
Lemma u6_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U6_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_want_def) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U6_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U6_ENTRY, U6_RET_WD in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep.
  exact K.
Qed.

(** +0x1310: back from want_def (a0 = the stream word): s10 := 2 ; the two NULL tests (s, sc_dict) ;
    stage_bytes(V, sc_dict, 32768, K_RAW) *)
Lemma u6_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= sdict < 2^64 ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: the accounting tail with s10 = DSL_SKIP *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* sc_dict = NULL: the accounting tail with s10 = DSL_SKIP *)
  (pv <> 0 -> sdict = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> sdict <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U6_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sdict)
                      (Z_to_bv 64 32768) (Z_to_bv 64 1) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2)
                      x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U6_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR SD KS0 KS1 KC.
  change (PDSL_STATICS + 24) with AddrU.d_sc_dict in SD.
  unfold U6_RET_WD, U6_RET_STAGE, P_ACCT, PDSL_STATICS in *.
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

(** +0x133c: back from stage_bytes (n in a0): a1 := sc_dict ; s1 := n ; a2 := (int) n ; a0 := s ; jal deflateSetDictionary *)
Lemma u6_s2 : forall (Q : machine_state -> Prop) (SP pv sdict n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 -> 0 <= sdict < 2^64 -> 0 <= n <= 32768 ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U6_RET_DSD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) (Z_to_bv 64 sdict)
                   (Z_to_bv 64 n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_deflateSetDictionary) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U6_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR SDR NR SD K.
  change (PDSL_STATICS + 24) with AddrU.d_sc_dict in SD.
  unfold U6_RET_STAGE, U6_RET_DSD, PDSL_STATICS in *.
  (* ld a1,24(s8) ; mv s1,a0 ; sext.w a2,a0 ; mv a0,s0 ; jal deflateSetDictionary *)
  zstep. zstep. zstep. zstep. zstep.
  first [ exact K
        | (rewrite (swrap32_id n) by lia; exact K)
        | (replace (n + 0) with n by lia; rewrite (swrap32_id n) by lia; exact K)
        | (replace (0 + n) with n by lia; rewrite (swrap32_id n) by lia; exact K) ].
Qed.

(** +0x1350: back from deflateSetDictionary (rc in a0): the UBSan alignment check of s (s mod 8 = 0: not taken) ;
    s2 := rc ; a4 := s->adler ; dsl_note(V, fmt, n, rc, adler) *)
Lemma u6_s3 : forall (Q : machine_state -> Prop) (SP pv : Z) (n rc aw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv -> pv mod 8 = 0 -> rw_cells psegs m (pv + 96) [C8 aw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U6_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U6_FMT) n rc aw x15 x16 x17
                   rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U6_RET_DSD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 P8 CAD K. unfold U6_RET_DSD, U6_RET_NOTE, U6_FMT in *.
  pose proof (rw_cells_bound _ _ _ _ CAD) as CB. cbn [cells_size csize] in CB.
  assert (PV64 : pv < 2^64) by lia.
  (* and a1,s0,7 ; beqz a1 *)
  zstep. zstep. rewrite (land7_mod8 pv) by lia.
  first [ (br_t B0; try clear B0) | (zstep; br_t B0; try clear B0) ].
  (* mv s2,a0 ; ld a4,96(s0) ; auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** [snez] of a 32-bit rc, in the two forms the stepper leaves (11-15 A6PO_head.op6_s4's side proof, split out) *)
Lemma snez_mod64 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz RC. destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
  change 18446744073709551616 with (2 ^ 64).
  assert (0 < rcz mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcz 0).
    - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.
Lemma snez_land64 : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? Z.land rcz 18446744073709551615) = (if rcz =? 0 then 0 else 1).
Proof.
  intros rcz RC. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. apply snez_mod64. exact RC.
Qed.

(** +0x137c: back from the note: s10 := (rc != 0) ; the shared re-load block (+0x1380, +0x18a8): s8 := statics (SPF+136),
    s11 := 1, s6 := &V.h[0], s7 := 255, s4 := 8, s3 := FNV basis (SPF+224) ; j +0x2944 *)
Lemma u6_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255)
                   (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U6_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC ST K. unfold U6_RET_NOTE, P_ACCT, P_VH_OFF in *.
  unfold PCONSTS, const_cells, const_cellsB, const_cellsC, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in ST.
  destruct ST as (STc & STa & STb).
  (* snez s10,s2 ; ld s8,136(sp) ; j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 *)
  do 9 zstep.
  first [ rewrite (snez_mod64 rcz RC) | rewrite (snez_land64 rcz RC) ]. exact K.
Qed.


#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** Small pure lemmas (   )                                           *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/A6PO.v:163) *)
Lemma mod64_mod32_sO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** (11-15 D17b/DU/Sp/U_fr_note.v:98-111) *)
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

(** (11-15 D17b/DP/Sp/P_dpushO.v:117-133) *)
Lemma hexdigits_aux_lengthO : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma bytes_ok_hexdigits_auxO : forall f v acc, KitFacts.bytes_ok acc -> KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hexw_lengthO : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_lengthO 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexwO : forall w v, KitFacts.bytes_ok (DslZlib.hexw w v).
Proof.
  intros w v. unfold DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_auxO; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

(** the note's line (11-15 D17b/DP/Sp/A6PO.v:199-213) *)
Definition sdict_lineO (n rcx adler : Z) : list Z :=
  s"def_setdict n=" ++ udecZ n ++ s" rc=" ++ sdecZ rcx ++ s" adler=" ++ DslZlib.hex8 adler ++ nl.
Lemma sdict_lineO_len : forall n rcx adler, 1 <= zlength (sdict_lineO n rcx adler) <= 239.
Proof.
  intros n rcx adler. unfold sdict_lineO, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (udecZ_length n) as L1. pose proof (sdecZ_length rcx) as L2. pose proof (hexw_lengthO 8 adler ltac:(lia)) as L3.
  cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (udecZ n). generalize dependent (sdecZ rcx). generalize dependent (DslZlib.hexw 8 adler). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sdict_lineO_bytes : forall n rcx adler, Forall (fun ch => 0 <= ch < 256) (sdict_lineO n rcx adler).
Proof.
  intros. unfold sdict_lineO, nl, DslZlib.hex8.
  repeat first [apply bytes_ok_hexwO| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** hstore's dinv / frame halves (11-15 D17b/DslSpec/ArmGrowP.v:38, :48) *)
Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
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

(** the note site's D-state is 1-graded and keeps dinv (11-15 D17b/DP/Sp/PA_model.v:172, :183, over vnote_d_r2, the same body) *)
Lemma vnote_d_mf : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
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

Section U_A06_proof.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the arm_machP fields lr_frame and lr_vm (D17b/DU/Tr2/ArmStmtP.v arm_machP), over the free librep *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  Hypothesis deflateSetDictionary_siteO_r2 : deflateSetDictionary_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis Z6 : zstepD 6%N = ZArmsGen.op_def_setdict raw_malloc raw_free ps_so set_so_ps.
  (** r2 (      ): the budget lift's stream-fact premise (    's form, as arms 4 and 10): zlib 1.4's deflateSetDictionary
      keeps dsk_blk only for a stream with dsk_rdi, so op 6's blk_keep holds at BudKeepC.PSd only (     
      D17b/DslSpec/BlkKeepPs.kk_op6, BlkConc.blk_keep_setdict); its budget keep needs no stream fact (BudKeepB.kb_op6).
      LR_PSD = the DU librep theme field of sites/du/LibRepBud_r2.v (PROVED,           3aa3cdd4; 11-15 ZdBudLiftU.MPS_U) *)
  Hypothesis LR_PSD : LibRepBud_r2.LR_PSD_stmt librep hp.

  (** (11-15 D17b/DP/Sp/P_arm_lib.v:76) a D-bind in continuation-passing form *)
  Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

  (** (11-15 D17b/DP/Sp/P_fr_lib.v:336, :345, over D17b/DU/Tr2/ArmStmtP) *)
  Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
  Proof.
    intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
  Qed.
  Lemma presP_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW H a Ha HC. apply H; [exact Ha|]. destruct HC as [[H1 H2]|HC]; [left| right; exact HC].
    split; [exact H1|]. intros X. apply H2. apply HW. exact X.
  Qed.

  (** the empty frame (the call sp is ac_sp F itself): 11-15 P_infO_lib.rw_cells_nil17 / A_keepO.rw_cells_nilK, word for word *)
  Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
  Proof.
    intros m A HA. split.
    - split; [exact I| apply bytes_at_nil; Lia.lia].
    - split; [Lia.lia| split; [cbn; Lia.lia| intros i Hi; cbn in Hi; Lia.lia]].
  Qed.

  (** V lies inside the arm window *)
  Lemma winVP_winArmP : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right. right. right. lia. Qed.
  Lemma hnWin0_winVP : forall F a, hnWinO_r2 F 0 a -> winVP F a.
  Proof. intros F a [H|[H _]]; [exact H| congruence]. Qed.

  (** cells at / above SPF outside the window ride across a presP (the cell transport inside 11-15 P_fr_lib.v:404-411) *)
  Lemma rw_cells_presP_out : forall F (W : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F W m m' -> ac_sp F <= A ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegs m' A cs.
  Proof.
    intros F W m m' A cs RC PR LoA NW.
    pose proof (rw_cells_bound _ _ _ _ RC) as (B0' & B1').
    destruct RC as [[Hwf HB] HW0]. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.

  (** the arm's scratch bands are outside V: they ride across a presP with V's window *)
  Lemma pscratch_presP_V : forall F m m', pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' ((s1' & P1) & (s2' & P2) & (s3' & P3) & (s4' & P4) & (s5' & P5)) PR.
    unfold pscratch. unfold P_S_OFF, P_LOCALS_OFF in *.
    assert (NV : forall A n, A + n <= ac_sp F + 504 \/ ac_sp F + 1152 <= A ->
                   forall a, A <= a < A + n -> ~ winVP F a).
    { intros A n Hn a Ha Wa. unfold winVP, P_V_OFF in Wa. lia. }
    split; [exists s1'; eapply rw_cells_presP_out; [exact P1| exact PR| lia| apply NV; cbn [cells_size csize]; lia]|].
    split; [exists s2'; eapply rw_cells_presP_out; [exact P2| exact PR| lia| apply NV; cbn [cells_size csize]; lia]|].
    split; [exists s3'; eapply rw_cells_presP_out; [exact P3| exact PR| lia| apply NV; cbn [cells_size csize]; lia]|].
    split; [exists s4'; eapply rw_cells_presP_out; [exact P4| exact PR| lia| apply NV; cbn [cells_size csize]; lia]|].
    exists s5'; eapply rw_cells_presP_out; [exact P5| exact PR| lia| apply NV; cbn [cells_size csize]; lia].
  Qed.

  Theorem u6_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 6%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 6%N d) with (zstepD 6%N d).
    rewrite Z6. unfold ZArmsGen.op_def_setdict.
    unfold arm_regsP. rewrite <- U6_ENTRY_arm. unfold wz in *.
    (* ==== target_run+0x1304: want_def(V, NULL) ==== *)
    apply implM_prefix. eapply (u6_s0 _ (ac_sp F) m FR fc); [lia| lia|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (want_def_site_stmtO_r2 F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI
              | (unfold ZD_TICKS_P_r2; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U6_RET_WD) by (unfold U6_RET_WD; cbn; lia).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presP F (winVP F) m m2) by (eapply presP_mono; [exact (hnWin0_winVP F)| exact PR2]).
    (* the sc_dict cell of the statics (scratch_ok at m2) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== target_run+0x1310: s10 := 2 ; the NULL tests ; stage_bytes(V, sc_dict, 32768, K_RAW) ==== *)
    apply implM_prefix.
    eapply (u6_s1 _ (ac_sp F) pv (A3 + 16) m2 FR2 fc2); [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact SD24| | |].
    - (* ===== want_def gave NULL: DSL_SKIP, the accounting tail ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear -X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 6%N d d2 m m2 st2 c2 DSL_SKIP).
      unfold acct_pre.
      split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [unfold DSL_SKIP; lia|].
      split; [cbn; lia|]. split; [exact MC2|]. split; [exact (pscratch_presP_V F m m2 PSCR PR02)|].
      split; [eapply presP_mono; [exact (winVP_winArmP F)| exact PR02]|]. split; [exact DI2|].
      split; [eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FRM2].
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
      { eapply (stage_siteP_stmt_r2 F d2 st2 m2 c2 (ac_sp F) (A3 + 16) 2%nat K_RAW FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 2) with (PDSL_STATICS + 24) by lia; exact SD24
          | clear - Y1 Y4 AH; lia | left; reflexivity | unfold STAGE_DEPTHP; clear - ALO; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even U6_RET_STAGE) by (unfold U6_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 2)) with 32768 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 32768) by (subst nst; pose proof (zlength_nonneg' inb); zlen; lia).
      unfold STAGE_DEPTHP in MU3.
      (* the sc_dict cell at m3 (stage writes V's two words, the buffer and below SPF) *)
      assert (SDm3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3|]. unfold P_V_OFF, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      (* ==== the model: deflateSetDictionary (Api14) is pure; then hstore ==== *)
      lazymatch goal with |- context [Api14.deflateSetDictionary14_m ?a ?b ?cc] =>
        destruct (Api14.deflateSetDictionary14_m a b cc) as [ds' zr] eqn:ER end.
      (* ==== target_run+0x133c: a1 := sc_dict ; s1 := n ; jal deflateSetDictionary(s, sc_dict, n) ==== *)
      apply implM_prefix.
      eapply (u6_s2 _ (ac_sp F) pv (A3 + 16) nst m3 FR2 fc2); [exact PVR| clear - Y1 Y4 AH; lia| exact NR| exact SDm3|].
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      rewrite <- PWSL3.
      eapply evt_cut.
      { eapply (deflateSetDictionary_siteO_r2 F d3 st2 m3 c3 slot hnv z ds (A3 + 16) inb);
          [ exact AOK | exact MC3 | exact DI3 | exact SLT | exact NTH3 | exact SDm3 | exact DICTB3 | exact IBY | fold nst; lia
          | unfold U6_RET_DSD; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM2 ]. }
      intros ms4 PO4. rewrite ER in PO4. cbv beta iota in PO4.
      destruct PO4 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR4 & fc4 & m4 & -> & FRM4 & RCR & MC5 & PR34 & ADL & ADR & PV8).
      set (rcv := zr_rc zr) in *.
      apply evt_done. cbv beta iota.
      unfold ZArmsGen.hstore. apply implMD_modify_bind.
      set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |}) in *.
      set (d5 := sd_h d3 (set_nthN slot (d_h d3) e')) in *.
      assert (MF05 : mf 6 d d5).   (* want_def's site moves the frame by mf 6, the stage by mf 0, the re-file by mf 0 *)
      { replace 6 with (6 + 0 + 0) by reflexivity.
        eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| subst d5; eapply hstore_mf0; exact MF23| lia| lia]. }
      assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      assert (OB5 : d_out_bytes d5 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      assert (DI5 : dinv d5) by (subst d5 e'; apply hstore_dinv; [exact DI3| reflexivity| unfold K_DEF; lia| exact HNR]).
      (* ==== target_run+0x1350: the alignment check ; a4 := s->adler ; dsl_note(V, fmt, n, rc, adler) ==== *)
      rewrite (ret_pc_even U6_RET_DSD) by (unfold U6_RET_DSD; cbn; lia).
      apply implM_prefix.
      eapply (u6_s3 _ (ac_sp F) (nthN slot (pws c3) 0) (Z_to_bv 64 nst) (Z_to_bv 64 rcv) (Z_to_bv 64 (zs_adler (zr_strm zr))) m4 FR4 fc4);
        [rewrite PWSL3; clear - PVP; lia| exact PV8| exact ADL|].
      apply evt_done.
      assert (NRU : 0 <= nst < 2^64) by lia.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5 st2 m4 c3 ZF_def_setdict_n _
                  [PA_lu nst; PA_i rcv; PA_lu (zs_adler (zr_strm zr))] U6_FMT [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply A6_line.zline_def_setdict; [exact NRU| exact RCR| exact ADR]
          | vm_compute; reflexivity
          | apply sdict_lineO_len
          | apply sdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB5; lia
          | exact FRM4 ].
        split; [split; [exact NRU| apply unsigned_lit; exact NRU]|].
        split; [split; [exact RCR| rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [exact ADR| apply unsigned_lit; exact ADR]| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"def_setdict n=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply sdict_lineO_len).
      assert (DI6 : dinv (vnote_d_r2 true l1 d5)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB5; lia| exact DI5]).
      assert (MF06 : mf 7 d (vnote_d_r2 true l1 d5)).
      { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF05| apply vnote_d_mf; [clear - LL1; lia| exact PC5]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d5) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      rewrite (ret_pc_even U6_RET_NOTE) by (unfold U6_RET_NOTE; cbn; lia).
      (* the window: winVP from m to m6 *)
      assert (PR06 : presP F (winVP F) m m6).
      { eapply presP_trans; [exact PR02|]. eapply presP_trans; [exact PR23|]. eapply presP_trans; [exact PR34| exact PR6]. }
      assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & BAND6 & _).
      destruct BAND6 as (af6 & rp6 & PC6').
      (* ==== ret (rc_okZ rc), the accounting ; target_run+0x137c snez s10 ; the re-load block ; the shared tail ==== *)
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u6_s4 _ (ac_sp F) rcv (ac_k F) af6 rp6 m6 FR6 fc6); [lia| lia| exact RCR| exact PC6'|].
      replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 6%N d d6 m m6 st6 c6 (rc_okZ rcv)).
      unfold acct_pre.
      split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [exact RCB|].
      split; [cbn; lia|]. split; [exact MC6|]. split; [exact (pscratch_presP_V F m m6 PSCR PR06)|].
      split; [eapply presP_mono; [exact (winVP_winArmP F)| exact PR06]|]. split; [exact DI6|].
      split; [eapply mf_arm_frame; [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]| exact FRM6].
  Qed.

  (** op 6's step at the instance, through Z6 *)
  Lemma zstep6_all : zstepD 6%N = ZArmsGen.z_stepD_all raw_malloc raw_free ps_so set_so_ps 6%N.
  Proof. rewrite Z6. reflexivity. Qed.

  (** BK6 (   's BK<k>, now proved here): the budget keep at 6 with no stream fact, from       BudKeepB.kb_op6 (as
      D17b/DslSpec/BudConc.bud_keep_df proves it at the instance) *)
  Lemma BK6 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 6%N.
  Proof.
    intros d s B HB _ _ BD. assert (H0 : 0 <= B) by (unfold BUD_F in HB; lia).
    unfold dtD_step, zlib_targetDP, zlib_targetD, z_stepD. rewrite zstep6_all.
    exact (BudKeepB.kb_op6 raw_malloc raw_free ps_so set_so_ps B H0 d s BD).
  Qed.

  (** BKK6 at the stream facts: from       BlkKeepPs.kk_op6 (as D17b/DslSpec/BlkConc.blk_keep_setdict proves it at the
      instance) *)
  Lemma BKK6 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 6%N.
  Proof.
    intros d s B HB DI PS BD KD.
    unfold dtD_step, zlib_targetDP, zlib_targetD, z_stepD. rewrite zstep6_all.
    apply (BlkKeepPs.kk_op6 raw_malloc raw_free ps_so set_so_ps B HB d s).
    split; [split; [exact BD| split; [exact PS| split; [exact (di_bytes _ DI)| exact (vw_prog _ (di_wf _ DI))]]]| exact KD].
  Qed.

  (** THE ROW: U_A06_stmt = arm_stmtPxB 6, by the x form (ArmStmtP.arm_stmtPx_of) and the shared budget lift at the stream
      facts (DU ArmBud_r2.arm_stmtPxB_of BudKeepC.PSd,     /     ) *)
  Theorem U_A06_proof : U_A06_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A06_stmt.
    apply (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 6%N).
    - exact LR_PSD.
    - apply arm_stmtPx_of. exact u6_core.
    - intros d s B HB DI _ BD. exact (BK6 d s B HB DI I BD).
    - exact BKK6.
  Qed.
End U_A06_proof.
