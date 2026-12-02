(* SPEED REPUBLISH (                           ,     /      /      (4); the     's word        after              's RECHECK
   r49b: u10_core's Qed 2.169 s u at load 138.9, over the 2.0 s gate): the Qed of u10_core is split at the deflate call's return
   (target_run+0x1570) into the named lemma u10_tail, whose statement is the proof state there (generated from it,
                   ) and whose proof is the original tactics; u10_core ends with `exact (u10_tail ..)`. No statement changed;
   no hypothesis added or removed. Previous edition               *)
(*                      (api r2         , UBSAN pin                     , lps         ): THE PROOF of target_run segment U_A10
   = ARM 10 (OP_DEF_PUSH) of the r2 UBSan target_run: Theorem U_A10_proof : D17b/DU/Tr2/Seg/U_A10.U_A10_stmt (arm_stmtPxB 10 over
   D17b/DU/Tr2/ArmStmtP), one file in three parts: (1) the machine walk u10_s0 .. u10_s10 (symbol + offset, target_run+0x144c ..
   P_ACCT = target_run+0x2944; the three dsl_u8 calls through the built D17b/DU/Sp/U_u8.dsl_u8_spec; the three UBSan handler
   branches to target_run+0x2c80 shown not taken), (2) local pure lemmas (RULING    , each with its 11-15 source), (3) the core
   u10_core : arm_stmtP 10, its x form, and the budget lift.
   ROUTE: the 11-15 plain arm-10 top w2 D17b/DP/Sp/P_dpushO.v (dpush_O) and head P_dpushO_head.v (        UBSan section: the r2
   UBSan walk has the plain shape), with the r2 UBSan frame (V at SPF+504, hn at SPF+264, op index spilled at SPF+144, statics
   reloaded from band A SPF+136, FNV basis from band B SPF+224) and, where the UBSan pin calls what the plain pin inlined (dsl_u8,
   dsl_hset, note_counters), the 11-15 UBSan D17b/DU/Sp/A10_seg.v / A10_push.v shapes; DU frame idioms after          's
   published UBSan arm 11 (        ).
   MODEL: Z10 names          's r2 ZArmsGen.op_def_push_r2 (         's sites/ops/Op10_r2.v, adopted, CHANGES C5;    ): the
   11-15 op_def_push without the patch-14x guard, which dsl.c fa6ddf48 l.1101-1135 does not have.
   SECTION HYPOTHESES (        R1,    , R3, R7,    ,    ,    ,     ;                ), each with its 11-15 source
   (P_dpushO.v = w2 D17b/DP/Sp/P_dpushO.v, the plain text of the graded package file):
     LR_FRAME, LR_VM            arm_machP lr_frame / lr_vm (   ); 11-15 srep_def_frame l.414, srep_inf_frame l.416,
                                srep_def_map l.418, srep_inf_map l.420, trep_frame l.422, trep_fp l.424 (used as lr_frame_ok /
                                lr_vm_ok, l.452-453)
     LR_ZSTRM                   arm_machP lr_zstrm (   ); 11-15 def_slot_lowO10 l.464-492 (LibRepP.lux_slot_rep)
     LR_KINDS, LR_HP_SOME       arm_machP lr_kinds / lr_hp_some (   ); 11-15 the scan's word facts l.457 (LUX_WORDS10O)
     Z10                        11-15 Z10 l.450 (        ZArmsGen.op_def_push_r2)
     want_def_site_stmtO_r2     11-15 WD l.430 (A_wantdefO_stmt.want_def_site_stmtO); sites/du/want_def_site_stmtO_r2.v
     stage_siteP_stmt_r2        11-15 STAGE l.432 (A_stageO.stage_siteP_stmt); sites/du/stage_siteP_stmt_r2.v
     LibRepCur_def_cells_r2, LibRepCur_def_frame_r2, LibRepCur_def_align_r2, LibRepCur_def_cnt_r2
                                11-15 SDC l.445, SDCF l.446, SREP_DEF_ZS_P l.444 (    sites/du/LibRepCurDef_r2.v)
     deflate_push_site_r2       11-15 ZD2 l.434 with the re-files (PA_refileOG) and LibRepP.lux_slot_blk; sites/du/deflate_push_site_r2.v
     hset_siteA_r2              11-15 the inlined K_DEF scan (H_hsetP.hsetP_rel, P_dpushO_head hsetP_24d4); 11-15 UBSan A_hset.v;
                                sites/du/hset_siteA_r2.v
     LR_WORDS_APART             11-15 LUX_WORDS10O l.457 (LibRepP.lux_words_same);     sites/LibRepDef_r2.v (image free)
     minvc_reframe_h_r2         11-15 A_sitesHP.minvc_reframe_h (P_dpushO.v l.23); sites/du/minvc_reframe_h_r2.v
     TW                         11-15 TW l.428 (   )
     note_siteG_r2              11-15 A_noteGO.note_siteG (l.24); sites/du/note_siteG_r2.v
     report_siteGP_r2           11-15 A_reportGO.report_siteGP (l.25); sites/du/report_siteGP_r2.v
     note_counters_siteA_r2     11-15 UBSan DU/Sp/A_notecnt.note_counters_siteA; sites/du/note_counters_siteA_r2.v (         )
     note_msg_siteO_r2          11-15 PA_notemsg.note_msg_siteO (l.25); sites/du/note_msg_siteO_r2.v
     LR_DEF_MSG                 the msg cell of the stream (11-15 SREP_DEF_ZS_P l.444);     sites/du/LibRepDef2_r2.v
     keep_cur_defO_stmt_r2      11-15 KEEP_CUR l.439 (A_keepcurO_stmt.keep_cur_defO_stmt); sites/du/keep_cur_defO_stmt_r2.v
     acct_from_tailK_r2, tail_generic_r2
                                11-15 ACCT l.454 (P_infO_lib.acct_from_tailK) and P_tails.tail_generic; sites/du/acct_tailK_r2.v
     LR_PSD, BK10, BKK10            /       11-15 BudConc.bud_keep_push (PSd) and its BlkConc twin, ZdBudLiftU.MPS_U;
                                sites/du/LibRepBud_r2.v; lift by sites/du/ArmBud_r2.arm_stmtPxB_of
   No hypothesis names F, lo or sp; none is about the arm's own machine state. *)

(* ======== part: U_A10_walk.v ======== *)
(*                       the MACHINE WALK of target_run segment U_A10 = ARM 10 (OP_DEF_PUSH) on the r2 UBSAN pin (api r2
           ,             ubsan         , lps         ). In the r2 UBSan pin dsl_step is INLINED in target_run, so the arm has
   the PLAIN shape (       , UBSan section): this file ports the 11-15 plain head w2 D17b/DP/Sp/P_dpushO_head.v (dp_s0 ..
   dp_s10, the same steps) with the r2 UBSan values (D17b/DU/Tr2/PSpFrame: V = SPF+504, hn word = SPF+264, the op index s5
   spilled at SPF+144, statics in s8, s10 = the result). Where the r2 UBSan code CALLS a helper the plain 11-15 pin inlined
   (dsl_u8 x3 for dsl_bounded's u16 and dsl_choice 7; dsl_hset; note_counters) the shape is the 11-15 UBSan
   D17b/DU/Sp/A10_seg.v's (a10_s4a .. a10_s9; statement shapes only, its proofs are replay text and were not read).
   The r2 UBSan code, symbol + offset (dis/target_run.dis of the r2 UBSan pin):
     +0x144c sd zero,264(sp) ; a0 = V ; a1 = &hn ; jal want_def                                              (u10_s0)
     +0x145c li s10,2 ; s == NULL / sc_in == NULL / sc_out == NULL -> +0x2570 (li s4,8 ; j P_ACCT) ; s4 := s ;
             sd s5,144(sp) ; stage_bytes(V, sc_in, 8192, K_RAW)                                              (u10_s1)
     +0x1498 s0 := n_in ; dsl_u8 x3 (s1 := b0 ; s2 := b1 ; a0 := b2)                                          (u10_s2)
     +0x14bc UBSan alignment test on s (-> +0x2c80, not taken) ; u16 = b0 | b1 << 8 ; cap = u16 mod 16385 (mul form) ;
             fl = b2 mod 7 (reciprocal form) ; s8 := 136(sp) (= the statics, band A) ; the four cursor stores ;
             s5 := &flushes[fl] (UBSan's overflow test -> +0x2c80, not taken) ; s3 := flushes[fl] ; deflate(s, s3)  (u10_s3)
     +0x1570 s1 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED)                                               (u10_s4)
     +0x1590 UBSan's null test on s5 (-> +0x2c80, not taken) ; the note's arguments ; s6 := produced ; dsl_note (u10_s5)
     +0x15d4 dsl_report(V, "def_push", rc, sc_out, produced)                                                  (u10_s6)
     +0x15f0 note_counters(V, s)                                                                              (u10_s7)
     +0x15fc note_msg(V, s)                                                                                   (u10_s8)
     +0x1608 keep(V, K_ZBUF, sc_out, produced)                                                                (u10_s9)
     +0x161c the four cursors cleared ; s10 := (rc unsigned >= 2) ; s11, s6, s7 put back ; s3 := 224(sp) (the FNV basis,
             band B) ; s5 := 144(sp) ; +0x2570 li s4,8 ; j P_ACCT (+0x2944)                                     (u10_s10)
   Built w2 modules used (RULING    ): D17b/DU/{AddrU, DUImg}, D17b/DU/Tr2/PSpFrame, D17b/DU/Sp/U_u8 (dsl_u8_spec: the
   dsl_u8 walk of the r2 UBSan pin), DU/Sp/USpTac, Lib/*, DslSpec/{VmCells, KitFacts, VmRep}. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Exec Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** The r2 UBSan cut points of arm 10 (symbol + offset)                *)
(* ===================================================================== *)
Definition U10_ENTRY : Z := (addr! (AddrU.f_target_run + 0x144c)).        (** = P_ARM_ENTRY 10 *)
Definition U10_RET_WD : Z := (addr! (AddrU.f_target_run + 0x145c)).       (** ra of the jal want_def *)
Definition U10_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0x1498)).    (** ra of the jal stage_bytes *)
Definition U10_RET_U8A : Z := (addr! (AddrU.f_target_run + 0x14a4)).      (** ra of the first jal dsl_u8 *)
Definition U10_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x14b0)).      (** ra of the second jal dsl_u8 *)
Definition U10_RET_U8C : Z := (addr! (AddrU.f_target_run + 0x14bc)).      (** ra of the third jal dsl_u8 *)
Definition U10_RET_DEFLATE : Z := (addr! (AddrU.f_target_run + 0x1570)).  (** ra of the jal deflate *)
Definition U10_RET_HSET : Z := (addr! (AddrU.f_target_run + 0x1590)).     (** ra of the jal dsl_hset *)
Definition U10_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x15d4)).     (** ra of the jal dsl_note *)
Definition U10_RET_REPORT : Z := (addr! (AddrU.f_target_run + 0x15f0)).   (** ra of the jal dsl_report *)
Definition U10_RET_COUNTERS : Z := (addr! (AddrU.f_target_run + 0x15fc)). (** ra of the jal note_counters *)
Definition U10_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x1608)).      (** ra of the jal note_msg *)
Definition U10_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0x161c)).     (** ra of the jal keep *)
Definition U10_WANT_DEF : Z := AddrU.f_want_def.
Definition U10_STAGE : Z := AddrU.f_stage_bytes.
Definition U10_DEFLATE : Z := AddrU.f_deflate.
Definition U10_HSET : Z := AddrU.f_dsl_hset.
Definition U10_NOTE : Z := AddrU.f_dsl_note.
Definition U10_REPORT : Z := AddrU.f_dsl_report.
Definition U10_COUNTERS : Z := AddrU.f_note_counters.
Definition U10_NOTE_MSG : Z := AddrU.f_note_msg.
Definition U10_KEEP : Z := AddrU.f_keep.
Definition U10_FLUSHES : Z := AddrU.d_dsl_step__flushes.   (** dsl.c's OP_DEF_PUSH flushes[7] (rodata, int32) *)
Definition U10_FMT_PUSH : Z := AddrU.a_target_run_41.      (** "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n" *)
Definition U10_STR_PUSH : Z := AddrU.a_target_run_42.      (** "def_push" *)

Lemma U10_ENTRY_arm : U10_ENTRY = P_ARM_ENTRY 10.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** u10_s0: + 0x144c: hn := 0 (the word at SP + 264) ; want_def(V, &hn) *)
(* ===================================================================== *)
Lemma u10_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall m', munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold U10_ENTRY, U10_WANT_DEF, U10_RET_WD in *.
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

(* ===================================================================== *)
(** ** u10_s1: + 0x145c: back from want_def (a0 = the stream word): s10 := 2 ; the three NULL tests (the skip exit
       + 0x2570: li s4,8 ; j P_ACCT) ; s4 := s ; the op index spilled at SP + 144 ; stage_bytes(V, sc_in, 8192, K_RAW)  *)
(* ===================================================================== *)
Lemma u10_s1 : forall (Q : machine_state -> Prop) (SP pv sin sout : Z) (w144 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 ->
  0 <= pv < 2^64 -> 0 < sin < 2^64 -> 0 < sout < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m (SP + 144) [C8 w144] ->
  (* s = NULL: the skip exit with s10 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 8) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* all three live: at stage_bytes's entry *)
  (pv <> 0 -> forall m', munch [(SP + 144, SP + 152)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 144) [C8 x21] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 sin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 pv) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_STAGE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR SIR SOR MI SI SO W144 KS KC.
  unfold U10_RET_WD, U10_RET_STAGE, U10_STAGE, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j + 0x2570 ; li s4,8 ; j P_ACCT *) zstep. zstep. zstep. exact (KS eq_refl).
  - br_t B0. try clear B0.
    (* ld a1,8(s8) ; bnez a1 *)
    zstep. zstep. br_t B1. try clear B1.
    (* mv s4,a0 ; ld a0,16(s8) ; bnez a0 *)
    zstep. zstep. zstep. br_t B2. try clear B2.
    (* sd s5,144(sp) ; add a0,sp,504 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
    pose proof (munch_refl [(SP + 144, SP + 152)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx (SP + 144) _ |- _ => rename H into W1 end | idtac "noW"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply KC; [exact PNZ| exact MU1| exact WM1| exact MI1| exact W1].
Qed.

(* ===================================================================== *)
(** ** u10_s2: + 0x1498: back from stage_bytes (a0 = n_in): s0 := n_in ; three dsl_u8 calls (U_u8.dsl_u8_spec):
       s1 := b0, s2 := b1, a0 := b2 (dsl_bounded's u16 bytes, then dsl_choice 7's byte)                          *)
(* ===================================================================== *)
(** one dsl_u8 read: the V record after it *)
Definition v8 (v : vmc) : vmc := set_pc v (u8_pc v).

Lemma v8_prog : forall v, mv_prog (v8 v) = mv_prog v. Proof. reflexivity. Qed.

Lemma u10_s2 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre (SP + 504) v payload ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (v8 (v8 (v8 v))) -> u8ro psegs m' (mv_prog v) payload ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 (u8_val v payload))
                      (Z_to_bv 64 (u8_val (v8 (v8 v)) payload)) y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 (u8_val (v8 v) payload)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_RET_U8C) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI PRE K. unfold U10_RET_STAGE in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [unfold U_DSL_U8 in *; eapply dsl_u8_spec; [exact V| exact PB| exact MI| exact PRE]|].
  intros ms1 (z11 & z12 & z13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite (ret_pc_even U10_RET_U8A) by (unfold U10_RET_U8A; cbn; lia). unfold U10_RET_U8A.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [unfold U_DSL_U8 in *; eapply dsl_u8_spec; [exact V1| exact PB1| exact MI1| exact PRE1]|].
  intros ms2 (z11' & z12' & z13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even U10_RET_U8B) by (unfold U10_RET_U8B; cbn; lia). unfold U10_RET_U8B.
  pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  eapply evt_cut; [unfold U_DSL_U8 in *; eapply dsl_u8_spec; [exact V2| exact PB2| exact MI2| exact PRE2]|].
  intros ms3 (y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
  rewrite (ret_pc_even U10_RET_U8C) by (unfold U10_RET_U8C; cbn; lia).
  apply K; [exact V3| exact PB3| | eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact MI3].
  eapply munch_trans; [eapply munch_trans; [exact MU1| exact MU2]| exact MU3].
Qed.

(* ===================================================================== *)
(** ** small arithmetic (     the 11-15 plain head's names, w2 D17b/DP/Sp/P_dpushO_head.v l.98-151, 154-190) *)
(* ===================================================================== *)
(** a value below 2^n OR'd with a multiple of 2^n is their sum (P_dpushO_head.lor_lowO l.99) *)
Lemma lor_lowO : forall a b n, 0 <= n -> 0 <= a < 2^n -> Z.lor (b * 2^n) a = b * 2^n + a.
Proof.
  intros a b n Hn Ha.
  assert (L : Z.land (b * 2^n) a = 0).
  { replace a with (Z.land (Z.ones n) a) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. reflexivity.
Qed.

(** clang's "u % 16385" on the r2 UBSan pin (mul by 65533, two shifts by 30, the or of q << 14 and q, the subw, then
    sll 48 ; srl 48), as the stepper renders it, for every u16: an ALGEBRAIC proof (     the 11-15 head's 65536-case
    check u16_casesO / mod16385O took 6.5 s and a 7 s Qed here) *)
Lemma cap16385_eq : forall u, 0 <= u < 65536 ->
  Z.land (Z.land (bv_swrap 32 (u - Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (u * 65533) 18446744073709551615) 30) 14) 18446744073709551615)
                                   (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (u * 65533) 18446744073709551615)) 30)) 18446744073709551615)))
                 18446744073709551615) 65535 = u mod 16385.
Proof.
  intros u U.
  assert (A0 : Z.land (u * 65533) 18446744073709551615 = u * 65533).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite A0.
  assert (W : bv_wrap 32 (u * 65533) = u * 65533).
  { unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). apply Z.mod_small. lia. }
  rewrite W.
  pose proof (Z.div_mod u 16385 ltac:(lia)) as E2. pose proof (Z.mod_pos_bound u 16385 ltac:(lia)) as R2.
  assert (Q : Z.shiftr (u * 65533) 30 = u / 16385).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^30) with 1073741824.
    pose proof (Z.div_mod (u * 65533) 1073741824 ltac:(lia)) as E1. pose proof (Z.mod_pos_bound (u * 65533) 1073741824 ltac:(lia)) as R1.
    set (q1 := (u * 65533) / 1073741824) in *. set (r1 := (u * 65533) mod 1073741824) in *.
    set (q2 := u / 16385) in *. set (r2 := u mod 16385) in *. lia. }
  rewrite Q.
  set (q := u / 16385) in *. set (r := u mod 16385) in *.
  assert (QR : 0 <= q <= 3) by lia.
  rewrite (swrap32_id q) by lia.
  assert (L1 : Z.land q 18446744073709551615 = q).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  rewrite L1. rewrite Z.shiftl_mul_pow2 by lia.
  assert (L2 : Z.land (q * 2^14) 18446744073709551615 = q * 2^14).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. change (2^14) with 16384. lia. }
  rewrite L2. rewrite lor_lowO by (try change (2^14) with 16384; lia). change (2^14) with 16384.
  replace (u - (q * 16384 + q)) with r by lia.
  rewrite (swrap32_id r) by lia.
  change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small r (2^64)) by lia. rewrite (Z.mod_small r (2^16)) by lia. reflexivity.
Qed.


(** the UBSan u16: sllw a1,s2,8 ; or a1,a1,s1 as the stepper renders it *)
Lemma u16_lorU10 : forall b0 b1, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  Z.lor (Z.land (bv_swrap 32 (Z.shiftl b1 8)) 18446744073709551615) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0 H1. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  rewrite swrap32_id by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.mod_small by lia. rewrite <- (lor_bytes b0 b1) by lia. f_equal; lia.
Qed.

(** the stepper's rendering of clang's "u % 16385" (a u16, ending in [sll 48 ; srl 48] = land 65535), rewritten to uu mod 16385
    by cap16385_eq (unification up to conversion, not syntax) *)
Ltac mod16385O uu UR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 65535)] =>
    lazymatch e with context [uu] => idtac end;
    let E := fresh "E16" in
    assert (E : Z.land e 65535 = uu mod 16385) by (apply cap16385_eq; exact UR);
    rewrite E; clear E
  end.

(** the stepper's rendering of clang's "b % 7" (a byte, ending in zext.b), rewritten to bb mod 7 (P_dpushO_head.mod7O) *)
Ltac mod7O bb BR :=
  match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
    lazymatch e with context [bb] => idtac end;
    let Fb := (eval pattern bb in (Z.land e 255)) in
    lazymatch Fb with ?f _ =>
      let E := fresh "E7" in
      pose proof (byte_cases (fun x => Z.eqb (f x) (x mod 7)) ltac:(vm_compute; reflexivity) bb BR) as E;
      cbv beta in E; apply Z.eqb_eq in E; rewrite E; clear E
    end
  end.

(* ===================================================================== *)
(** ** u10_s3: + 0x14bc: back from the third dsl_u8 (a0 = b2): the alignment test on s ; u16 ; cap = u16 mod 16385 ;
       fl = b2 mod 7 ; s8 := 136(sp) ; the four cursors ; s5 := &flushes[fl] ; s3 := flushes[fl] ; deflate(s, s3)      *)
(* ===================================================================== *)
Lemma u10_s3 : forall (Q : machine_state -> Prop) (SP pv n b0 b1 b2 sin sout : Z) (w0 w8 w24 w32 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= 2^64 -> pv mod 8 = 0 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> mem_inv psegs m ->
  (pv + 40 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= pv) ->
  0 <= sin < 2^64 -> 0 <= sout < 2^64 -> 0 <= n < 2^64 ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y12 y13 y14 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 sin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 ((b0 + 256 * b1) mod 16385))] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_DEFLATE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 b0) (Z_to_bv 64 pv) (Z_to_bv 64 (b2 mod 7))
                      y12 y13 y14 x15 x16 x17
                      (Z_to_bv 64 ((b0 + 256 * b1) mod 16385)) (Z_to_bv 64 (b2 mod 7)) (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * (b2 mod 7)))
                      x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U10_DEFLATE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 b0) (Z_to_bv 64 b2) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_U8C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 PB P8 B0R B1R B2R MI PST SIR SOR NR S136 SI SO C0 C8' C24 C32 K.
  unfold U10_RET_U8C, U10_RET_DEFLATE, U10_DEFLATE, U10_FLUSHES, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 8) with AddrU.d_sc_in in SI by reflexivity.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* and a1,s4,7 ; beqz a1 (UBSan's alignment test on s: taken) *)
  zstep. zstep. rewrite (land7_mod8 pv) by lia. br_t K0. try clear K0.
  (* sllw a1,s2,8 ; lui a2,0x10 ; zext.b a3,a0 ; or a1,a1,s1 ; li a4,37 ; addw a2,a2,-3 ; mul a3,a3,a4 ; mul a2,a1,a2 ;
     srlw a4,a2,30 ; srl a2,a2,30 ; sll a2,a2,14 ; or a2,a2,a4 ; srl a3,a3,8 ; subw a1,a1,a2 ; subw a2,a0,a3 ; sll a2,a2,56 ;
     srl a2,a2,57 ; add a2,a2,a3 ; ld s8,136(sp) ; ld a3,8(s8) ; srl a2,a2,2 ; add a0,a0,a2 ; sll a2,a2,3 ; subw a0,a0,a2 ;
     auipc a2 ; add s5 = flushes ; sll a1,a1,48 ; srl s2,a1,48 *)
  do 14 zstep.
  do 14 zstep.
  rewrite (u16_lorU10 b0 b1) by lia.
  set (uu := b0 + 256 * b1) in *. assert (UR : 0 <= uu < 65536) by (subst uu; lia). clearbody uu.
  mod16385O uu UR.
  (* sd a3,0(s4) ; sw s0,8(s4) ; ld a1,16(s8) ; zext.b a0,a0 *)
  do 4 zstep.
  mod7O b2 B2R.
  assert (FLC : b2 mod 7 = 0 \/ b2 mod 7 = 1 \/ b2 mod 7 = 2 \/ b2 mod 7 = 3 \/ b2 mod 7 = 4 \/ b2 mod 7 = 5 \/ b2 mod 7 = 6)
    by (pose proof (Z.mod_pos_bound b2 7 ltac:(lia)); lia).
  remember (b2 mod 7) as fl eqn:EFL.
  (* sll a0,a0,2 ; add s5,a0,s5 ; sd a1,24(s4) ; sw s2,32(s4) ; bgeu s5,a0 (UBSan's overflow test on &flushes[fl]: taken) ;
     lw s3,0(s5) (flushes[fl], rodata) ; mv a0,s4 ; mv a1,s3 ; jal deflate *)
  do 4 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegs mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  (* bgeu s5,a0 (UBSan's overflow test on &flushes[fl]: taken), decided symbolically *)
  zstep. rewrite ?Z.shiftl_mul_pow2 by lia. br_t K1. try clear K1.
  (* lw s3,0(s5) (flushes[fl], rodata: the one case split) ; mv a0,s4 ; mv a1,s3 ; jal deflate *)
  destruct FLC as [->|[->|[->|[->|[->|[->| ->]]]]]];
  (lazymatch goal with |- context [Z_to_bv 64 (?a * 2 ^ 2 + ?b)] =>
     let v := eval vm_compute in (a * 2 ^ 2 + b) in change (a * 2 ^ 2 + b) with v end);
  do 4 zstep;
  (eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32]).
Qed.

(* ===================================================================== *)
(** ** u10_s4: + 0x1570: back from deflate (a0 = rc): s1 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED)          *)
(* ===================================================================== *)
Lemma u10_s4 : forall (Q : machine_state -> Prop) (SP pv hn : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hn)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3)
                   (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.lor hn 256)) x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_HSET) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_DEFLATE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HR MI HC K. unfold U10_RET_DEFLATE, U10_RET_HSET, U10_HSET in *.
  (* mv s1,a0 ; ld a0,264(sp) ; or a4,a0,256 ; add a0,sp,504 ; li a1,3 ; mv a2,s4 ; mv a3,s4 ; jal dsl_hset *)
  do 8 zstep. exact K.
Qed.

(** [lwu] of a u32 cell; produced = cap - avail_out as [subw ; slli 32 ; srli 32] renders it (avail_out read by lw)
    (P_dpushO_head.zx32_smallO / produced_eqO, restated) *)
Lemma swrap32_modO : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_modulus. change (bv_half_modulus 32) with (2^31). change (2 ^ Z.of_N 32) with (2^32).
  rewrite Zminus_mod, Z.mod_mod by lia. rewrite <- Zminus_mod. f_equal. lia.
Qed.

Lemma zx32_smallO : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma produced_eqO : forall cap ao, 0 <= ao <= cap -> cap < 2^32 ->
  Z.land (Z.land (bv_swrap 32 (cap - bv_unsigned (sx32 (Z_to_bv 64 ao)))) 18446744073709551615) 4294967295 = cap - ao.
Proof.
  intros cap ao H1 H2.
  set (u := bv_unsigned (sx32 (Z_to_bv 64 ao))).
  assert (U : u mod 2^32 = ao).
  { subst u. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
    rewrite unsigned_lit by lia. rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
    rewrite swrap32_modO. apply Z.mod_small. lia. }
  change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite <- Znumtheory.Zmod_div_mod by (try lia; exists (2^32); reflexivity).
  rewrite swrap32_modO. rewrite Zminus_mod, U. rewrite (Z.mod_small cap) by lia. apply Z.mod_small. lia.
Qed.

(* ===================================================================== *)
(** ** u10_s5: + 0x1590: back from dsl_hset: UBSan's null test on s5 = &flushes[fl] (not taken) ; wb = (u8) hn - 64 ;
       avail_out, avail_in ; s6 := produced = cap - avail_out ; dsl_note(V, fmt, wb, flush, in, cap, rc, left)        *)
(* ===================================================================== *)
Lemma u10_s5 : forall (Q : machine_state -> Prop) (SP pv hn nin cap ao ai fl : Z) (rcw fw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= hn < 2^64 -> 0 < pv -> pv + 40 <= 2^64 -> 0 <= ao <= cap -> cap < 2^31 -> 0 <= ai < 2^32 -> 0 <= fl < 7 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [CB 8 (le8 (Z_to_bv 64 hn))] ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 ai)] -> rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 ao)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 nin) rcw (Z_to_bv 64 (SP + 504))
                   (Z_to_bv 64 U10_FMT_PUSH) (Z_to_bv 64 (hn mod 256 - 64)) fw (Z_to_bv 64 nin) (Z_to_bv 64 cap) rcw (Z_to_bv 64 ai)
                   (Z_to_bv 64 cap) fw (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * fl)) (Z_to_bv 64 (cap - ao)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 nin) rcw x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 cap) fw (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * fl)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_HSET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros HR P0 PB AOR CPR AIR FLR MI HC AIC AOC K.
  unfold U10_RET_HSET, U10_RET_NOTE, U10_NOTE, U10_FMT_PUSH, U10_FLUSHES in *.
  (* bnez s5 (taken: &flushes[fl] is not NULL) *)
  zstep. br_t K0. try clear K0.
  (* lbu a0,264(sp) ; lw a1,32(s4) ; lwu a7,8(s4) ; add a2,a0,-64 ; subw a0,s2,a1 ; sll a0,a0,32 ; srl s6,a0,32 ; auipc a0 ;
     add a1 = the format ; add a0,sp,504 ; mv a3,s3 ; mv a4,s0 ; mv a5,s2 ; mv a6,s1 ; jal dsl_note *)
  do 15 zstep.
  rewrite (zx32_smallO ai AIR), (produced_eqO cap ao AOR ltac:(lia)). exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s6: + 0x15d4: back from the note: dsl_report(V, "def_push", rc, sc_out, produced)                         *)
(* ===================================================================== *)
Lemma u10_s6 : forall (Q : machine_state -> Prop) (SP sout : Z) (rcw pw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U10_STR_PUSH)
                   rcw (Z_to_bv 64 sout) pw x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_REPORT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI SO K. unfold U10_RET_NOTE, U10_RET_REPORT, U10_REPORT, U10_STR_PUSH, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a3,16(s8) ; auipc a0 ; add a1 = "def_push" ; add a0,sp,504 ; mv a2,s1 ; mv a4,s6 ; jal dsl_report *)
  do 7 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s7: + 0x15f0: back from the report: note_counters(V, s)                                                  *)
(* ===================================================================== *)
Lemma u10_s7 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_COUNTERS) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv)
                   x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_COUNTERS) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U10_RET_REPORT, U10_RET_COUNTERS, U10_COUNTERS in *.
  (* add a0,sp,504 ; mv a1,s4 ; jal note_counters *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s8: + 0x15fc: back from note_counters: note_msg(V, s)                                                    *)
(* ===================================================================== *)
Lemma u10_s8 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv)
                   x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_NOTE_MSG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_COUNTERS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U10_RET_COUNTERS, U10_RET_MSG, U10_NOTE_MSG in *.
  (* add a0,sp,504 ; mv a1,s4 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s9: + 0x1608: back from note_msg: keep(V, K_ZBUF, sc_out, produced)                                      *)
(* ===================================================================== *)
Lemma u10_s9 : forall (Q : machine_state -> Prop) (SP sout : Z) (pw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U10_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 2)
                   (Z_to_bv 64 sout) pw x14 x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_KEEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 pw x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI SO K. unfold U10_RET_MSG, U10_RET_KEEP, U10_KEEP, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* ld a2,16(s8) ; add a0,sp,504 ; li a1,2 ; mv a3,s6 ; jal keep *)
  do 5 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** u10_s10: + 0x161c: back from keep: the four cursors cleared ; s10 := (rc unsigned >= 2) ; s11 := 1 ;
       s6 := SP + 696 ; s7 := 255 ; s3 := 224(sp) (the FNV basis) ; s5 := 144(sp) ; + 0x2570: li s4,8 ; j P_ACCT       *)
(* ===================================================================== *)
(** op_def_push's result: DSL_OK (0) when rc is Z_OK (0) or Z_STREAM_END (1), else DSL_LIBERR (1) (P_dpushO_head.push_resO) *)
Definition push_resO (rcz : Z) : Z := if ((rcz =? 0) || (rcz =? 1))%bool then 0 else 1.

(** [sltiu a0,s1,2 ; xori s10,a0,1] of an int rc: 0 exactly for Z_OK / Z_STREAM_END (the 11-15 UBSan
    D17b/DU/Sp/A10_seg.v push_rc_ok statement, proved here) *)
Lemma push_rc_ok : forall rc, -2^31 <= rc < 2^31 ->
  Z.lxor (Z.b2z (Z.land rc 18446744073709551615 <? 2)) 1 = push_resO rc.
Proof.
  intros rc R. unfold push_resO. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.eqb_spec rc 0) as [->|N0]; [reflexivity|]. destruct (Z.eqb_spec rc 1) as [->|N1]; [reflexivity|]. cbn [orb].
  replace (rc mod 2^64 <? 2) with false; [reflexivity|]. symmetry. apply Z.ltb_ge.
  pose proof (Z.div_mod rc (2^64) ltac:(lia)) as E. pose proof (Z.mod_pos_bound rc (2^64) ltac:(lia)) as B.
  set (q := rc / 2^64) in *. set (r := rc mod 2^64) in *. lia.
Qed.

Lemma u10_s10 : forall (Q : machine_state -> Prop) (SP rcz pv : Z) (w5 w0 w8 w24 w32 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 40 <= SP -> -2^31 <= rcz < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] -> rw_cells psegs m (SP + 144) [C8 w5] ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall (m' : word -> option byte) (y10 : word),
     munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) y10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) w5 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255) x24 x25
                      (Z_to_bv 64 (push_resO rcz)) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 pv) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U10_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros P0 PLO RCR MI SB SM C0 C8' C24 C32 K. unfold U10_RET_KEEP, P_ACCT, P_VH_OFF in *.
  pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,0(s4) ; sw zero,8(s4) ; sd zero,24(s4) ; sw zero,32(s4) *)
  do 4 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
     first [lazymatch goal with H : rw_cells psegs mx pv _ |- _ => rename H into D0 end | idtac "noD0"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 8) _ |- _ => rename H into D8 end | idtac "noD8"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 24) _ |- _ => rename H into D24 end | idtac "noD24"];
     first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into D32 end | idtac "noD32"];
     first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
     first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
     first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  (* sltiu a0,s1,2 ; xor s10,a0,1 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; ld s3,224(sp) ; ld s5,144(sp) ; j + 0x2570 ;
     li s4,8 ; j P_ACCT *)
  do 10 zstep.
  rewrite (push_rc_ok rcz RCR).
  eapply K; [exact MU1| exact WM1| exact MI1| exact D0| exact D8| exact D24| exact D32].
Qed.

(* ======== part: U_A10_lib.v ======== *)
(*                       small pure lemmas the U_A10 top lemma needs that have no built r2 UBSan twin (            same names
   as their 11-15 sources, proofs restated over the r2 UBSan vocabulary D17b/DU/Tr2/{ArmStmtP, PSpFrame}, D17b/DU/Tr2/Sp/PA_minv):
   - implMD_bind_cps (11-15 D17b/DP/Sp/P_arm_lib.v:76; also r2 plain D17b/DP/Tr2/Pf/P_A00_proof.v:150);
   - presP_weakenO, rw_cells_presP_keepO (11-15 D17b/DP/Sp/PA_hnO.v; r2 plain D17b/DP/Tr2/Sp/PA_hnO.v:44, 69);
   - presP_armA10 (11-15 D17b/DP/Sp/P_dpushO.v:376,        's P_dquery.presP_armA restated): the r2 UBSan arm window
     winArmP = [SPF, +48) + [SPF+64, +96) + [SPF+144, +152) + [SPF+264, +1208) instead of the 11-15 plain one;
   - hn264_arm10, winVP_arm10 (11-15 P_dpushO.v:241, 243: hn296_arm10 / winVP_arm10; the hn word is at SPF+264 on r2 UBSan).
   Switch to       's DU twins when they are built (   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad SpinePure LibInvD ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_aflag PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** (11-15 D17b/DP/Sp/P_arm_lib.v:76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DU/Sp/A_lib.v l.39 implMD_run_bind; as          's U_A11_proof.v l.432) *)
Section Run.
  Context {rc : runConstT}.
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.
End Run.

(** the operand-read precondition from the opened invariant (11-15 D17b/DU/Sp/A_lib.v l.72 u8_pre_ofA; as          's
    U_A11_proof.v l.456, over the r2 UBSan vocabulary) *)
Section Pre.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ U_u8.u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. pose proof P_V_OFF_val as EVO.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold U_u8.u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End Pre.

(** the model's dsl_bounded SC_OUT and dsl_choice 7 against the machine's three dsl_u8 reads (11-15 P_dpushO.v:280 dp3_simQ,
    restated over U_u8's reads [v8] and DU PA_model.u8_sim / dkeep) *)
Lemma dp3_simU : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.of_N (fst (A26D.boundedD SC_OUT d))
    = (U_u8.u8_val c (to_bytes (d_prog d)) + 256 * U_u8.u8_val (v8 c) (to_bytes (d_prog d))) mod 16385
  /\ fst (A26D.u8D (snd (A26D.boundedD SC_OUT d))) = U_u8.u8_val (v8 (v8 c)) (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d)))) (v8 (v8 (v8 c)))
  /\ vm_wf (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d))))
  /\ PA_model.dkeep d (snd (A26D.u8D (snd (A26D.boundedD SC_OUT d)))).
Proof.
  intros hp PAY CFG d c R WF.
  assert (EP : forall v, v8 v = set_pc v (U_u8.u8_pc v)) by reflexivity.
  rewrite !EP.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  assert (EB : A26D.boundedD SC_OUT d = ((Z.to_N (a0 + 256 * a1) mod 16385)%N, d2)).
  { unfold A26D.boundedD, A26D.u16D. rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. cbn [fst snd].
  destruct (A26D.u8D d2) as [a2 d3] eqn:E3.
  pose proof (PA_model.u8_sim hp PAY CFG d2 _ R2 W2) as S3. rewrite E3 in S3. cbn [fst snd] in S3. destruct S3 as (A3 & R3 & W3 & K3).
  cbn [fst snd].
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  assert (P2 : d_prog d2 = d_prog d) by (destruct K2 as (X & _); congruence).
  rewrite P1 in A2. rewrite P2 in A3.
  pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as G0.
  pose proof (U_u8.u8_val_range (set_pc c (U_u8.u8_pc c)) (to_bytes (d_prog d))) as G1.
  rewrite <- A1, <- A2 in *. rewrite <- A3.
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [reflexivity|].
  split; [exact R3|].
  split; [exact W3|].
  eapply PA_model.dkeep_trans; [exact K1| eapply PA_model.dkeep_trans; [exact K2| exact K3]].
Qed.

(** the three reads move only the cursor, forward inside the frame (11-15 P_dpushO.v:316 prstep_transO, :323 bch_prstepO) *)
Lemma prstep_transO : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p & r & -> & B1 & R1) (q & s & -> & B2 & R2).
  exists q, s. split; [destruct d1; reflexivity|]. destruct d1; cbn in *.
  pose proof (Z.max_spec d_pc d_fe). pose proof (Z.max_spec p d_fe). split; [lia| tauto].
Qed.

Lemma bch_prstepO : forall cap (d : DS), PA_model.prstep d (snd (A26D.u8D (snd (A26D.boundedD cap d)))).
Proof.
  intros cap d.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1. pose proof (PA_model.u8D_prstep d) as P1. rewrite E1 in P1. cbn [snd] in P1.
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2. pose proof (PA_model.u8D_prstep d1) as P2. rewrite E2 in P2. cbn [snd] in P2.
  assert (EB : snd (A26D.boundedD cap d) = d2).
  { unfold A26D.boundedD, A26D.u16D. rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB.
  pose proof (PA_model.u8D_prstep d2) as P3.
  eapply prstep_transO; [exact P1| eapply prstep_transO; [exact P2| exact P3]].
Qed.

(** (11-15 D17b/DslSpec/ArmGrowP.v:38 hstore_dinv, not built on r2) *)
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

(** [ori a4,a0,256] of the u64 hn (11-15 P_dpushO.v:182 lor256_u64O) *)
Lemma lor256_u64O : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h H.
  assert (E : Z.lor h 256 = Z.land (Z.lor h 256) (Z.ones 64)).
  { rewrite Z.land_lor_distr_l. rewrite (Z.land_ones h 64) by lia. rewrite Z.mod_small by lia.
    change (Z.land 256 (Z.ones 64)) with 256. reflexivity. }
  split; [apply Z.lor_nonneg; lia|]. rewrite E, Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

(** the push line (11-15 P_dpushO.v:94-114 push_lineO, push_lineO_len, push_lineO_bytes) *)
Definition push_lineO (wb flush inn cap rcx left : Z) : list Z :=
  s"def_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rcx ++ s" left=" ++ udecZ left ++ nl.

Lemma push_lineO_len : forall wb flush inn cap rcx left, 1 <= zlength (push_lineO wb flush inn cap rcx left) <= 239.
Proof.
  intros. unfold push_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.sdecZ_length flush) as L2. pose proof (PA_model.udecZ_length inn) as L3.
  pose proof (PA_model.udecZ_length cap) as L4. pose proof (PA_model.sdecZ_length rcx) as L5. pose proof (PA_model.udecZ_length left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rcx). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma push_lineO_bytes : forall wb flush inn cap rcx left, Forall (fun ch => 0 <= ch < 256) (push_lineO wb flush inn cap rcx left).
Proof.
  intros. unfold push_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the counters line (11-15 P_dpushO.v:116-146 hexdigits_aux_lengthO, hexw_lengthO, nc_lineO, nc_lineO_len) *)
Lemma hexdigits_aux_lengthO : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma hexw_lengthO : forall w v, (w <= 20)%nat -> (w <= length (DslZlib.hexw w v) <= 20)%nat.
Proof.
  intros w v Hw. unfold DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_lengthO 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Definition nc_lineO (z : zstrm) : list Z :=
  s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
  ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma nc_lineO_len : forall z, 1 <= zlength (nc_lineO z) <= 239.
Proof.
  intros z. unfold nc_lineO, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length (zs_total_in z)) as L1. pose proof (PA_model.udecZ_length (zs_total_out z)) as L2.
  pose proof (hexw_lengthO 8 (zs_adler z) ltac:(lia)) as L3. pose proof (PA_model.sdecZ_length (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

(** a note keeps the slots and the cursor (projections of DU PA_model.vnote_d_same) *)
Lemma vnote_d_hU10 : forall f l (d : DS), d_h (PA_model.vnote_d f l d) = d_h d.
Proof. intros. exact (proj1 (proj2 (PA_model.vnote_d_same f l d))). Qed.
Lemma vnote_d_pcfeU10 : forall f l (d : DS), d_pc d <= d_fe d -> d_pc (PA_model.vnote_d f l d) <= d_fe (PA_model.vnote_d f l d).
Proof.
  intros f l d H. pose proof (PA_model.vnote_d_same f l d) as (_ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _). rewrite E1, E2. exact H.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v:111 rw_cells_nil17) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** (11-15 P_dpushO.v:211 mod64_mod32O) *)
Lemma mod64_mod32O : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** dsl.c's WB_OF(hn) as [lbu ; addi -64] renders it (         's U_A11_proof.v l.660 wb_of_mod11) *)
Lemma wb_of_modO : forall n, 0 <= n -> DslZlib.WB_OF n = n mod 256 - 64.
Proof. intros n Hn. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

(** dsl.c's flushes[fl] = fl (11-15 P_dpushO.v:161 def_flushes_mod7O) *)
Lemma def_flushes_mod7O : forall b, 0 <= b < 256 -> ZArmsGen.def_flushes (Z.to_N b mod 7) = b mod 7.
Proof.
  intros b Hb. assert (R : (0 <= b mod 7 < 7)) by (apply Z.mod_pos_bound; lia).
  replace (Z.to_N b mod 7)%N with (Z.to_N (b mod 7)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6) by lia.
  destruct C as [E | [E | [E | [E | [E | [E | E]]]]]]; rewrite E; reflexivity.
Qed.

(** the header lookup of the model is silent (11-15 P_dpushO.v:219 implMD_hd_get10O) *)
Lemma implMD_hd_get10O {rc : runConstT} : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(** two adjacent cell runs, and a run re-merged into one junk band (11-15 P_dpushO.v:229, 233) *)
Lemma rw_cat10 : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.

Lemma rw_band10 : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** two literal C8 cells at one address are equal (11-15 D17b/DP/Sp/A_stageO.v:77 rw_cells_C8_lit_eq) *)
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
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E.
  rewrite !unsigned_lit in E by lia. rewrite !bytes_le_to_Z_of_le_bytes in E by lia.
  change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** the scratch tail of a four-block scratch layer (11-15 P_dpushO.v:365 scr_tail4O) *)
Lemma scr_tail4O : forall (LA LA0 : list block) (b4 b3 b2 b1 : block), LA = LA0 ++ [b4; b3; b2; b1] -> scr_tail LA = [b3; b2; b1].
Proof.
  intros LA LA0 b4 b3 b2 b1 E. unfold scr_tail. rewrite E, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

(** a lib_arena block against a scratch-tail block (11-15 P_dpushO.v:352 arena_tail_sepO) *)
Lemma arena_tail_sepO {rc : runConstT} : forall st LB LA LBL m sb bt, RHEAP st (LB ++ LA ++ LBL) m -> In sb (lib_arena LA) -> In bt (scr_tail LA) ->
  blk_addr sb + blk_size sb <= blk_addr bt \/ blk_addr bt + blk_size bt <= blk_addr sb.
Proof.
  intros st LB LA LBL m sb bt HP Hs Hbt.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H1 : In sb (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
  assert (H2 : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
  destruct (bptr_eq_dec (blk_id sb) (blk_id bt)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ sb bt ND H1 H2 E) as <-. exfalso. exact (lib_arena_not_tail st LB LA LBL m sb HP Hs Hbt).
  - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
Qed.

Section ArmWin10.
  Context {rc : runConstT}.

  (** a [presP] window may grow (11-15 D17b/DP/Sp/PA_hnO.v presP_weakenO) *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** cells at or above SPF outside a [presP] window survive it (11-15 D17b/DP/Sp/PA_hnO.v rw_cells_presP_keepO) *)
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

  (** [presP_arm] with the whole r2 UBSan arm window winArmP allowed (11-15 P_dpushO.v:376 presP_armA10) *)
  Lemma presP_armA10 : forall F st LA LBL m m' W S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 48)
                              \/ (ac_sp F + 64 <= fst iv /\ snd iv <= ac_sp F + 96) \/ (ac_sp F + 144 <= fst iv /\ snd iv <= ac_sp F + 152)
                              \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 1208) \/ In iv S) W ->
    scr_ivs LA S -> presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' W S HP AOK MU WM FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 48) /\ ~ (ac_sp F + 64 <= x < ac_sp F + 96)
                                             /\ ~ (ac_sp F + 144 <= x < ac_sp F + 152) /\ ~ (ac_sp F + 264 <= x < ac_sp F + 1208)))
                            -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|[F1|[F1|[F1|F1]]]]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclient, winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI,
      PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [right; split; [lia| repeat split; intros X; apply H2; tauto]|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as RR. unfold rblock_range in RR.
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - unfold ralloc_static in NU. apply OUT; [lia|].
      intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

  (** a caller block (ac_lb) and a lib_arena block are apart (as arena_tail_sepO, over DU PA_minv.nodup_map_split) *)
  Lemma lb_arena_sepU10 : forall st LB LA LBL m b sb, RHEAP st (LB ++ LA ++ LBL) m -> In b LB -> In sb (lib_arena LA) ->
    blk_addr b + blk_size b <= blk_addr sb \/ blk_addr sb + blk_size sb <= blk_addr b.
  Proof.
    intros st LB LA LBL m b sb HP Hb Hs.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (H1 : In b (LB ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    assert (H2 : In sb (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
    assert (NE : blk_id b <> blk_id sb).
    { apply (nodup_map_split blk_id LB (LA ++ LBL) b sb ND Hb). apply in_or_app. left. apply In_lib_arena. exact Hs. }
    exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
  Qed.

  (** the arm's four cursor stores into a library stream's z_stream (inside a lib_arena block, off the image) keep every client
      cell: presP with the V window (the stores lie below SPF, apart from the caller's blocks and the image) *)
  Lemma presP_curU10 : forall F st LA LBL m m' sb pv, RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> In sb (lib_arena LA) ->
    blk_addr sb + 16 <= pv -> pv + 112 <= blk_addr sb + blk_size sb -> (pv + 112 <= 65536 \/ 458752 <= pv) ->
    munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL m m' sb pv HP AOK Hs S1 S2 PVI MU WM a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs)) as RR.
    unfold rblock_range in RR.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclient, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - cbn [outside]. lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (lb_arena_sepU10 st (ac_lb F) LA LBL m b sb HP Hb Hs) as SEP. cbn [outside]. lia.
    - cbn [outside]. lia.
  Qed.

  (** pscratch rides across a presP whose window is V (the five bands lie outside V) *)
  Lemma pscratch_keepVU10 : forall F m m', pactx_ok F -> pscratch F m -> presP F (winVP F) m m' -> pscratch F m'.
  Proof.
    intros F m m' AOK ((scr & S0) & (sc2 & S1) & (sc3 & S2) & (hl & S3) & (loc & S4)) PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    unfold pscratch, P_S_OFF, P_LOCALS_OFF in *.
    split; [exists scr| split; [exists sc2| split; [exists sc3| split; [exists hl| exists loc]]]];
      (eapply rw_cells_presP_keepO; [eassumption| exact PR| lia| cbn; lia| intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; lia]).
  Qed.
End ArmWin10.

(** hstore keeps the frame facts of the model state (the slot table is not one of them) *)
Lemma mf_sd_hU10 : forall k d d' hs, mf k d d' -> mf k d (sd_h d' hs).
Proof. intros k d d' hs H. destruct H. constructor; cbn; assumption. Qed.

Section ArmWin10b.
  Context {rc : runConstT}.
  (** want_def's window at hn = SPF + 264 lies in the arm window (11-15 P_dpushO.v:241 hn296_arm10) *)
  Lemma hn264_arm10 : forall F a, want_def_site_stmtO_r2.hnWinO_r2 F (ac_sp F + 264) a -> winArmP F a.
  Proof.
    intros F a [H|[_ H]]; unfold winArmP, winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; right; lia.
  Qed.

  (** (11-15 P_dpushO.v:243 winVP_arm10) *)
  Lemma winVP_arm10 : forall F a, winVP F a -> winArmP F a.
  Proof. intros F a H. unfold winArmP, winVP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. right; right; right; lia. Qed.
End ArmWin10b.

(* ======== part: U_A10_proof.v ======== *)
(*                       THE TOP of target_run segment U_A10 = ARM 10 (OP_DEF_PUSH) on the r2 UBSan pin (api r2         ,
               ubsan         , lps         ): D17b/DU/Tr2/Seg/U_A10.U_A10_stmt. Port of the 11-15 plain arm-10 top
   w2 D17b/DP/Sp/P_dpushO.v (dpush_O;         UBSan section: the r2 UBSan walk has the plain shape), with the r2 UBSan
   machine walk src/v (u10_s0 .. u10_s10), and, for every callee and library fact, the published r2 UBSan site
   statements as Section hypotheses (        R1,    , R3, R5, R7,    ,    ,    ,    ;                ). The frame idioms
   (minvc_stepA, the band tactics) follow          's published UBSan arm 11 (        ), restated here by     
   WORK IN PROGRESS: not complete, not published. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader ZApiMisc DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 ZApiMisc DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Exec Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import A10_zlines A_notecntL.   (* image free: zline_def_push, zline_tin *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD SpinePure ArmKitP BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 acct_tailK_r2 note_siteG_r2 stage_consts_r2 stage_siteP_stmt_r2
     LibRepCurDef_r2 deflate_push_site_r2 hset_siteA_r2 minvc_reframe_h_r2 report_siteGP_r2 note_counters_siteA_r2 note_msg_siteO_r2
     LibRepDef2_r2 keep_cur_infO_stmt_r2 keep_cur_defO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require A_sitesHP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepC.   (* PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudLift BlkLift.   (* bud_keep, blk_keep *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2 LibRepBud_r2.   (* arm_stmtPxB_of, bud_keep, blk_keep; LR_PSD *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A10.   (* the statement, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* image free: LR_WORDS_APART *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** frame facts and tactics (   ;          's U_A11_proof.v l.684-766, restated)                  *)
(* ===================================================================== *)
Section FrU10.
Context {rc : runConstT}.

Lemma rw_cells_C8_CB10 : forall m A w, rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegs m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.

(** band B's FNV basis word (SPF+224) and band A's statics word (SPF+136), which arm 10 reloads into s3 / s8 *)
Lemma bandB_basis : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & PC & PA & PB). unfold const_cellsB, P_BANDB_OFF in PB.
  pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _] _) PB) as [_ H].
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) H) as [H2 _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  replace (ac_sp F + 224) with (ac_sp F + 152 + 72) by lia. exact H2.
Qed.
Lemma bandA_statics : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 136) [C8 (Z_to_bv 64 PDSL_STATICS)].
Proof.
  intros F m (af & rp & PC & PA & PB). unfold const_cells, P_BAND_OFF in PA.
  pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _] _) PA) as [_ H].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  replace (ac_sp F + 136) with (ac_sp F + 96 + 40) by lia. exact H.
Qed.
End FrU10.

Ltac tr10 X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| cbn; lia].
Ltac kp10 X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; cbn in Ha;
    first [ unfold hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); lia
          | unfold winVP, P_V_OFF in Y; lia ] ].
Ltac clia := first [ (match goal with |- context [ac_sp ?F0] => clear - F0 end); lia | lia ].
Ltac band3 X MU WM := eapply pconsts_transport; [exact X| exact MU| exact WM| unfold P_BANDC_OFF; cbn; clia| unfold P_BAND_OFF; cbn; clia
                                                  | unfold P_BANDB_OFF; cbn; clia].

Section Arm10U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields lr_frame / lr_vm over the free librep (11-15 P_dpushO.v l.414-424: the six laws of librepP,
      used only through LR_FRAME := lr_frame_ok, LR_VM := lr_vm_ok, l.452-453) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** R4: the r2 op (         's sites/ops/Op10_r2.v, adopted by           into DslSpec/ZArmsGen          as
      op_def_push_r2, CHANGES C5; 11-15 Z10 P_dpushO.v l.450) *)
  Hypothesis Z10 : zstepD 10%N = ZArmsGen.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps.
  (** R3 sites (11-15: WD P_dpushO.v l.430; ACCT l.454 = P_infO_lib.acct_from_tailK; the tail P_tails.tail_generic) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  (** 11-15 STAGE (P_dpushO.v l.432, A_stageO.stage_siteP_stmt); sites/du/stage_siteP_stmt_r2.v (         ) *)
  Hypothesis stage_siteP_stmt_r2 : stage_siteP_stmt librep hp.
  (**      the arm_machP field lr_zstrm (a library stream's z_stream lies in a non-scratch arena block); 11-15: from the
      concrete librepP's slot_rep (P_dpushO.v def_slot_lowO10 l.464-492, LibRepP.lux_slot_rep) *)
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (**     sites/du/LibRepCurDef_r2.v (11-15 SDC P_dpushO.v l.445, SDCF l.446, SREP_DEF_ZS_P l.444; the UBSan alignment) *)
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LibRepCur_def_align_r2 : LibRepCur_def_align_r2_stmt librep hp.
  (**       site                           (         's UBSan twin; 11-15 ZD2 P_dpushO.v l.434 composed with the re-files) *)
  Hypothesis deflate_push_site_r2 : deflate_push_site_r2_stmt librep hp.
  (** the handle scan: du/hset_siteA_r2 (11-15 H_hsetP.hsetP_rel + the inlined scan, P_dpushO.v l.23), its first-match premise
      from     sites/LibRepDef_r2.LR_WORDS_APART (11-15 LUX_WORDS10O l.457, LibRepP.lux_words_same) and the arm_machP fields
      lr_kinds / lr_hp_some (   ); the invariant after it by du/minvc_reframe_h_r2 (11-15 A_sitesHP.minvc_reframe_h) *)
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.
  (** the notes (11-15 A_noteGO.note_siteG, used P_dpushO.v l.24; TW l.428,    ) *)
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  (** 11-15 A_reportGO.report_siteGP (used P_dpushO.v l.25) *)
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  (** note_counters (UBSan: a call; 11-15 DU/Sp/A_notecnt.note_counters_siteA) with its cells (11-15 SREP_DEF_ZS_P l.444 ->
          du/LibRepCurDef_r2.LibRepCur_def_cnt_r2); note_msg (11-15 PA_notemsg.note_msg_siteO, P_dpushO.v l.25) with the msg
      cell (    du/LibRepDef2_r2.LR_DEF_MSG) *)
  Hypothesis note_counters_siteA_r2 : note_counters_siteA_r2_stmt.
  Hypothesis LibRepCur_def_cnt_r2 : LibRepCur_def_cnt_r2_stmt librep hp.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
  (** keep + the cursor clear (11-15 KEEP_CUR P_dpushO.v l.439, A_keepcurO_stmt.keep_cur_defO_stmt); du/keep_cur_defO_stmt_r2 *)
  Hypothesis keep_cur_defO_stmt_r2 : keep_cur_defO_stmt_r2_stmt librep hp.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the invariant across a machine-only step (         's U_A11_proof.v l.797 minvc_stepA, after 11-15 PA_fr_lib.minvc_step) *)
  Lemma minvc_stepA : forall F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MINVC F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + 1208) -> mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVC F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. pose proof P_V_OFF_val as EVO.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply PA_fr_lib.wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply PA_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** the core's tail from the deflate call's return (     (4): the Qed split at a call site; the statement is the
      proof state there, its proof the original tactics) *)
  Theorem u10_tail :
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
    forall (SBc2 : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
    forall (sc3 : list byte),
    forall (SBc3 : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
    forall (hl : list byte),
    forall (SB1 : rw_cells psegs m (ac_sp F + 264) [CB 240 hl]),
    forall (loc : list byte),
    forall (SB2 : rw_cells psegs m (ac_sp F + 1152) [CB 56 loc]),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (FRM : frm0 fc),
    forall (LA LBL : list block),
    forall (errv : word),
    forall (V : VAT psegs m (ac_sp F + P_V_OFF) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (BAND : PCONSTS_any F m),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_ok m d LA),
    forall (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m),
    forall (LR : librep m d (pws c) LA LBL),
    forall (ALLOCINJ : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (ps_so st)),
    forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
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
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1312 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + 64 < 2 ^ 31),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    let h1 : list byte := firstn 8 hl in
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    let w264 : Z := zjunk (firstn 8 h1) in
    forall (HN0 : rw_cells psegs m (ac_sp F + 264) [C8 (Z_to_bv 64 w264)]),
    forall (SH2 : rw_cells psegs m (ac_sp F + 272) [CB 232 h2]),
    forall (m1 : mem),
    forall (MU1 : munch [(ac_sp F + 264, ac_sp F + 272)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (HN1 : rw_cells psegs m1 (ac_sp F + 264) [C8 Startup_kit.z64]),
    forall (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (BAND1 : PCONSTS_any F m1),
    forall (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c),
    forall (MC1 : MINVC F d st m1 c),
    forall (PR01 : presP F (winArmP F) m m1),
    forall (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]),
    forall (SC2_1 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]),
    forall (SC3_1 : rw_cells psegs m1 (ac_sp F + 144) [CB 8 sc3]),
    forall (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]),
    forall (SB2_1 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]),
    forall (LA1 LBL1 : list block),
    forall (errv1 : word),
    forall (V1' : VAT psegs m1 (ac_sp F + P_V_OFF) c),
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF1 : vm_wf d),
    forall (BAND1' : PCONSTS_any F m1),
    forall (CH1 : arena_chain psegs m1 (mv_arena c) (d_arena d) LA1),
    forall (SCR1 : scratch_ok m1 d LA1),
    forall (HP1 : RHEAP st (ac_lb F ++ LA1 ++ LBL1) m1),
    forall (LRX1 : librep m1 d (pws c) LA1 LBL1),
    forall (AEF1 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m1 d),
    forall (SO1 : stdout_file m1 (ps_so st)),
    forall (PAY1 : bytes_at psegs m1 (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG1 : bytes_at psegs m1 (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB11 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB21 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB31 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR1 : rw_cells psegs m1 RERRNO [C4 errv1]),
    forall (UP1 : stdout_ptr_cells m1),
    forall (UR1 : prelro_cells0 m1),
    forall (MEMI1 : mem_inv psegs m1),
    forall (ST1' : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (AUX1 : rauxv_ok m1 (ac_ab F)),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : DS),
    forall (st2 : PState),
    forall (o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 : word),
    forall (FR2 : bvmap 5 word),
    forall (fc2 : bv 32),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (FRM2 : frm0 fc2),
    forall (MC2 : MINVC F d2 st2 m2 c2),
    forall (PR2 : presP F (hnWinO_r2 F (ac_sp F + 264)) m1 m2),
    forall (DI2 : dinv d2),
    forall (MF2 : mf 6 d d2),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (PR12 : presP F (winArmP F) m1 m2),
    forall (PR02 : presP F (winArmP F) m m2),
    forall (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]),
    forall (SC2_2 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]),
    forall (SC3_2 : rw_cells psegs m2 (ac_sp F + 144) [CB 8 sc3]),
    forall (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]),
    forall (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]),
    forall (HN2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (PVR : 0 <= pv < 2 ^ 64),
    forall (LA2 LBL2 : list block),
    forall (errv2 : word),
    forall (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c2),
    forall (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 c2),
    forall (WF2 : vm_wf d2),
    forall (BAND2 : PCONSTS_any F m2),
    forall (CH2 : arena_chain psegs m2 (mv_arena c2) (d_arena d2) LA2),
    forall (SCR2 : scratch_ok m2 d2 LA2),
    forall (HP2 : RHEAP st2 (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
    forall (AEF2 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m2 d2),
    forall (SO2 : stdout_file m2 (ps_so st2)),
    forall (PAY2 : bytes_at psegs m2 (ac_pay F) (to_bytes (d_prog d2))),
    forall (CFG2 : bytes_at psegs m2 (ac_cfg F) (to_bytes (d_cfg d2))),
    forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR2 : rw_cells psegs m2 RERRNO [C4 errv2]),
    forall (UP2 : stdout_ptr_cells m2),
    forall (UR2 : prelro_cells0 m2),
    forall (MEMI2 : mem_inv psegs m2),
    forall (ST2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (AUX2 : rauxv_ok m2 (ac_ab F)),
    forall (T1 : zt_in_ok (d_t d2) = true),
    forall (T2 : zt_out_ok (d_t d2) = true),
    forall (T3 : zt_dict_ok (d_t d2) = true),
    forall (T4 : zt_win_ok (d_t d2) = true),
    forall (LA0 : list block),
    forall (p1 p2 p3 p4 : bptr),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SCC : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]),
    forall (J1 : rw_cells psegs m2 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
    forall (J2 : rw_cells psegs m2 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
    forall (J3 : rw_cells psegs m2 (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
    forall (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)),
    forall (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)),
    forall (C1 : 0 < A1),
    forall (C2 : A1 mod 16 = 0),
    forall (C3 : 0 <= 8208),
    forall (C4' : A1 + 8208 <= ATOP),
    forall (C5 : A1 + 8208 <= 65536 ∨ 458752 <= A1),
    forall (D1 : 0 < A2),
    forall (D2 : A2 mod 16 = 0),
    forall (D3 : 0 <= 16400),
    forall (D4' : A2 + 16400 <= ATOP),
    forall (D5 : A2 + 16400 <= 65536 ∨ 458752 <= A2),
    forall (CI2 : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO2 : rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    let w144 : Z := zjunk (firstn 8 sc3) in
    forall (SC3w : rw_cells psegs m2 (ac_sp F + 144) [C8 (Z_to_bv 64 w144)]),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + 144, ac_sp F + 152)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (MI3 : mem_inv psegs m3),
    forall (W3 : rw_cells psegs m3 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]),
    forall (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (BAND3 : PCONSTS_any F m3),
    forall (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2),
    forall (MC3 : MINVC F d2 st2 m3 c2),
    forall (PR23 : presP F (winArmP F) m2 m3),
    forall (PR03 : presP F (winArmP F) m m3),
    forall (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 48 scr]),
    forall (SC2_3 : rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]),
    forall (SH2_3 : rw_cells psegs m3 (ac_sp F + 272) [CB 232 h2]),
    forall (HN3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (SB2_3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]),
    forall (CI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (MC4 : MINVC F d3 st2 m4 c3),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (K23 : PA_model.dkeep d2 d3),
    forall (MF23 : mf 0 d2 d3),
    forall (DI3 : dinv d3),
    forall (ILEN : zlength inb <= 8192),
    forall (IBY : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (INB4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)),
    forall (MU4 : munch [(ac_sp F + P_V_OFF + 16, ac_sp F + P_V_OFF + 24); (ac_sp F + P_V_OFF + 168, ac_sp F + P_V_OFF + 176); (A1 + 16, A1 + 16 + 8192); (ac_sp F - 96, ac_sp F)] m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (PR34 : presP F (winVP F) m3 m4),
    forall (PWS3 : pws c3 = pws c2),
    forall (J3P : d_prog d3 = d_prog d2),
    forall (J3C : d_cfg d3 = d_cfg d2),
    forall (J3F : d_fe d3 = d_fe d2),
    forall (J3H : d_h d3 = d_h d2),
    forall (J3T : d_t d3 = d_t d2),
    forall (J3A : d_arena d3 = d_arena d2),
    forall (J3B : d_blocks d3 = d_blocks d2),
    forall (J3S : d_sched32 d3 = d_sched32 d2),
    forall (J3N : d_alloc_n d3 = d_alloc_n d2),
    forall (J3OB : d_out_bytes d3 = d_out_bytes d2),
    forall (J3OW : d_out_written d3 = d_out_written d2),
    forall (J3DG : d_digest d3 = d_digest d2),
    forall (J3TE : d_terse d3 = d_terse d2),
    forall (PC3 : d_pc d3 <= d_fe d3),
    forall (NINR : 0 <= zlength inb <= 8192),
    forall (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]),
    forall (SC2_4 : rw_cells psegs m4 (ac_sp F + 64) [CB 32 sc2]),
    forall (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]),
    forall (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (SB2_4 : rw_cells psegs m4 (ac_sp F + 1152) [CB 56 loc]),
    forall (W4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]),
    forall (CI4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (LA4 LBL4 : list block),
    forall (errv4 : word),
    forall (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3),
    forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF4 : vm_wf d3),
    forall (BAND4 : PCONSTS_any F m4),
    forall (CH4 : arena_chain psegs m4 (mv_arena c3) (d_arena d3) LA4),
    forall (SCR4 : scratch_ok m4 d3 LA4),
    forall (HP4 : RHEAP st2 (ac_lb F ++ LA4 ++ LBL4) m4),
    forall (LR4 : librep m4 d3 (pws c3) LA4 LBL4),
    forall (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 d3),
    forall (SO4 : stdout_file m4 (ps_so st2)),
    let P3 : list byte := to_bytes (d_prog d3) in
    forall (PAY4 : bytes_at psegs m4 (ac_pay F) P3),
    forall (CFG4 : bytes_at psegs m4 (ac_cfg F) (to_bytes (d_cfg d3))),
    forall (IB14 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4]),
    forall (UP4 : stdout_ptr_cells m4),
    forall (UR4 : prelro_cells0 m4),
    forall (MEMI4 : mem_inv psegs m4),
    forall (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_ok m4 (ac_ab F)),
    forall (WFC4 : vmc_wf c3),
    forall (PRE4 : u8_pre (ac_sp F + P_V_OFF) c3 P3),
    forall (PPOS4 : 0 < ac_pay F),
    forall (PTOP4 : ac_pay F + zlength (d_prog d3) <= ATOP),
    forall (G1 : mv_prog c3 = ac_pay F),
    forall (G2 : mv_prog_len c3 = zlength (d_prog d3)),
    forall (G3 : mv_pc c3 = d_pc d3),
    forall (G4 : mv_op_off c3 = d_op_off d3),
    forall (G5 : mv_frame_end c3 = d_fe d3),
    forall (Grest : mv_cfg c3 = ac_cfg F ∧ mv_cfg_len c3 = zlength (d_cfg d3) ∧ mv_repeats c3 = d_repeats d3 ∧ mv_terse c3 = zb (d_terse d3) ∧ mv_step_max c3 = d_step_max d3 ∧ mv_budget c3 = d_budget d3 ∧ mv_steps c3 = d_steps d3 ∧ mv_n_ok c3 = d_n_ok d3 ∧ mv_n_liberr c3 = d_n_liberr d3 ∧ mv_n_skip c3 = d_n_skip d3 ∧ mv_saw_liberr c3 = zb (d_saw_liberr d3) ∧ mv_last_rc c3 = d_last_rc d3 ∧ mv_n_chk c3 = d_n_chk d3 ∧ mv_n_fail c3 = d_n_fail d3 ∧ mv_failed c3 = zb (d_failed d3) ∧ mv_alloc_base c3 = d_alloc_base d3 ∧ mv_out_bytes c3 = d_out_bytes d3 ∧ mv_out_written c3 = d_out_written d3 ∧ mv_digest c3 = d_digest d3 ∧ mv_rng c3 = d_rng d3 ∧ mv_live c3 = d_live d3 ∧ hs_rel hp (d_h d3) (mv_h c3) ∧ mv_bits c3 = d_bits d3 ∧ mv_nbits c3 = d_nbits d3),
    let ocN : N := (A26D.boundedD SC_OUT d3).1 in
    let d4 : DS := (A26D.boundedD SC_OUT d3).2 in
    forall (d5 : DS),
    let b2 : Z := u8_val (v8 (v8 c3)) P3 in
    forall (EU5 : A26D.u8D d4 = (b2, d5)),
    let b0 : Z := u8_val c3 P3 in
    let b1 : Z := u8_val (v8 c3) P3 in
    forall (cap : Z),
    forall (ECAP : cap = (b0 + 256 * b1) mod 16385),
    forall (OCV : Z.of_N ocN = cap),
    let c5 : vmc := v8 (v8 (v8 c3)) in
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5 : vm_wf d5),
    forall (KD35 : PA_model.dkeep d3 d5),
    forall (PS5 : PA_model.prstep d3 d5),
    forall (E5P : d_prog d5 = d_prog d3),
    forall (E5C : d_cfg d5 = d_cfg d3),
    forall (E5F : d_fe d5 = d_fe d3),
    forall (E5H : d_h d5 = d_h d3),
    forall (E5T : d_t d5 = d_t d3),
    forall (E5A : d_arena d5 = d_arena d3),
    forall (E5B : d_blocks d5 = d_blocks d3),
    forall (E5S : d_sched32 d5 = d_sched32 d3),
    forall (E5N : d_alloc_n d5 = d_alloc_n d3),
    forall (E5OB : d_out_bytes d5 = d_out_bytes d3),
    forall (E5OW : d_out_written d5 = d_out_written d3),
    forall (E5DG : d_digest d5 = d_digest d3),
    forall (E5TE : d_terse d5 = d_terse d3),
    forall (MF35 : mf 0 d3 d5),
    forall (PC5 : d_pc d5 <= d_fe d5),
    forall (DI5 : dinv d5),
    forall (MF05 : mf 6 d d5),
    forall (B0R : 0 <= b0 < 256),
    forall (B1R : 0 <= b1 < 256),
    forall (B2R : 0 <= b2 < 256),
    forall (CAPR : 0 <= cap <= 16384),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (ECALL : deflate_gm (hd_lookup (zt_heads (d_t d5)) (ds_gzhead ds)) ds {| zc_input := inb; zc_avail_out := cap; zc_strm := z |} (b2 mod 7) = (ds', zr)),
    forall (m5 : mem),
    forall (y11 y12 y13 : word),
    forall (V5 : VAT psegs m5 (ac_sp F + 504) c5),
    forall (PB5 : u8ro psegs m5 (mv_prog c3) P3),
    forall (MU5 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (MI5 : mem_inv psegs m5),
    forall (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (BAND5 : PCONSTS_any F m5),
    forall (MC5 : MINVC F d5 st2 m5 c5),
    forall (PR45 : presP F (winArmP F) m4 m5),
    forall (S0_5 : rw_cells psegs m5 (ac_sp F) [CB 48 scr]),
    forall (SC2_5 : rw_cells psegs m5 (ac_sp F + 64) [CB 32 sc2]),
    forall (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]),
    forall (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (SB2_5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 56 loc]),
    forall (W5 : rw_cells psegs m5 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]),
    forall (CI5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)),
    forall (PWS5 : nthN slot (pws c5) 0 = pv),
    forall (PVP' : 0 < pv),
    forall (PVT : pv + 112 <= ATOP),
    forall (ni ai no ao : word),
    forall (NI5 : rw_cells psegs m5 pv [C8 ni]),
    forall (AI5 : rw_cells psegs m5 (pv + 8) [C4 ai]),
    forall (NO5 : rw_cells psegs m5 (pv + 24) [C8 no]),
    forall (AO5 : rw_cells psegs m5 (pv + 32) [C4 ao]),
    forall (PVAL : pv mod 8 = 0),
    forall (LA5 LBL5 : list block),
    forall (errv5 : word),
    forall (V5' : VAT psegs m5 (ac_sp F + P_V_OFF) c5),
    forall (REL5' : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF5' : vm_wf d5),
    forall (BAND5' : PCONSTS_any F m5),
    forall (CH5 : arena_chain psegs m5 (mv_arena c5) (d_arena d5) LA5),
    forall (SCR5 : scratch_ok m5 d5 LA5),
    forall (HP5 : RHEAP st2 (ac_lb F ++ LA5 ++ LBL5) m5),
    forall (LR5 : librep m5 d5 (pws c5) LA5 LBL5),
    forall (AEF5 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d5),
    forall (SO5 : stdout_file m5 (ps_so st2)),
    forall (PAY5 : bytes_at psegs m5 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFG5 : bytes_at psegs m5 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (IB15 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (IB35 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR5 : rw_cells psegs m5 RERRNO [C4 errv5]),
    forall (UP5 : stdout_ptr_cells m5),
    forall (UR5 : prelro_cells0 m5),
    forall (MEMI5 : mem_inv psegs m5),
    forall (ST5' : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : rauxv_ok m5 (ac_ab F)),
    forall (sp5 : bptr),
    forall (SA5 St5 : Z),
    forall (INS5 : In (sp5, SA5, St5) (lib_arena LA5)),
    forall (SA5a : SA5 + 16 <= pv),
    forall (SA5b : pv + 112 <= SA5 + St5),
    forall (Q1 : 0 < SA5),
    forall (Q2 : SA5 mod 16 = 0),
    forall (Q3 : 0 <= St5),
    forall (Q4 : SA5 + St5 <= ATOP),
    forall (Q5 : SA5 + St5 <= 65536 ∨ 458752 <= SA5),
    forall (PVI : pv + 112 <= 65536 ∨ 458752 <= pv),
    forall (PV40 : pv + 40 <= 2 ^ 64),
    forall (PVS : pv + 40 <= PDSL_STATICS ∨ PDSL_STATICS + 88 <= pv),
    forall (SIN5 : 0 <= A1 + 16 < 2 ^ 64),
    forall (SOUT5 : 0 <= A2 + 16 < 2 ^ 64),
    forall (NIN5 : 0 <= zlength inb < 2 ^ 64),
    forall (m6 : mem),
    forall (y12' y13' y14' : word),
    forall (MU6 : munch [(pv, pv + 12); (pv + 24, pv + 36)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (MI6 : mem_inv psegs m6),
    forall (NI6 : rw_cells psegs m6 pv [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (AI6 : rw_cells psegs m6 (pv + 8) [C4 (Z_to_bv 64 (zlength inb))]),
    forall (NO6 : rw_cells psegs m6 (pv + 24) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (AO6 : rw_cells psegs m6 (pv + 32) [C4 (Z_to_bv 64 cap)]),
    forall (MC6 : MINVC F d5 st2 m6 c5),
    forall (T15 : zt_in_ok (d_t d5) = true),
    forall (T25 : zt_out_ok (d_t d5) = true),
    forall (T35 : zt_dict_ok (d_t d5) = true),
    forall (T45 : zt_win_ok (d_t d5) = true),
    forall (LA05 : list block),
    forall (q1' q2' q3' q4' : bptr),
    forall (B3 B4 : Z),
    forall (k1 k2 k3 : list byte),
    forall (K15 : rw_cells psegs m5 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) k1]),
    forall (K25 : rw_cells psegs m5 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) k2]),
    forall (ELA5 : LA5 = LA05 ++ [(q4', B4, 32784); (q3', B3, 32784); (q2', A2, 16400); (q1', A1, 8208)]),
    forall (SCC5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]),
    forall (K35 : rw_cells psegs m5 (B3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) k3]),
    forall (IQ1 : In (q1', A1, 8208) (ac_lb F ++ LA5 ++ LBL5)),
    forall (IQ2 : In (q2', A2, 16400) (ac_lb F ++ LA5 ++ LBL5)),
    forall (R12 : A1 mod 16 = 0),
    forall (R11 : 0 < A1),
    forall (R13 : 0 <= 8208),
    forall (R15 : A1 + 8208 <= 65536 ∨ 458752 <= A1),
    forall (R14 : A1 + 8208 <= ATOP),
    forall (R22 : A2 mod 16 = 0),
    forall (R21 : 0 < A2),
    forall (R23 : 0 <= 16400),
    forall (R25 : A2 + 16400 <= 65536 ∨ 458752 <= A2),
    forall (R24 : A2 + 16400 <= ATOP),
    forall (TL5 : scr_tail LA5 = [(q3', B3, 32784); (q2', A2, 16400); (q1', A1, 8208)]),
    forall (SEPz1 : SA5 + St5 <= A1 ∨ A1 + 8208 <= SA5),
    forall (SEPz2 : SA5 + St5 <= A2 ∨ A2 + 16400 <= SA5),
    forall (INB6 : bytes_at psegs m6 (A1 + 16) (to_bytes inb)),
    forall (CI6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (LA6 LBL6 : list block),
    forall (errv6 : word),
    forall (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c5),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF6 : vm_wf d5),
    forall (BAND6 : PCONSTS_any F m6),
    forall (CH6 : arena_chain psegs m6 (mv_arena c5) (d_arena d5) LA6),
    forall (SCR6 : scratch_ok m6 d5 LA6),
    forall (HP6 : RHEAP st2 (ac_lb F ++ LA6 ++ LBL6) m6),
    forall (LR6 : librep m6 d5 (pws c5) LA6 LBL6),
    forall (AEF6 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m6 d5),
    forall (SO6 : stdout_file m6 (ps_so st2)),
    forall (PAY6 : bytes_at psegs m6 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFG6 : bytes_at psegs m6 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO [C4 errv6]),
    forall (UP6 : stdout_ptr_cells m6),
    forall (UR6 : prelro_cells0 m6),
    forall (MEMI6 : mem_inv psegs m6),
    forall (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)),
    forall (AUX6 : rauxv_ok m6 (ac_ab F)),
    forall (NL6 : MemInvPcNL hp F d5 st2 m6 c5 LA6 LBL6 errv6),
    forall (RA6 : bv_unsigned (Z_to_bv 64 U10_RET_DEFLATE) mod 2 = 0),
    forall (CUR6 : zs_curwR m6 (nthN slot (pws c5) 0) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 cap)),
    forall (FLR6 : 0 <= b2 mod 7 <= 6),
    forall (ILN6 : zlength inb <= 8192),
    forall (SIN6 : 0 <= A1 + 16 < 2 ^ 64),
    forall (SOUT6 : 0 <= A2 + 16 < 2 ^ 64),
    forall (m7 : mem),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (fc7 : bv 32),
    forall (FRM7 : frm0 fc7),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (CONS : 0 <= zr_consumed zr <= zlength inb),
    forall (OUTL : 0 <= zlength (zr_output zr) <= cap),
    forall (OUTB : Forall (λ b : Z, 0 <= b < 256) (zr_output zr)),
    forall (NL7 : MemInvPcNL hp F d5 st2 m7 c5 LA6 LBL6 errv6),
    forall (LR7 : librep m7 (sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |})) (pws c5) LA6 LBL6),
    forall (CUR7 : zs_curwR m7 (nthN slot (pws c5) 0) (Z_to_bv 64 (A1 + 16 + zr_consumed zr)) (Z_to_bv 64 (zlength inb - zr_consumed zr)) (Z_to_bv 64 (A2 + 16 + zlength (zr_output zr))) (Z_to_bv 64 (cap - zlength (zr_output zr)))),
    forall (OUT7 : bytes_at psegs m7 (A2 + 16) (to_bytes (zr_output zr))),
    forall (CI7 : rw_cells psegs m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]),
    forall (CO7 : rw_cells psegs m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (PR67 : presP F (λ _ : Z, False) m6 m7),
    forall (V7 : VAT psegs m7 (ac_sp F + P_V_OFF) c5),
    forall (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c5),
    forall (WF7 : vm_wf d5),
    forall (BAND7 : PCONSTS_any F m7),
    forall (CH7 : arena_chain psegs m7 (mv_arena c5) (d_arena d5) LA6),
    forall (SCR7 : scratch_ok m7 d5 LA6),
    forall (HP7 : RHEAP st2 (ac_lb F ++ LA6 ++ LBL6) m7),
    forall (AEF7 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 d5),
    forall (SO7 : stdout_file m7 (ps_so st2)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog d5))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg d5))),
    forall (IB17 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg d5) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO [C4 errv6]),
    forall (UP7 : stdout_ptr_cells m7),
    forall (UR7 : prelro_cells0 m7),
    forall (MEMI7 : mem_inv psegs m7),
    forall (ST7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (AUX7 : rauxv_ok m7 (ac_ab F)),
    forall (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    forall (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]),
    evt psegs (λ ms' : machine_state, implM psegs ((ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED);;; znote ps_so set_so_ps (s "def_push wb=" ++ sdecZ (WB_OF hnv) ++ s " flush=" ++ sdecZ (b2 mod 7) ++ s " in=" ++ udecZ (zlength inb) ++ s " cap=" ++ udecZ cap ++ s " rc=" ++ sdecZ (zr_rc zr) ++ s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;; zreport ps_so set_so_ps (s "def_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr);;; ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; keepD raw_malloc raw_free K_ZBUF (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d5) st2 (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 10) r.1 r.2) st' (arm_postP librep hp F 10 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 U10_RET_DEFLATE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 b0) (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 cap) (Z_to_bv 64 (b2 mod 7)) (Z_to_bv 64 pv) (Z_to_bv 64 (U10_FLUSHES + 4 * (b2 mod 7))) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) t3' t4' t5' t6') FR2 (Z_to_bv 64 U10_RET_DEFLATE) fc7 None m7 (seg_rom psegs)).
  Proof.
    intros F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SBc2 sc3 SBc3 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB AL AH RM1 RM2 RM3 h1 h2 w264 HN0 SH2 m1 MU1 WM1 MI1 HN1 ST1 BAND1 V1 MC1 PR01 S0_1 SC2_1 SC3_1 SH2_1 SB2_1 LA1 LBL1 errv1 V1' REL1 WF1 BAND1' CH1 SCR1 HP1 LRX1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 MEMI1 ST1' AUX1 slot hnv z ds d2 st2 o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR2 fc2 m2 c2 pv FRM2 MC2 PR2 DI2 MF2 PVP SLT HNR NTH2 PWS2 PR12 PR02 S0_2 SC2_2 SC3_2 SH2_2 SB2_2 HN2 PVR LA2 LBL2 errv2 V2 REL2 WF2 BAND2 CH2 SCR2 HP2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 MEMI2 ST2 AUX2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1 IN2 C1 C2 C3 C4' C5 D1 D2 D3 D4' D5 CI2 CO2 w144 SC3w m3 MU3 WM3 MI3 W3 ST3 BAND3 V3 MC3 PR23 PR03 S0_3 SC2_3 SH2_3 HN3 SB2_3 CI3 CO3 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m4 c3 MC4 EH3 EA3 K23 MF23 DI3 ILEN IBY INB4 MU4 WM4 PR34 PWS3 J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE PC3 NINR S0_4 SC2_4 SH2_4 HN4 SB2_4 W4 CI4 CO4 LA4 LBL4 errv4 V4 REL4 WF4 BAND4 CH4 SCR4 HP4 LR4 AEF4 SO4 P3 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 MEMI4 ST4 AUX4 WFC4 PRE4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest ocN d4 d5 b2 EU5 b0 b1 cap ECAP OCV c5 REL5 WF5 KD35 PS5 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE MF35 PC5 DI5 MF05 B0R B1R B2R CAPR ds' zr ECALL m5 y11 y12 y13 V5 PB5 MU5 WM5 MI5 ST5 BAND5 MC5 PR45 S0_5 SC2_5 SH2_5 HN5 SB2_5 W5 CI5 CO5 NTH5 HPS5 PWS5 PVP' PVT ni ai no ao NI5 AI5 NO5 AO5 PVAL LA5 LBL5 errv5 V5' REL5' WF5' BAND5' CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 MEMI5 ST5' AUX5 sp5 SA5 St5 INS5 SA5a SA5b Q1 Q2 Q3 Q4 Q5 PVI PV40 PVS SIN5 SOUT5 NIN5 m6 y12' y13' y14' MU6 WM6 MI6 NI6 AI6 NO6 AO6 MC6 T15 T25 T35 T45 LA05 q1' q2' q3' q4' B3 B4 k1 k2 k3 K15 K25 ELA5 SCC5 K35 IQ1 IQ2 R12 R11 R13 R15 R14 R22 R21 R23 R25 R24 TL5 SEPz1 SEPz2 INB6 CI6 CO6 LA6 LBL6 errv6 V6 REL6 WF6 BAND6 CH6 SCR6 HP6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 MEMI6 ST6 AUX6 NL6 RA6 CUR6 FLR6 ILN6 SIN6 SOUT6 m7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc7 FRM7 RCR CONS OUTL OUTB NL7 LR7 CUR7 OUT7 CI7 CO7 PR67 V7 REL7 WF7 BAND7 CH7 SCR7 HP7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 MEMI7 ST7 AUX7 HN6 HN7.
    (* ==== target_run+0x1570: s1 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED) ==== *)
    eapply (u10_s4 _ (ac_sp F) pv hnv _ m7 FR2 fc7); [exact HNR| exact MEMI7| exact HN7|].
    pose proof (u8_pre_ofA hp F d5 st2 m7 c5 LA6 LBL6 AOK V7 REL7 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & _ & _ & _).
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv 256 |}).
    assert (HN256 : 0 <= Z.lor hnv 256 < 2^64) by exact (lor256_u64O hnv HNR).
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5) h_empty) = h_kind e' -> nthN j (pws c5) 0 <> pv).
    { intros j Hj Hk. rewrite <- PWS5.
      assert (Hjl : (N.to_nat j < length (d_h d5))%nat) by (rewrite (vw_h_len _ WF7); clear - Hj SLT; lia).
      assert (INj : In (nthN j (d_h d5) h_empty) (d_h d5)) by (rewrite nthN_nth; apply nth_In; exact Hjl).
      destruct (LR_KINDS m6 d5 (pws c5) LA6 LBL6 _ LR6 INj) as ((KD & _) & _).
      destruct (KD Hk) as (zj & dsj & Hpj).
      apply (LR_WORDS_APART m6 d5 (pws c5) LA6 LBL6 j slot LR6);
        [clear - Hj SLT; lia| exact SLT| clear - Hj; lia| rewrite Hpj; discriminate| rewrite HPS5; discriminate]. }
    eapply evt_cut.
    { unfold U10_HSET.
      eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d5 c5 slot e' (ac_sp F + 504) pv (Z.lor hnv 256) m7 FR2 fc7);
        [ exact V7 | exact REL7 | exact WF7 | exact WFC7 | clear - A16; Z.div_mod_to_equations; lia | clear - CE ALO AL; lia
        | unfold VSIZE; clear - AAB AB47; lia | exact MEMI7 | exact SLT | exact PWS5 | rewrite NTH5; reflexivity | exact FIRST
        | reflexivity | apply LR_HP_SOME; clear - PVP; lia | clear - PVP; lia | exact HN256 | cbn; unfold K_DEF; lia ]. }
    intros ms8 (y5' & y6' & y7' & y10' & y15' & y16' & y17' & m8 & -> & MU8 & WM8 & MI8 & V8 & REL8 & WFC8 & PWS8).
    rewrite (ret_pc_even U10_RET_HSET) by (unfold U10_RET_HSET; cbn; lia).
    (* ---- the model: hstore slot K_DEF (z', ds') (hn | DEF_USED) ---- *)
    apply evt_done.
    unfold ZArmsGen.hstore. apply implMD_modify_bind.
    change (Z.lor hnv DEF_USED) with (Z.lor hnv 256).
    fold e'.
    set (Dt := sd_h d5 (set_nthN slot (d_h d5) e')) in *.
    set (c6 := VmCells.set_h c5 (set_nth (N.to_nat slot) (mv_h c5) (h_kind e', pv, Z.lor hnv 256))) in *.
    assert (DIt : dinv Dt) by (unfold Dt, e'; apply hstore_dinv; [exact DI5| reflexivity| unfold K_DEF; clear; lia| exact HN256]).
    assert (BAND8 : PCONSTS_any F m8) by band3 BAND7 MU8 WM8.
    assert (ST8 : stk psegs m8 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST7| exact MU8| exact WM8| cbn; unfold P_V_OFF; clear - CE ALO; lia]).
    assert (WB8 : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + P_LOCALS_OFF) [(ac_sp F + 504 + 192, ac_sp F + 504 + 576)])
      by (clear - CE ALO; unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
    assert (LR7' : librep m7 Dt (pws c6) LA6 LBL6) by (rewrite PWS8; exact LR7).
    assert (MC8 : MINVC F Dt st2 m8 c6).
    { exact (minvc_reframe_h_r2 LR_FRAME LR_VM F d5 Dt st2 m7 m8 _ c5 c6 LA6 LBL6 errv6 V7 REL7 WF7 CH7 SCR7 HP7 LR7' AEF7 SO7
               PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 AUX7 AOK BAND8 MU8 WM8 WB8 MI8 ST8 V8 REL8 (di_wf _ DIt) eq_refl
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
    (* ---- the cursor and hn cells at m8 ---- *)
    rewrite PWS5 in CUR7. unfold zs_curwR in CUR7. rewrite ?Z.add_0_r in CUR7. destruct CUR7 as (NI7 & AI7 & NO7 & AO7).
    assert (TR78 : forall A cs, rw_cells psegs m7 A cs -> A + Z.of_nat (cells_size cs) <= ac_sp F + 504 + 192 -> rw_cells psegs m8 A cs).
    { intros A cs H HX. eapply rw_cells_transport; [exact H| exact MU8| exact WM8| cbn; clear - HX; lia]. }
    assert (AI8 : rw_cells psegs m8 (pv + 8) [C4 (Z_to_bv 64 (zlength inb - zr_consumed zr))]) by (apply TR78; [exact AI7| cbn; clear - PVT CE ALO AL; lia]).
    assert (AO8 : rw_cells psegs m8 (pv + 32) [C4 (Z_to_bv 64 (cap - zlength (zr_output zr)))]) by (apply TR78; [exact AO7| cbn; clear - PVT CE ALO AL; lia]).
    assert (HN8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply TR78; [exact HN7| cbn; clear; lia]).
    assert (CAP31 : cap < 2^31) by (clear - CAPR; lia).
    assert (AOR : 0 <= cap - zlength (zr_output zr) <= cap) by (clear - OUTL; lia).
    assert (AIR : 0 <= zlength inb - zr_consumed zr < 2^32) by (clear - CONS ILN6; lia).
    assert (FL7 : 0 <= b2 mod 7 < 7) by (clear - FLR6; lia).
    (* ==== target_run+0x1590: the null test ; the note's arguments ; produced ; dsl_note ==== *)
    apply implM_prefix'.
    eapply (u10_s5 _ (ac_sp F) pv hnv (zlength inb) cap (cap - zlength (zr_output zr)) (zlength inb - zr_consumed zr) (b2 mod 7)
              _ _ m8 FR2 fc7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HNR (proj1 PVP) PV40 AOR CAP31 AIR FL7 MI8
              (rw_cells_C8_CB10 _ _ _ HN8) AI8 AO8).
    replace (cap - (cap - zlength (zr_output zr))) with (zlength (zr_output zr)) by (clear; lia).
    apply evt_done.
    (* ---- the model: the push line (note_siteG_r2, sp = SPF, frame []) ---- *)
    rewrite (wb_of_modO hnv) by (clear - HNR; lia).
    change (s"def_push wb=" ++ sdecZ (hnv mod 256 - 64) ++ s" flush=" ++ sdecZ (b2 mod 7) ++ s" in=" ++ udecZ (zlength inb)
            ++ s" cap=" ++ udecZ cap ++ s" rc=" ++ sdecZ (zr_rc zr) ++ s" left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl)
      with (push_lineO (hnv mod 256 - 64) (b2 mod 7) (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)).
    assert (WBR : -2^31 <= hnv mod 256 - 64 < 2^31) by (clear - HNR; pose proof (Z.mod_pos_bound hnv 256 ltac:(lia)); lia).
    assert (FLR7 : -2^31 <= b2 mod 7 < 2^31) by (clear - FL7; lia).
    assert (NINR' : 0 <= zlength inb < 2^64) by (clear - NINR; lia).
    assert (CAPR' : 0 <= cap < 2^64) by (clear - CAPR; lia).
    assert (AIR' : 0 <= zlength inb - zr_consumed zr < 2^64) by (clear - AIR; lia).
    assert (OB8 : d_out_bytes Dt + 239 < 2^63).
    { change (d_out_bytes Dt) with (d_out_bytes d5). pose proof (mf_out_bytes _ _ _ MF05) as OBX. clear - OBX RM3. lia. }
    eapply implMD_bind.
    { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) Dt st2 m8 c6 ZF_def_push_wb _
                [PA_i (hnv mod 256 - 64); PA_i (b2 mod 7); PA_lu (zlength inb); PA_lu cap; PA_i (zr_rc zr); PA_lu (zlength inb - zr_consumed zr)]
                U10_FMT_PUSH [] []).
      - exact AOK.
      - exact MC8.
      - apply rw_cells_nil17. clear - AAB AB47 CE ALO AL. lia.
      - cbn. clear. lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2. clear - CE ALO. lia.
      - cbn [u64s]. apply bytes_at_nil. clear - AAB AB47 CE ALO AL. lia.
      - vm_compute. reflexivity.
      - cbn [args_static_r2 arg_static_r2 app].
        split; [split; [exact WBR| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O]|].
        split; [split; [exact FLR7| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O]|].
        split; [split; [exact NINR'| apply unsigned_lit; exact NINR']|].
        split; [split; [exact CAPR'| apply unsigned_lit; exact CAPR']|].
        split; [split; [exact RCR| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32O]|].
        split; [split; [exact AIR'| apply unsigned_lit; exact AIR']| exact I].
      - unfold push_lineO, nl. apply zline_def_push; assumption.
      - vm_compute. reflexivity.
      - apply push_lineO_len.
      - apply push_lineO_bytes.
      - cbv [ZIface.zlength Prelim.zlength length Z.of_nat]. clear. lia.
      - exact OB8.
      - exact FRM7. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    rewrite (ret_pc_even U10_RET_NOTE) by (unfold U10_RET_NOTE; cbn; lia).
    set (l9 := push_lineO _ _ _ _ _ _) in *.
    assert (LL9 : 1 <= zlength l9 <= 239) by (subst l9; apply push_lineO_len).
    set (d9 := vnote_d_r2 true l9 Dt) in *.
    set (c9 := vnote_vmc_f_r2 true l9 c6 (zlength l9) (vnote_emitted_r2 c6 (zlength l9))) in *.
    (* ---- sc_out's cell and the output bytes at m9 ---- *)
    assert (CO8 : rw_cells psegs m8 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]) by (apply TR78; [exact CO7| unfold PDSL_STATICS; cbn; clear - CE ALO AL; lia]).
    assert (CO9 : rw_cells psegs m9 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO8| exact MU9| exact WM9|]. unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL. lia. }
    assert (OUT9 : bytes_at psegs m9 (A2 + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT7| exact MU8|]| exact MU9|].
      - rewrite to_bytes_length. cbn. unfold ZIface.zlength, Prelim.zlength in OUTL. clear - OUTL CAPR D1 D4' CE ALO AL. lia.
      - rewrite to_bytes_length. unfold noteW_G_r2, P_V_OFF. cbn. unfold ZIface.zlength, Prelim.zlength in OUTL. clear - OUTL CAPR D1 D4' D5 CE ALO AL. lia. }
    pose proof MC9 as (LA9 & LBL9 & errv9 & V9 & REL9 & WF9 & BAND9 & CH9 & SCR9 & HP9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39 & ERR9 & UP9 & UR9 & MEMI9 & ST9 & AUX9).
    (* ==== target_run+0x15d4: dsl_report(V, "def_push", rc, sc_out, produced) ==== *)
    apply implM_prefix'.
    eapply (u10_s6 _ (ac_sp F) (A2 + 16) _ _ m9 FR9 fc9); [exact MEMI9| exact CO9|].
    apply evt_done.
    assert (OB9 : d_out_bytes d9 + 239 < 2^63).
    { pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia)
                    ltac:(change (d_pc Dt) with (d_pc d5); change (d_fe Dt) with (d_fe d5); exact PC5)) as MFv.
      pose proof (mf_out_bytes _ _ _ MFv) as OBv. pose proof (mf_out_bytes _ _ _ MF05) as OBX.
      change (d_out_bytes Dt) with (d_out_bytes d5) in OBv. unfold d9. clear - OBv OBX RM3. lia. }
    eapply implMD_bind.
    { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m9 c9 (s"def_push") (zr_output zr) U10_STR_PUSH
                (A2 + 16) (zr_rc zr) []).
      - exact AOK.
      - exact MC9.
      - apply rw_cells_nil17. clear - AAB AB47 CE ALO AL. lia.
      - cbn. clear. lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2. clear - CE ALO. lia.
      - vm_compute. reflexivity.
      - cbn. clear. lia.
      - exact RCR.
      - exact OUTB.
      - exact OUT9.
      - clear - D1. lia.
      - cbv [ZIface.zlength Prelim.zlength] in OUTL |- *. clear - OUTL CAPR D1 D4' AL AH. lia.
      - exact OB9.
      - exact FRM9. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & f12 & f13 & f14 & FR10 & fc10 & m10 & -> & FRM10 & Ed10 & MC10 & FRc10 & PR10 & MU10 & WM10).
    cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
    rewrite (ret_pc_even U10_RET_REPORT) by (unfold U10_RET_REPORT; cbn; lia).
    set (l10 := firstn 239 (report_line _ _ _)) in *.
    assert (LL10 : zlength l10 <= 239) by (subst l10; unfold ZIface.zlength, Prelim.zlength; rewrite firstn_length; clear; lia).
    set (d10 := vnote_d_r2 true l10 d9) in *.
    set (c10 := vnote_vmc_f_r2 true l10 c9 (zlength l10) (vnote_emitted_r2 c9 (zlength l10))) in *.
    (* ---- the stream's slot after hstore and the two notes ---- *)
    assert (HL5 : (N.to_nat slot < length (d_h d5))%nat) by (rewrite (vw_h_len _ WF5); clear - SLT; lia).
    assert (NTHt : nthN slot (d_h Dt) h_empty = e') by (unfold Dt; cbn [d_h sd_h]; apply A_sitesHP.nthN_set_nthN_same; exact HL5).
    assert (NTH10 : nthN slot (d_h d10) h_empty = e') by (unfold d10, d9; rewrite !vnote_d_hU10; exact NTHt).
    assert (HPS10 : h_p (nthN slot (d_h d10) h_empty) = Some (ZO_def (zr_strm zr) ds')) by (rewrite NTH10; reflexivity).
    assert (PWS10 : nthN slot (pws c10) 0 = pv) by (change (pws c10) with (pws c6); rewrite PWS8; exact PWS5).
    pose proof (LibRepCur_def_cnt_r2 F d10 st10 m10 c10 slot (zr_strm zr) ds' AOK MC10 SLT HPS10) as CNT10. rewrite PWS10 in CNT10.
    assert (PC9 : d_pc d9 <= d_fe d9) by (unfold d9; apply vnote_d_pcfeU10; exact PC5).
    assert (OB10 : d_out_bytes d10 + 239 < 2^63).
    { assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
      pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia) PCt) as MFw. pose proof (mf_out_bytes _ _ _ MFw) as OBw.
      change (d_out_bytes Dt) with (d_out_bytes d5) in OBw.
      pose proof (PA_model.vnote_d_mf true l10 d9 LL10 PC9) as MFv. pose proof (mf_out_bytes _ _ _ MFv) as OBv.
      pose proof (mf_out_bytes _ _ _ MF05) as OBX.
      unfold d10. fold d9 in OBw. clear - OBv OBw OBX RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
    (* ==== target_run+0x15f0: note_counters(V, s) ==== *)
    apply implM_prefix'. eapply (u10_s7 _ (ac_sp F) pv m10 FR10 fc10). apply evt_done.
    eapply implMD_bind.
    { eapply (note_counters_siteA_r2 librep hp LR_FRAME LR_VM TW F d10 st10 m10 c10 (zr_strm zr) pv);
        [ exact AOK | exact MC10 | exact CNT10 | exact PVAL | clear - PVP; lia | clear - PVT CE; lia | exact OB10 | exact FRM10 ]. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11 & FRc11 & PR11 & MU11 & WM11).
    cbn [snd] in Ed11. subst d11. cbn [snd] in MC11.
    rewrite (ret_pc_even U10_RET_COUNTERS) by (unfold U10_RET_COUNTERS; cbn; lia).
    change (s"  tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ s" tout=" ++ udecZ (zs_total_out (zr_strm zr)) ++ s" adler="
            ++ DslZlib.hex8 (zs_adler (zr_strm zr)) ++ s" dtype=" ++ sdecZ (zs_data_type (zr_strm zr)) ++ nl)
      with (nc_lineO (zr_strm zr)) in *.
    set (l11 := nc_lineO (zr_strm zr)) in *.
    assert (LL11 : zlength l11 <= 239) by (pose proof (nc_lineO_len (zr_strm zr)) as X; subst l11; clear - X; lia).
    set (d11 := vnote_d_r2 true l11 d10) in *.
    set (c11 := vnote_vmc_f_r2 true l11 c10 (zlength l11) (vnote_emitted_r2 c10 (zlength l11))) in *.
    assert (NTH11 : nthN slot (d_h d11) h_empty = e') by (unfold d11; rewrite vnote_d_hU10; exact NTH10).
    assert (PWS11 : nthN slot (pws c11) 0 = pv) by exact PWS10.
    pose proof MC11 as (LA11 & LBL11 & errv11 & V11 & REL11 & WF11 & BAND11 & CH11 & SCR11 & HP11 & LR11 & AEF11 & SO11 & PAY11 & CFG11 & IB111 & IB211 & IB311 & ERR11 & UP11 & UR11 & MEMI11 & ST11 & AUX11).
    destruct (LR_DEF_MSG m11 d11 (pws c11) LA11 LBL11 slot (zr_strm zr) ds' (Z.lor hnv 256) LR11 SLT NTH11) as (ma & ZM11 & MSG11 & _).
    rewrite PWS11 in MSG11.
    assert (OB11 : d_out_bytes d11 + 239 < 2^63).
    { assert (PC10 : d_pc d10 <= d_fe d10) by (unfold d10; apply vnote_d_pcfeU10; exact PC9).
      pose proof (PA_model.vnote_d_mf true l11 d10 LL11 PC10) as MFv. pose proof (mf_out_bytes _ _ _ MFv) as OBv.
      pose proof (PA_model.vnote_d_mf true l10 d9 LL10 PC9) as MFw. pose proof (mf_out_bytes _ _ _ MFw) as OBw.
      assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
      pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia) PCt) as MFz. pose proof (mf_out_bytes _ _ _ MFz) as OBz.
      change (d_out_bytes Dt) with (d_out_bytes d5) in OBz.
      pose proof (mf_out_bytes _ _ _ MF05) as OBX.
      fold d10 in OBw. fold d9 in OBz. unfold d11. clear - OBv OBw OBz OBX RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. lia. }
    (* ==== target_run+0x15fc: note_msg(V, s) ==== *)
    apply implM_prefix'. eapply (u10_s8 _ (ac_sp F) pv m11 FR11 fc11). apply evt_done.
    eapply implMD_bind.
    { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d11 st11 m11 c11 (zr_strm zr) pv ma);
        [ exact AOK | exact MC11 | exact ZM11 | exact MSG11 | exact PVAL | clear - PVP; lia | clear - PVT CE; lia | exact OB11 | exact FRM11 ]. }
    cbv beta. intros [] d12 st12 ms12 PO12.
    destruct PO12 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR12 & fc12 & m12 & -> & FRM12 & Ed12 & MC12 & FRc12 & PR12' & MU12 & WM12).
    cbn [snd] in Ed12. subst d12. cbn [snd] in MC12.
    rewrite (ret_pc_even U10_RET_MSG) by (unfold U10_RET_MSG; cbn; lia).
    set (l12 := note_msg_siteO_r2.nm_lineP_r2 (zr_strm zr)) in *.
    assert (LL12 : zlength l12 <= 239).
    { subst l12. unfold note_msg_siteO_r2.nm_lineP_r2. destruct (zs_msg (zr_strm zr) =? MSG_NULL).
      - vm_compute. discriminate.
      - unfold ZIface.zlength, Prelim.zlength. rewrite length_firstn. clear. lia. }
    set (d12 := vnote_d_r2 true l12 d11) in *.
    set (c12 := vnote_vmc_f_r2 true l12 c11 (zlength l12) (vnote_emitted_r2 c11 (zlength l12))) in *.
    assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
    assert (PC10 : d_pc d10 <= d_fe d10) by (unfold d10; apply vnote_d_pcfeU10; exact PC9).
    assert (PC11 : d_pc d11 <= d_fe d11) by (unfold d11; apply vnote_d_pcfeU10; exact PC10).
    assert (PC12 : d_pc d12 <= d_fe d12) by (unfold d12; apply vnote_d_pcfeU10; exact PC11).
    assert (NTH12 : nthN slot (d_h d12) h_empty = e') by (unfold d12; rewrite vnote_d_hU10; exact NTH11).
    assert (PWS12 : nthN slot (pws c12) 0 = pv) by exact PWS11.
    assert (DI9 : dinv d9) by (apply PA_model.vnote_d_dinv; [clear - LL9; lia| exact OB8| exact DIt]).
    assert (DI10 : dinv d10) by (apply PA_model.vnote_d_dinv; [exact LL10| exact OB9| exact DI9]).
    assert (DI11 : dinv d11) by (apply PA_model.vnote_d_dinv; [exact LL11| exact OB10| exact DI10]).
    assert (DI12 : dinv d12) by (apply PA_model.vnote_d_dinv; [exact LL12| exact OB11| exact DI11]).
    assert (MF012 : mf 10 d d12).
    { pose proof (mf_sd_hU10 6 d d5 (set_nthN slot (d_h d5) e') MF05) as MF0t. fold Dt in MF0t.
      pose proof (PA_model.vnote_d_mf true l9 Dt ltac:(clear - LL9; lia) PCt) as M9.
      pose proof (PA_model.vnote_d_mf true l10 d9 LL10 PC9) as M10.
      pose proof (PA_model.vnote_d_mf true l11 d10 LL11 PC10) as M11.
      pose proof (PA_model.vnote_d_mf true l12 d11 LL12 PC11) as M12.
      replace 10 with (6 + 1 + 1 + 1 + 1) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF0t| exact M9| lia| lia]| exact M10| lia| lia]| exact M11| lia| lia]| exact M12| lia| lia]. }
    (* ---- sc_out's cell and the output bytes at m12 (the notes write below SPF, in V and in stdout) ---- *)
    assert (TRN : forall (mA mB : mem) A cs, rw_cells psegs mA A cs -> munch (noteW_G_r2 F (ac_sp F)) mA mB -> wmono psegs mA mB ->
                    A = PDSL_STATICS + 16 -> cs = [C8 (Z_to_bv 64 (A2 + 16))] -> rw_cells psegs mB A cs).
    { intros mA mB A cs H MU WM -> ->. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
      unfold noteW_G_r2, PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL. lia. }
    assert (CO12 : rw_cells psegs m12 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply TRN; [eapply TRN; [eapply TRN; [exact CO9| exact MU10| exact WM10| reflexivity| reflexivity]| exact MU11| exact WM11| reflexivity| reflexivity]
                  | exact MU12| exact WM12| reflexivity| reflexivity]. }
    assert (BTN : forall (mA mB : mem), bytes_at psegs mA (A2 + 16) (to_bytes (zr_output zr)) -> munch (noteW_G_r2 F (ac_sp F)) mA mB ->
                    bytes_at psegs mB (A2 + 16) (to_bytes (zr_output zr))).
    { intros mA mB H MU. eapply bytes_at_transport; [exact H| exact MU|].
      rewrite to_bytes_length. unfold noteW_G_r2, P_V_OFF. cbn. unfold ZIface.zlength, Prelim.zlength in OUTL. clear - OUTL CAPR D1 D4' D5 CE ALO AL. lia. }
    assert (OUT12 : bytes_at psegs m12 (A2 + 16) (to_bytes (zr_output zr))) by (apply (BTN m11); [apply (BTN m10); [apply (BTN m9); [exact OUT9| exact MU10]| exact MU11]| exact MU12]).
    pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12 & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
    pose proof SCR12 as (_ & _ & _ & _ & LA012 & r1 & r2 & r3 & r4 & E1 & E2 & E3 & E4 & u1 & u2 & u3 & ELA12 & SCC12 & _ & _ & _).
    assert (IR2 : In (r2, E2, 16400) (ac_lb F ++ LA12 ++ LBL12)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA12; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP12 IR2) as (G21 & G22 & G23 & G24 & G25).
    cbn [blk_addr blk_size fst snd] in G21, G22, G23, G24, G25.
    assert (EE2 : E2 = A2).
    { pose proof (proj1 (rw_cells_app psegs m12 _ [C8 (Z_to_bv 64 (E1 + 16))] [C8 (Z_to_bv 64 (E2 + 16)); C8 (Z_to_bv 64 (E3 + 16)); C8 (Z_to_bv 64 (E4 + 16))]) SCC12) as [_ Y].
      pose proof (proj1 (rw_cells_app psegs m12 _ [C8 (Z_to_bv 64 (E2 + 16))] [C8 (Z_to_bv 64 (E3 + 16)); C8 (Z_to_bv 64 (E4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (E1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ Z' CO12 ltac:(clear - G21 G24 AH AL; lia) ltac:(clear - D1 D4' AH AL; lia)) as EZ.
      clear - EZ. lia. }
    rewrite EE2 in IR2.
    (* ==== target_run+0x1608: keep(V, K_ZBUF, sc_out, produced), then (keep_cur) the cursor clear ==== *)
    apply implM_prefix'. eapply (u10_s9 _ (ac_sp F) (A2 + 16) _ m12 FR12 fc12); [exact MEMI12| exact CO12|]. apply evt_done.
    assert (RAK : bv_unsigned (Z_to_bv 64 U10_RET_KEEP) mod 2 = 0) by (unfold U10_RET_KEEP; rewrite unsigned_lit by (cbn; lia); vm_compute; reflexivity).
    assert (OBS : zlength (zr_output zr) < 2^63) by (clear - OUTL CAPR; lia).
    assert (PB1 : blk_addr (r2, A2, 16400) + 16 <= A2 + 16) by (cbn; clear; lia).
    assert (PB2 : A2 + 16 + zlength (zr_output zr) <= blk_addr (r2, A2, 16400) + blk_size (r2, A2, 16400)) by (cbn; clear - OUTL CAPR; lia).
    eapply implMD_bind.
    { exact (keep_cur_defO_stmt_r2 F d12 st12 m12 c12 LA12 LBL12 errv12 K_ZBUF (zr_output zr) (A2 + 16) (r2, A2, 16400) slot (zr_strm zr) ds'
               (Z.lor hnv 256) pv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR12 fc12
               AOK V12 REL12 WF12 BAND12 CH12 SCR12 HP12 LR12 AEF12 SO12 PAY12 CFG12 IB112 IB212 IB312 ERR12 UP12 UR12 MEMI12 AUX12 ST12
               DI12 PC12 (or_intror eq_refl) OUTB OBS OUT12 IR2 PB1 PB2 RAK FRM12 SLT NTH12 PWS12). }
    cbv beta. intros [] d13 st13 ms13 PO13.
    destruct PO13 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FR13 & fc13 & m13 & c13 & -> & FRM13 & MC13 & PR1213 & DI13 & MF1213
                      & _ & (ni' & ai' & no' & ao' & CUR13) & CLR13).
    cbn [snd] in MC13, DI13, MF1213, CLR13.
    rewrite (ret_pc_even U10_RET_KEEP) by (unfold U10_RET_KEEP; cbn; lia).
    (* ---- the memory steps from m5 on, all with the V window ---- *)
    assert (PRV56 : presP F (winVP F) m5 m6) by exact (presP_curU10 F st2 LA5 LBL5 m5 m6 (sp5, SA5, St5) pv HP5 AOK INS5 SA5a SA5b PVI MU6 WM6).
    assert (PRV67 : presP F (winVP F) m6 m7) by (eapply (presP_weakenO F (fun _ => False)); [intros a []| exact PR67]).
    assert (PRV78 : presP F (winVP F) m7 m8).
    { eapply (presP_arm F st2 LA6 LBL6 m7 m8 _ []); [exact HP7| exact AOK| exact MU8| exact WM8| | intros iv []].
      apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia| apply wpres_nil]. }
    assert (PRV5_12 : presP F (winVP F) m5 m12).
    { eapply presP_trans; [eapply presP_trans; [eapply presP_trans; [eapply presP_trans; [eapply presP_trans; [eapply presP_trans;
        [exact PRV56| exact PRV67]| exact PRV78]| exact PR9]| exact PR10]| exact PR11]| exact PR12']. }
    assert (PRV5_13 : presP F (winVP F) m5 m13) by (eapply presP_trans; [exact PRV5_12| exact PR1213]).
    assert (W13 : rw_cells psegs m13 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]).
    { eapply rw_cells_presP_keepO; [exact W5| exact PRV5_13| clear; lia| cbn; clear - AAB AB47; lia| intros a Ha Y; unfold winVP, P_V_OFF in Y; cbn in Ha; clear - Ha Y; lia]. }
    pose proof MC13 as (LA13 & LBL13 & errv13 & V13 & REL13 & WF13 & BAND13 & CH13 & SCR13 & HP13 & LR13 & AEF13 & SO13 & PAY13 & CFG13 & IB113 & IB213 & IB313 & ERR13 & UP13 & UR13 & MEMI13 & ST13 & AUX13).
    unfold zs_curwR in CUR13. rewrite ?Z.add_0_r in CUR13. destruct CUR13 as (NI13 & AI13 & NO13 & AO13).
    assert (PV40S : pv + 40 <= ac_sp F) by (clear - PVT CE ALO; lia).
    (* ==== target_run+0x161c: the four cursors cleared ; s10 := the result ; the loop registers ; P_ACCT ==== *)
    apply implM_prefix'.
    eapply (u10_s10 _ (ac_sp F) (zr_rc zr) pv (Z_to_bv 64 (Z.of_N 10)) _ _ _ _ m13 FR13 fc13
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 PVP) PV40S RCR MEMI13 (bandB_basis F m13 BAND13) W13
              NI13 AI13 NO13 AO13).
    intros m14 y10 MU14 WM14 MI14 Z0 Z8 Z24 Z32.
    destruct (CLR13 m14) as (MC14 & PR1214).
    { eapply munch_weaken; [| exact MU14]. unfold sub_fp. cbn [outside]. intros q Hq. clear - Hq. lia. }
    { exact WM14. }
    { exact MI14. }
    { unfold zs_curwR. rewrite ?Z.add_0_r. split; [exact Z0| split; [exact Z8| split; [exact Z24| exact Z32]]]. }
    apply evt_done.
    (* ---- the model: ret ; the accounting ---- *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    change (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR) with (push_resO (zr_rc zr)).
    assert (PSCR5 : pscratch F m5).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_5|]. split; [exists sc2; exact SC2_5|].
      split; [eexists; exact (rw_cells_C8_CB10 _ _ _ W5)|]. split; [| exists loc; exact SB2_5].
      eapply rw_band10; [eapply rw_cat10; [exact HN5| exact SH2_5| cbn; clear; lia]| reflexivity]. }
    assert (PRV5_14 : presP F (winVP F) m5 m14) by (eapply presP_trans; [exact PRV5_12| exact PR1214]).
    assert (PSCR14 : pscratch F m14) by exact (pscratch_keepVU10 F m5 m14 AOK PSCR5 PRV5_14).
    assert (PR04 : presP F (winArmP F) m m4) by (eapply presP_trans; [exact PR03| eapply presP_weakenO; [exact (winVP_arm10 F)| exact PR34]]).
    assert (PRA14 : presP F (winArmP F) m m14).
    { eapply presP_trans; [eapply presP_trans; [exact PR04| exact PR45]| eapply presP_weakenO; [exact (winVP_arm10 F)| exact PRV5_14]]. }
    assert (MF013 : mf 10 d d13) by (replace 10 with (10 + 0) by reflexivity; eapply mf_trans; [exact MF012| exact MF1213| lia| lia]).
    assert (AF13 : arm_frame d d13) by (eapply mf_arm_frame; [exact MF013| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RSR : 0 <= push_resO (zr_rc zr) <= 2) by (unfold push_resO; destruct (_ || _)%bool; clear; lia).
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 10%N d d13 m m14 st13 c13 (push_resO (zr_rc zr)) AOK NOK NLE NSK RSR MC14 PSCR14 PRA14 DI13 AF13)
      as (WFC14 & V14 & MEMI14' & SP0' & SPB' & PRIME14 & TK).
    unfold P_ACCT. change (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2944))) with (Z_to_bv 64 P_TAIL_GENERIC).
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c13 FR13 fc13 WFC14 m14 (Z.of_N 10) (push_resO (zr_rc zr)));
      [clear; lia| exact RSR| exact V14| exact PRIME14| exact MEMI14'|].
    eapply TK. exact FRM13.
    Unshelve. all: exact (Z_to_bv 64 0).   (* an unconstrained register witness *)
  Qed.

  Theorem u10_core : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SBc2) & (sc3 & SBc3) & (hl & SB1) & (loc & SB2)). unfold P_S_OFF, P_LOCALS_OFF in SB1, SB2.
    (* ---- the model ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 10%N d) with (zstepD 10%N d).
    rewrite Z10. unfold ZArmsGen.op_def_push_r2.
    unfold arm_regsP. rewrite <- U10_ENTRY_arm. unfold wz in *.
    (* ---- the line band at SPF + 264 as [C8 hn | CB 232] ---- *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SBw.
    (* ==== target_run+0x144c: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (u10_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by band3 BAND MU1 WM1.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_stepA F d d st m m1 _ c c); try first [exact AOK| exact MI| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity].
      unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_armA10 F st LA LBL m m1 _ []); [exact HP| exact AOK| exact MU1| exact WM1| | intros iv []].
      constructor; [cbn; right; right; right; right; left; lia| constructor]. }
    (* the scratch bands' pieces at m1 *)
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]) by tr10 SB0 MU1 WM1.
    assert (SC2_1 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]) by tr10 SBc2 MU1 WM1.
    assert (SC3_1 : rw_cells psegs m1 (ac_sp F + 144) [CB 8 sc3]) by tr10 SBc3 MU1 WM1.
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by tr10 SH2 MU1 WM1.
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]) by tr10 SB2 MU1 WM1.
    (* ==== want_def(V, &hn = SPF + 264) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LRX1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, want_def_mP_r2, P_WANT_DEF_r2, P_V_OFF in WDs.
      unfold U10_WANT_DEF.
      eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LRX1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U10_RET_WD) by (unfold U10_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2) by (eapply presP_weakenO; [exact (hn264_arm10 F)| exact PR2]).
    assert (PR02 : presP F (winArmP F) m m2) by (eapply presP_trans; [exact PR01| exact PR12]).
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]) by kp10 S0_1 PR2.
    assert (SC2_2 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]) by kp10 SC2_1 PR2.
    assert (SC3_2 : rw_cells psegs m2 (ac_sp F + 144) [CB 8 sc3]) by kp10 SC3_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]) by kp10 SH2_1 PR2.
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]) by kp10 SB2_1 PR2.
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    (* ---- the model: t <- zget ---- *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* the statics' sc_in / sc_out cells (the scratch layer) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1) as (C1 & C2 & C3 & C4' & C5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2) as (D1 & D2 & D3 & D4' & D5).
    cbn in C1, C2, C3, C4', C5, D1, D2, D3, D4', D5.
    assert (CIO : rw_cells psegs m2 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] /\ rw_cells psegs m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { pose proof (proj1 (rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCC) as [X Y].
      pose proof (proj1 (rw_cells_app psegs m2 _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      split; [exact X| exact Z']. }
    destruct CIO as [CI2 CO2].
    (* the op-index spill word SPF + 144 as a word *)
    pose proof (rw_cells_cb_words m2 (ac_sp F + 144) [] 1 sc3 [] ltac:(cbn [app]; exact SC3_2)) as SC3w.
    cbn [zcells zjunks app map firstn skipn] in SC3w. set (w144 := zjunk _) in SC3w.
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: DSL_SKIP, the skip exit with s10 = 2 ===== *)
        assert (PV0 : pv = 0) by exact WRES.
        cbv beta iota.
        apply implM_prefix'.
        eapply (u10_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) (Z_to_bv 64 w144) m2 FR2 fc2);
          [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PVR| lia| lia| exact MEMI2| exact CI2| exact CO2| exact SC3w| |
           intros PNZ; exfalso; exact (PNZ PV0)].
        intros _. apply evt_done.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (PSCR2 : pscratch F m2).
        { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_2|]. split; [exists sc2; exact SC2_2|].
          split; [exists sc3; exact SC3_2|]. split; [| exists loc; exact SB2_2].
          eapply rw_band10; [eapply rw_cat10; [exact HN2| exact SH2_2| cbn; lia]| reflexivity]. }
        assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 10%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PR02 DI2 AF2)
          as (WFC2 & V2' & MEMI2' & SP0 & SPB & PRIME2 & TK).
        unfold P_ACCT. change (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2944))) with (Z_to_bv 64 P_TAIL_GENERIC).
        eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m2 (Z.of_N 10) DSL_SKIP);
          [lia| unfold DSL_SKIP; lia| exact V2'| exact PRIME2| exact MEMI2'|].
        eapply TK. exact FRM2. }
    (* ===== want_def gave the stream at pv ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    subst hw.
    rewrite T1, T2. cbn [negb andb].
    (* ==== target_run+0x145c: s10 := 2 ; the NULL tests ; s4 := s ; sd s5,144(sp) ; at stage_bytes's entry ==== *)
    apply implM_prefix'.
    eapply (u10_s1 _ (ac_sp F) pv (A1 + 16) (A2 + 16) (Z_to_bv 64 w144) m2 FR2 fc2);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PVR| lia| lia| exact MEMI2| exact CI2| exact CO2| exact SC3w|
       intros PZ; exfalso; lia| ].
    intros _ m3 MU3 WM3 MI3 W3. apply evt_done.
    assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
    assert (BAND3 : PCONSTS_any F m3) by band3 BAND2 MU3 WM3.
    assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2).
    { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC3 : MINVC F d2 st2 m3 c2).
    { eapply (minvc_stepA F d2 d2 st2 m2 m3 _ c2 c2); try first [exact AOK| exact MC2| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL2| exact WF2| reflexivity].
      unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia. }
    assert (PR23 : presP F (winArmP F) m2 m3).
    { eapply (presP_armA10 F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      constructor; [cbn; right; right; right; left; lia| constructor]. }
    assert (PR03 : presP F (winArmP F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
    assert (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 48 scr]) by tr10 S0_2 MU3 WM3.
    assert (SC2_3 : rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]) by tr10 SC2_2 MU3 WM3.
    assert (SH2_3 : rw_cells psegs m3 (ac_sp F + 272) [CB 232 h2]) by tr10 SH2_2 MU3 WM3.
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by tr10 HN2 MU3 WM3.
    assert (SB2_3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]) by tr10 SB2_2 MU3 WM3.
    assert (CI3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI2| exact MU3| exact WM3|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
    assert (CO3 : rw_cells psegs m3 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO2| exact MU3| exact WM3|]. unfold PDSL_STATICS. cbn. clear - CE ALO AL AH. lia. }
    (* ==== inb <- stage SC_IN K_RAW (du/stage_siteP_stmt_r2, sp = SPF, buffer 0 = sc_in) ==== *)
    eapply implMD_bind.
    { unfold U10_STAGE.
      eapply (stage_siteP_stmt_r2 F d2 st2 m3 c2 (ac_sp F) (A1 + 16) 0%nat K_RAW FR2 fc2);
        [ exact AOK | exact MC3 | exact DI2 | lia
        | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact CI3
        | lia | left; reflexivity | unfold STAGE_DEPTHP; lia | lia | clear -A16; Z.div_mod_to_equations; lia ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c3 & -> & -> & MC4 & EH3 & EA3 & K23 & MF23 & DI3
                     & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
    rewrite (ret_pc_even U10_RET_STAGE) by (unfold U10_RET_STAGE; cbn; lia).
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
    unfold STAGE_DEPTHP in MU4.
    assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
    pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
    pose proof (PA_model.mf_pcfe _ _ _ MF23) as PC3.
    assert (NINR : 0 <= zlength inb <= 8192) by (pose proof (zlength_nonneg' inb); unfold ZIface.zlength, Prelim.zlength in *; lia).
    assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]) by kp10 S0_3 PR34.
    assert (SC2_4 : rw_cells psegs m4 (ac_sp F + 64) [CB 32 sc2]) by kp10 SC2_3 PR34.
    assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by kp10 SH2_3 PR34.
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by kp10 HN3 PR34.
    assert (SB2_4 : rw_cells psegs m4 (ac_sp F + 1152) [CB 56 loc]) by kp10 SB2_3 PR34.
    assert (W4 : rw_cells psegs m4 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]) by kp10 W3 PR34.
    assert (CI4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI3| exact MU4| exact WM4|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - C1 C2 C3 C4' C5 CE ALO AL AH. lia. }
    assert (CO4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO3| exact MU4| exact WM4|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - C1 C2 C3 C4' C5 CE ALO AL AH. lia. }
    (* ---- the model: oc <- dsl_bounded Lz SC_OUT ; fl <- dsl_choice 7, against the three dsl_u8 reads (dp3_simU) ---- *)
    pose proof MC4 as (LA4 & LBL4 & errv4 & V4 & REL4 & WF4 & BAND4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & UP4 & UR4 & MEMI4 & ST4 & AUX4).
    pose proof (u8_pre_ofA hp F d3 st2 m4 c3 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & Grest).
    pose proof (dp3_simU hp (ac_pay F) (ac_cfg F) d3 c3 REL4 WF4) as US.
    pose proof (bch_prstepO SC_OUT d3) as PS5.
    eapply (implMD_run_bind _ (A26D.boundedD SC_OUT)); [intros st0; apply A26D.dsl_bounded_run|]. cbv beta zeta.
    eapply (implMD_run_bind _ (A26D.choiceD 7)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta zeta.
    set (ocN := fst (A26D.boundedD SC_OUT d3)) in *. set (d4 := snd (A26D.boundedD SC_OUT d3)) in *.
    unfold A26D.choiceD. destruct (A26D.u8D d4) as [bch d5] eqn:EU5. cbn [fst snd N.eqb].
    cbn [fst snd] in US, PS5.
    destruct US as (OCV & BV & REL5 & WF5 & KD35). subst bch.
    pose proof KD35 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
    pose proof (PA_model.prstep_mf _ _ PS5 PC3) as MF35.
    pose proof (PA_model.mf_pcfe _ _ _ MF35) as PC5.
    pose proof (PA_model.prstep_dinv _ _ PS5 PC3 DI3) as DI5.
    assert (MF05 : mf 6 d d5).
    { replace 6 with (6 + 0 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF35| lia| lia]. }
    set (P3 := to_bytes (d_prog d3)) in *.
    set (b0 := U_u8.u8_val c3 P3) in *. set (b1 := U_u8.u8_val (v8 c3) P3) in *. set (b2 := U_u8.u8_val (v8 (v8 c3)) P3) in *.
    assert (B0R : 0 <= b0 < 256) by (subst b0; apply U_u8.u8_val_range).
    assert (B1R : 0 <= b1 < 256) by (subst b1; apply U_u8.u8_val_range).
    assert (B2R : 0 <= b2 < 256) by (subst b2; apply U_u8.u8_val_range).
    (* ---- the model past the reads: hd_get (silent) ; the flush ; deflate (pure) ---- *)
    apply implMD_hd_get10O. cbv beta.
    rewrite (def_flushes_mod7O b2 B2R).
    rewrite OCV.
    remember ((b0 + 256 * b1) mod 16385) as cap eqn:ECAP.
    assert (CAPR : 0 <= cap <= 16384) by (rewrite ECAP; pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)); lia).
    lazymatch goal with |- context [DeflateGz.deflate_gm ?g ?s ?cl ?f] => destruct (DeflateGz.deflate_gm g s cl f) as [ds' zr] eqn:ECALL end.
    cbv beta iota zeta.
    (* ==== target_run+0x1498: s0 := n_in ; three dsl_u8 calls ==== *)
    apply implM_prefix'.
    eapply (u10_s2 _ (ac_sp F) (zlength inb) c3 P3 m4 FR2 fc2);
      [ exact V4 | rewrite G1; unfold u8ro; exact PAY4 | exact MEMI4 | exact PRE4 | ].
    intros m5 y11 y12 y13 V5 PB5 MU5 WM5 MI5.
    set (c5 := v8 (v8 (v8 c3))) in *.
    assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST4| exact MU5| exact WM5| cbn; unfold P_V_OFF; lia]).
    assert (BAND5 : PCONSTS_any F m5) by band3 BAND4 MU5 WM5.
    assert (MC5 : MINVC F d5 st2 m5 c5).
    { assert (WB5 : PA_fr_lib.wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] (ac_lo F) (ac_sp F + 1208))
        by (clear - CE ALO; unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia).
      exact (minvc_stepA F d3 d5 st2 m4 m5 _ c3 c5 AOK MC4 BAND5 MU5 WM5 WB5 MI5 ST5 V5 REL5 WF5 eq_refl eq_refl
               E5A E5H E5T E5B E5P E5C E5S E5N). }
    assert (PR45 : presP F (winArmP F) m4 m5).
    { eapply (presP_armA10 F st2 LA4 LBL4 m4 m5 _ []); [exact HP4| exact AOK| exact MU5| exact WM5| | intros iv []].
      constructor; [cbn; unfold P_V_OFF; right; right; right; right; left; lia| constructor]. }
    assert (S0_5 : rw_cells psegs m5 (ac_sp F) [CB 48 scr]) by (tr10 S0_4 MU5 WM5).
    assert (SC2_5 : rw_cells psegs m5 (ac_sp F + 64) [CB 32 sc2]) by (tr10 SC2_4 MU5 WM5).
    assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (tr10 SH2_4 MU5 WM5).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (tr10 HN4 MU5 WM5).
    assert (SB2_5 : rw_cells psegs m5 (ac_sp F + 1152) [CB 56 loc]) by (tr10 SB2_4 MU5 WM5).
    assert (W5 : rw_cells psegs m5 (ac_sp F + 144) [C8 (Z_to_bv 64 (Z.of_N 10))]) by (tr10 W4 MU5 WM5).
    assert (CI5 : rw_cells psegs m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI4| exact MU5| exact WM5|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH. lia. }
    assert (CO5 : rw_cells psegs m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO4| exact MU5| exact WM5|]. unfold PDSL_STATICS, P_V_OFF. cbn. clear - CE ALO AL AH. lia. }
    (* ---- the stream's slot at d5 / c5 ---- *)
    assert (NTH5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E5H, J3H; exact NTH2).
    assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)) by (rewrite NTH5; reflexivity).
    assert (PWS5 : nthN slot (pws c5) 0 = pv) by (change (pws c5) with (pws c3); rewrite PWS3; exact PWS2).
    destruct (LibRepCur_def_cells_r2 F d5 st2 m5 c5 slot z ds AOK MC5 SLT HPS5) as (PVP' & PVT & (ni & ai & no & ao & CUR5)).
    pose proof (LibRepCur_def_align_r2 F d5 st2 m5 c5 slot z ds AOK MC5 SLT HPS5) as PVAL.
    rewrite PWS5 in PVP', PVT, CUR5, PVAL.
    pose proof MC5 as (LA5 & LBL5 & errv5 & V5' & REL5' & WF5' & BAND5' & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5' & AUX5).
    destruct (LR_ZSTRM m5 d5 (pws c5) LA5 LBL5 slot (ZO_def z ds) LR5 SLT HPS5 eq_refl) as (sp5 & SA5 & St5 & INS5 & SA5a & SA5b).
    rewrite PWS5 in SA5a, SA5b.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INS5)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    assert (PVI : pv + 112 <= 65536 \/ 458752 <= pv) by (clear - Q5 SA5a SA5b; lia).
    (* ==== target_run+0x14bc: the alignment test ; u16 ; cap ; fl ; s8 := statics ; the four cursors ; deflate's entry ==== *)
    unfold zs_curwR in CUR5. rewrite ?Z.add_0_r in CUR5. destruct CUR5 as (NI5 & AI5 & NO5 & AO5).
    assert (PV40 : pv + 40 <= 2^64) by (clear - PVT AH; lia).
    assert (PVS : pv + 40 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= pv) by (unfold PDSL_STATICS; clear - PVI; lia).
    assert (SIN5 : 0 <= A1 + 16 < 2^64) by (clear - C1 C4' AH AL; lia).
    assert (SOUT5 : 0 <= A2 + 16 < 2^64) by (clear - D1 D4' AH AL; lia).
    assert (NIN5 : 0 <= zlength inb < 2^64) by (clear - NINR; lia).
    eapply (u10_s3 _ (ac_sp F) pv (zlength inb) b0 b1 b2 (A1 + 16) (A2 + 16) ni ai no ao m5 FR2 fc2
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 PVP) PV40 PVAL B0R B1R B2R MI5 PVS SIN5 SOUT5 NIN5
              (bandA_statics F m5 BAND5) CI5 CO5 NI5 AI5 NO5 AO5).
    intros m6 y12' y13' y14' MU6 WM6 MI6 NI6 AI6 NO6 AO6.
    rewrite <- ECAP in AO6 |- *.
    (* ---- the relation across the cursor stores (LibRepCur_def_frame_r2) ---- *)
    assert (MC6 : MINVC F d5 st2 m6 c5).
    { eapply (LibRepCur_def_frame_r2 F d5 st2 m5 m6 c5 slot z ds _ _ _ _ AOK MC5 SLT HPS5); [| exact WM6| exact MI6|].
      - rewrite PWS5. unfold cur_ivlsR. eapply munch_weaken; [| exact MU6]. unfold sub_fp. cbn [outside]. intros x Hx. lia.
      - rewrite PWS5. unfold zs_curwR. rewrite ?Z.add_0_r. split; [exact NI6| split; [exact AI6| split; [exact NO6| exact AO6]]]. }
    (* ---- the scratch layer at m5: sc_in / sc_out are LA5's tail blocks, apart from the stream's block ---- *)
    pose proof SCR5 as (T15 & T25 & T35 & T45 & LA05 & q1' & q2' & q3' & q4' & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA5 & SCC5 & K15 & K25 & K35).
    assert (IQ1 : In (q1', B1, 8208) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IQ2 : In (q2', B2, 16400) (ac_lb F ++ LA5 ++ LBL5)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA5; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IQ1) as (R11 & R12 & R13 & R14 & R15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5 IQ2) as (R21 & R22 & R23 & R24 & R25).
    cbn [blk_addr blk_size fst snd] in R11, R12, R13, R14, R15, R21, R22, R23, R24, R25.
    assert (EB12 : B1 = A1 /\ B2 = A2).
    { pose proof (proj1 (rw_cells_app psegs m5 _ [C8 (Z_to_bv 64 (B1 + 16))] [C8 (Z_to_bv 64 (B2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) SCC5) as [X Y].
      pose proof (proj1 (rw_cells_app psegs m5 _ [C8 (Z_to_bv 64 (B2 + 16))] [C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (B1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      pose proof (rw_cells_C8_lit_eq _ _ _ _ X CI5 ltac:(clear - R11 R14 AH AL; lia) ltac:(clear - C1 C4' AH AL; lia)) as EX.
      pose proof (rw_cells_C8_lit_eq _ _ _ _ Z' CO5 ltac:(clear - R21 R24 AH AL; lia) ltac:(clear - D1 D4' AH AL; lia)) as EZ.
      clear - EX EZ. lia. }
    destruct EB12 as [-> ->].
    pose proof (scr_tail4O LA5 LA05 _ _ _ _ ELA5) as TL5.
    pose proof (arena_tail_sepO st2 (ac_lb F) LA5 LBL5 m5 (sp5, SA5, St5) (q1', A1, 8208) HP5 INS5 ltac:(rewrite TL5; right; right; left; reflexivity)) as SEPz1.
    pose proof (arena_tail_sepO st2 (ac_lb F) LA5 LBL5 m5 (sp5, SA5, St5) (q2', A2, 16400) HP5 INS5 ltac:(rewrite TL5; right; left; reflexivity)) as SEPz2.
    cbn [blk_addr blk_size fst snd] in SEPz1, SEPz2.
    assert (INB6 : bytes_at psegs m6 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU5|]| exact MU6|].
      - rewrite to_bytes_length. cbn. unfold P_V_OFF. unfold ZIface.zlength, Prelim.zlength in NINR. clear - NINR C1 C4' CE ALO AL. lia.
      - rewrite to_bytes_length. cbn. unfold ZIface.zlength, Prelim.zlength in NINR. clear - NINR SEPz1 SA5a SA5b. lia. }
    assert (CI6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact CI5| exact MU6| exact WM6|]. unfold PDSL_STATICS. cbn. clear - PVI. lia. }
    assert (CO6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact CO5| exact MU6| exact WM6|]. unfold PDSL_STATICS. cbn. clear - PVI. lia. }
    (* ==== deflate(s, flushes[fl]) at callee level (du/deflate_push_site_r2), sp = SPF, hnL = hn | DEF_USED ==== *)
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    rewrite <- PWS5.
    assert (NL6 : MemInvPcNL hp F d5 st2 m6 c5 LA6 LBL6 errv6).
    { unfold MemInvPcNL. repeat (split; [assumption|]). assumption. }
    assert (RA6 : bv_unsigned (Z_to_bv 64 U10_RET_DEFLATE) mod 2 = 0).
    { unfold U10_RET_DEFLATE. rewrite unsigned_lit by (cbn; lia). vm_compute. reflexivity. }
    assert (CUR6 : zs_curwR m6 (nthN slot (pws c5) 0) (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 cap)).
    { rewrite PWS5. unfold zs_curwR. rewrite ?Z.add_0_r. split; [exact NI6| split; [exact AI6| split; [exact NO6| exact AO6]]]. }
    assert (FLR6 : 0 <= b2 mod 7 <= 6) by (pose proof (Z.mod_pos_bound b2 7 ltac:(lia)); lia).
    assert (ILN6 : zlength inb <= 8192) by (clear - NINR; unfold ZIface.zlength, Prelim.zlength in *; lia).
    assert (SIN6 : 0 <= A1 + 16 < 2^64) by (clear - C1 C4' AH AL; lia).
    assert (SOUT6 : 0 <= A2 + 16 < 2^64) by (clear - D1 D4' AH AL; lia).
    change (Z_to_bv 64 U10_DEFLATE) with (Z_to_bv 64 P_DEFLATE_R2).
    eapply (deflate_push_site_r2 F d5 st2 m6 c5 LA6 LBL6 errv6 slot z ds hnv inb cap (b2 mod 7) (A1 + 16) (A2 + 16)
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR2 fc2 _ AOK NL6 LR6 DI5 SLT NTH5 CI6 CO6
              SIN6 SOUT6 CUR6 INB6 IBY ILN6 CAPR FLR6 eq_refl eq_refl RA6 FRM2).
    intros m7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc7.
    rewrite ECALL. intros FRM7 RCR CONS OUTL OUTB NL7 LR7 CUR7 OUT7 CI7 CO7 PR67.
    change (Z.lor hnv DslZlib.DEF_USED) with (Z.lor hnv 256) in LR7.
    rewrite PWS5.
    rewrite (ret_pc_even U10_RET_DEFLATE) by (unfold U10_RET_DEFLATE; cbn; lia).
    pose proof NL7 as (V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
    assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (eapply rw_cells_transport; [exact HN5| exact MU6| exact WM6| cbn; clear - PVT CE ALO AL; lia]).
    assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_presP_keepO; [exact HN6| exact PR67| clear; lia| cbn; clear - AAB AB47; lia| intros a _ []]. }
    exact (u10_tail F d st ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s10 t3 t4 t5 t6 FR fc m AOK c MI scr SB0 sc2 SBc2 sc3 SBc3 hl SB1 loc SB2 DI ROOM NOK NLE NSK NB0 FRM LA LBL errv V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI ST AUX A16 CE ALO AAB AB47 INB AL AH RM1 RM2 RM3 HN0 SH2 m1 MU1 WM1 MI1 HN1 ST1 BAND1 V1 MC1 PR01 S0_1 SC2_1 SC3_1 SH2_1 SB2_1 LA1 LBL1 errv1 V1' REL1 WF1 BAND1' CH1 SCR1 HP1 LRX1 AEF1 SO1 PAY1 CFG1 IB11 IB21 IB31 ERR1 UP1 UR1 MEMI1 ST1' AUX1 slot hnv z ds d2 st2 o0 o1 o2 q1 q2 q3 q4 q5 q6 q7 o3 o4 o5 o6 FR2 fc2 m2 c2 pv FRM2 MC2 PR2 DI2 MF2 PVP SLT HNR NTH2 PWS2 PR12 PR02 S0_2 SC2_2 SC3_2 SH2_2 SB2_2 HN2 PVR LA2 LBL2 errv2 V2 REL2 WF2 BAND2 CH2 SCR2 HP2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 MEMI2 ST2 AUX2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCC J1 J2 J3 IN1 IN2 C1 C2 C3 C4' C5 D1 D2 D3 D4' D5 CI2 CO2 SC3w m3 MU3 WM3 MI3 W3 ST3 BAND3 V3 MC3 PR23 PR03 S0_3 SC2_3 SH2_3 HN3 SB2_3 CI3 CO3 inb d3 y5 y6 y7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m4 c3 MC4 EH3 EA3 K23 MF23 DI3 ILEN IBY INB4 MU4 WM4 PR34 PWS3 J3P J3C J3F J3H J3T J3A J3B J3S J3N J3OB J3OW J3DG J3TE PC3 NINR S0_4 SC2_4 SH2_4 HN4 SB2_4 W4 CI4 CO4 LA4 LBL4 errv4 V4 REL4 WF4 BAND4 CH4 SCR4 HP4 LR4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 MEMI4 ST4 AUX4 WFC4 PRE4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest d5 EU5 cap ECAP OCV REL5 WF5 KD35 PS5 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE MF35 PC5 DI5 MF05 B0R B1R B2R CAPR ds' zr ECALL m5 y11 y12 y13 V5 PB5 MU5 WM5 MI5 ST5 BAND5 MC5 PR45 S0_5 SC2_5 SH2_5 HN5 SB2_5 W5 CI5 CO5 NTH5 HPS5 PWS5 PVP' PVT ni ai no ao NI5 AI5 NO5 AO5 PVAL LA5 LBL5 errv5 V5' REL5' WF5' BAND5' CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 MEMI5 ST5' AUX5 sp5 SA5 St5 INS5 SA5a SA5b Q1 Q2 Q3 Q4 Q5 PVI PV40 PVS SIN5 SOUT5 NIN5 m6 y12' y13' y14' MU6 WM6 MI6 NI6 AI6 NO6 AO6 MC6 T15 T25 T35 T45 LA05 q1' q2' q3' q4' B3 B4 k1 k2 k3 K15 K25 ELA5 SCC5 K35 IQ1 IQ2 R12 R11 R13 R15 R14 R22 R21 R23 R25 R24 TL5 SEPz1 SEPz2 INB6 CI6 CO6 LA6 LBL6 errv6 V6 REL6 WF6 BAND6 CH6 SCR6 HP6 LR6 AEF6 SO6 PAY6 CFG6 IB16 IB26 IB36 ERR6 UP6 UR6 MEMI6 ST6 AUX6 NL6 RA6 CUR6 FLR6 ILN6 SIN6 SOUT6 m7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc7 FRM7 RCR CONS OUTL OUTB NL7 LR7 CUR7 OUT7 CI7 CO7 PR67 V7 REL7 WF7 BAND7 CH7 SCR7 HP7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 MEMI7 ST7 AUX7 HN6 HN7).
    Unshelve. all: exact (Z_to_bv 64 0).   (* an unconstrained register witness *)
  Qed.

  (** the x form (ArmStmtP.arm_stmtPx_of) *)
  Theorem u10_corex : @arm_stmtPx rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N.
  Proof. exact (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 10%N u10_core). Qed.

  (**     /       the budget lift at PSd (11-15 BudConc.bud_keep_push l.107 and its BlkConc twin, ZdBudLiftU.MPS_U), by the
      shared du/ArmBud_r2.arm_stmtPxB_of with LR_PSD (du/LibRepBud_r2) *)
  Hypothesis LR_PSD : LR_PSD_stmt librep hp.
  Hypothesis BK10 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 10%N.
  Hypothesis BKK10 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 10%N.

  (** THE SEGMENT: D17b/DU/Tr2/Seg/U_A10.U_A10_stmt *)
  Theorem U_A10_proof : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A10.U_A10_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg.U_A10.U_A10_stmt.
    exact (arm_stmtPxB_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 10%N LR_PSD u10_corex BK10 BKK10).
  Qed.
End Arm10U.

