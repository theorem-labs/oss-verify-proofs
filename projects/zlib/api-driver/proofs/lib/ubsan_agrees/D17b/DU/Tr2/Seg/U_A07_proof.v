(*                      (api r2         , UBSAN pin                     , lps         , tree      ): PROOF of the fixed
   statement                 = D17b/DU/Tr2/Seg/U_A07.U_A07_stmt (arm_stmtPxB 7 over D17b/DU/Tr2/ArmStmtP): ARM 7
   (OP_DEF_GETDICT) inlined in the r2 UBSan target_run, entry target_run+0xd5c, exit P_ARM_EXIT = target_run+0x29a0.
   Route (        UBSan section: in the r2 UBSan pin dsl_step is inlined, so the walk has the plain shape): the 11-15 plain
   proof D17b/DP/Sp/P_dgetdict.v (dgetdict_O, l.199-608) with its machine pieces P_dgetdict_head.v dg_s0..dg_s3 and
   P_getdict_head.v og_s4 / og_s5, the same steps with the r2 UBSan offsets, frame and registers:
     - the machine: U_A07_walk u7_s0 .. u7_s5, u7_s5k (this seat's; the r2 keep returns to a [j +0x1950]);
     - want_def: Section hypothesis want_def_site_stmtO_r2 (11-15 WD, P_dgetdict.v l.135);
     - deflateGetDictionary: deflateGetDictionary_siteO_r2 (the 11-15 step l.302-458 through ZD2 l.133 and NOWIN13 l.139);
     - the note / the report: note_siteG_r2 / report_siteGP_r2 (11-15 A_noteGO.note_siteG / A_reportGO.report_siteGP, under
       TW l.131 and the representation laws l.144-145);
     - keep: keep_siteO_stmt_r2 (11-15 KEEP l.137);
     - the accounting tail: acct_post_generic_r2 (11-15 P_tails.tail_generic + acct_from_tailK7 l.148);
     - the relation after the dlen store: minvc_reframe_r2 (11-15 PA_fr_lib.minvc_reframe, P_dgetdict.v l.276 / l.317);
     - the model: Z7 : zstepD 7 = ZArmsGen.op_def_getdict_r2 (R4 /      the r2 op 7, no patch-13x refusal; r2 of this
       text,       , after          's bridge check: r1          stated Z7 over the 11-15 op_def_getdict);
     - the window fact the deflateGetDictionary site asks (dslp_win13 ds = false): LR_SER_NOWIN13 (11-15 NOWIN13 l.139 =
       the arm_machP field lr_ser_nowin13,    );
     - the budget lift (   ): BK7, BKK7 and sites/du/ArmBud_r2.arm_stmtPxB_of0.
   Small pure lemmas restated here under their 11-15 names (RULING    ), each with its source. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require A7_zlines.   (* image free: zline_def_getdict *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ArmKitP ZArmsGen BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2 want_def_site_stmtO_r2 deflateGetDictionary_siteO_r2
     note_siteG_r2 report_siteGP_r2 keep_siteO_stmt_r2 minvc_reframe_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A07.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MEM := (word -> option byte).
Ltac zlen7 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** the machine pieces (merged from          's src/U_A07_walk.v)    *)
(* ===================================================================== *)
(*                      (api r2         , UBSAN pin                     , lps         ): the MACHINE PIECES of ARM 7
   (OP_DEF_GETDICT) inlined in the r2 UBSan target_run. Port of the 11-15 plain pieces (route:         UBSan section, the r2
   UBSan walk has the plain shape) D17b/DP/Sp/P_dgetdict_head.v dg_s0 .. dg_s3 (l.50-161) and D17b/DP/Sp/P_getdict_head.v
   og_s4 / og_s5 (l.177-219), with the r2 UBSan offsets and register roles (D17b/DU/Tr2/PSpFrame: V = SPF + 504, the
   dlen word = the        band's first word at SPF + 264, statics in s8 = x24, rc in s10 = x26, frame 1312).
   r2 UBSan listing (          dis/target_run.dis, symbol + offset only):
     +0xd5c add a0,sp,504 ; li a1,0 ; jal want_def                                          (u7_s0)
     +0xd68 sw zero,264(sp) ; li s10,2 ; bnez a0 ; [j +0x2944]
     +0xd78 ld a1,24(s8) ; bnez a1 ; [j +0x2944]
     +0xd84 add a2,sp,264 ; jal deflateGetDictionary                                       (u7_s1)
     +0xd8c lw a3,264(sp) ; mv s0,a0 ; auipc+add a1 = "def_getdict rc=%d n=%u\n" ; add a0,sp,504 ; mv a2,s0 ;
            jal dsl_note                                                                   (u7_s2)
     +0xda8 bnez s0,+0x1950 ; lw a4,264(sp) ; lui a0,0x8 ; bltu a0,a4,+0x1950 ; ld a3,24(s8) ; auipc+add a1 = "  dict" ;
            j +0xe8c ; (arm 17's code from here) add a0,sp,504 ; li a2,0 ; jal dsl_report     (u7_s3)
     +0xe98 ld a2,24(s8) ; lwu a3,264(sp) ; add a0,sp,504 ; li a1,1 ; jal keep            (u7_s4)
     +0xeac j +0x1950                                                                       (u7_s5k)
     +0x1950 snez s10,s0 ; j +0x2944 (P_ACCT, the shared accounting tail)                  (u7_s5)
   Differences from 11-15 besides offsets / registers: keep returns to +0xeac (a [j +0x1950]) instead of the tail itself,
   so u7_s5k is one more piece; the dlen cell is stated as one C4 (the S band is a CB band in the r2 pscratch). *)

Definition U7_ENTRY : Z := (addr! (AddrU.f_target_run + 0xd5c)).        (** = P_ARM_ENTRY 7 *)
Definition U7_RET_WD : Z := (addr! (AddrU.f_target_run + 0xd68)).       (** ra of the jal want_def *)
Definition U7_RET_DGD : Z := (addr! (AddrU.f_target_run + 0xd8c)).      (** ra of the jal deflateGetDictionary *)
Definition U7_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0xda8)).     (** ra of the jal dsl_note *)
Definition U7_RET_REPORT : Z := (addr! (AddrU.f_target_run + 0xe98)).   (** ra of the jal dsl_report (arm 17's code) *)
Definition U7_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0xeac)).     (** ra of the jal keep: [j +0x1950] *)
Definition U7_TAIL : Z := (addr! (AddrU.f_target_run + 0x1950)).        (** snez s10,s0 ; j +0x2944 *)
Definition U7_WANT_DEF : Z := AddrU.f_want_def.
Definition U7_DEFLATEGETDICT : Z := AddrU.f_deflateGetDictionary.
Definition U7_NOTE : Z := AddrU.f_dsl_note.
Definition U7_REPORT : Z := AddrU.f_dsl_report.
Definition U7_KEEP : Z := AddrU.f_keep.
Definition U7_FMT : Z := AddrU.a_target_run_26.        (** "def_getdict rc=%d n=%u\n" *)
Definition U7_STR_DICT : Z := AddrU.a_target_run_27.   (** "  dict" *)

Lemma U7_ENTRY_arm : U7_ENTRY = P_ARM_ENTRY 7.
Proof. vm_compute. reflexivity. Qed.

(** (11-15 D17b/DP/Sp/P_getdict_head.v l.55 land64_nzO, restated: pure,    ) *)
Lemma land64_nzO : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0xd5c: want_def(V, NULL)  (11-15 dg_s0) *)
Lemma u7_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U7_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_WANT_DEF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U7_ENTRY, U7_WANT_DEF, U7_RET_WD in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0xd68: back from want_def (a0 = the stream word): dlen := 0, s10 := 2, the two NULL tests, deflateGetDictionary's
    call  (11-15 dg_s1) *)
Lemma u7_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (wlo : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 wlo] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: the accounting tail with s10 = 2 (DSL_SKIP) *)
  (forall m', pv = 0 -> rw_cells psegs m' (SP + 264) [C4 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 268)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* s <> NULL: at deflateGetDictionary's entry, dict = sc_dict, &dlen = SP + 264 *)
  (forall m', pv <> 0 -> rw_cells psegs m' (SP + 264) [C4 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 268)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U7_RET_DGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) (Z_to_bv 64 (SP + 264))
                      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U7_DEFLATEGETDICT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  assert (HPS : PDSL_STATICS = AddrU.d_dsl_alloc_armed) by reflexivity.
  unfold U7_DEFLATEGETDICT, U7_RET_WD, U7_RET_DGD, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 24) with AddrU.d_sc_dict in SD by reflexivity.
  pose proof (munch_refl [(SP + 264, SP + 268)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,264(sp) ; li s10,2 ; bnez a0 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2944 *) zstep.
    eapply (KS _); [reflexivity| | exact MU| exact WM|]; assumption.
  - br_t B0. try clear B0.
    (* ld a1,24(s8) ; bnez a1 *)
    zstep. zstep. br_t B1. try clear B1.
    (* add a2,sp,264 ; jal deflateGetDictionary *)
    zstep. zstep.
    eapply (KC _); [exact PNZ| | exact MU| exact WM|]; assumption.
Qed.

(** +0xd8c: back from deflateGetDictionary (rc in a0, dlen written at SP + 264) -> the note's arguments; rc kept in s0
    (11-15 dg_s2) *)
Lemma u7_s2 : forall (Q : machine_state -> Prop) (SP rcz dlen : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 (Z_to_bv 64 dlen)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U7_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U7_FMT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_RET_DGD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold U7_NOTE, U7_FMT, U7_RET_DGD, U7_RET_NOTE in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw a3,264(sp) ; mv s0,a0 ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note *)
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

(** +0xda8: noted -> rc <> 0 or dlen > 32768: the tail piece at +0x1950 | else (through j +0xe8c, arm 17's code) the
    report's arguments  (11-15 dg_s3) *)
Lemma u7_s3 : forall (Q : machine_state -> Prop) (SP rcz dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                      (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U7_TAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U7_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U7_STR_DICT) (Z_to_bv 64 0)
                      (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U7_REPORT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  assert (HPS : PDSL_STATICS = AddrU.d_dsl_alloc_armed) by reflexivity.
  unfold U7_REPORT, U7_STR_DICT, U7_TAIL, U7_RET_NOTE, U7_RET_REPORT, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrU.d_dsl_alloc_armed + 24) with AddrU.d_sc_dict in SD by reflexivity.
  (* bnez s0,+0x1950 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* lw a4,264(sp) ; lui a0,0x8 ; bltu a0,a4,+0x1950 *)
    zstep. rewrite (sx32_small dlen) by lia || idtac. zstep. zstep.
    destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
    + br_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,24(s8) ; auipc a0 ; add a1,"  dict" ; j +0xe8c ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
      do 7 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(apply (land64_nzO rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

(** +0xe98 (arm 17's code): keep(V, K_RAW, sc_dict, dlen)  (11-15 og_s4) *)
Lemma u7_s4 : forall (Q : machine_state -> Prop) (SP dlen sdict : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 (Z_to_bv 64 dlen)] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U7_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_KEEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  assert (HPS : PDSL_STATICS = AddrU.d_dsl_alloc_armed) by reflexivity.
  unfold U7_KEEP, U7_RET_REPORT, U7_RET_KEEP, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrU.d_dsl_alloc_armed + 24) with AddrU.d_sc_dict in SD by reflexivity.
  (* ld a2,24(s8) ; lwu a3,264(sp) ; add a0,sp,504 ; li a1,1 ; jal keep *)
  zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  zstep. zstep. zstep. exact K.
Qed.

(** +0x1950: s10 := (s0 != 0), then j +0x2944: the accounting tail with rc in s10  (11-15 og_s5) *)
Lemma u7_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_ACCT, U7_TAIL in *.
  (* sltu x26,x0,x8 ; j +0x2944 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nzO rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(** +0xeac: keep's return: j +0x1950, then u7_s5 (new in r2: the 11-15 keep returned to the tail piece itself) *)
Lemma u7_s5k : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U7_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold U7_RET_KEEP in *.
  (* j +0x1950 *)
  zstep.
  change (Z_to_bv 64 (AddrU.f_target_run + 0x1950)) with (Z_to_bv 64 U7_TAIL) || idtac.
  eapply u7_s5; [exact RC| exact K].
Qed.

(* ===================================================================== *)
(** ** small pure facts (RULING      restated under their 11-15 names)   *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/PA_fr_lib.v l.105) *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** (11-15 D17b/DP/Sp/P_arm_lib.v l.76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v l.127) *)
Lemma implMD_pure_bind : forall {A B} (f : DS -> A * DS) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (fst (f d)) (snd (f d))) st Q ms -> implM psegs (bindD (pureD f) k d) st Q ms.
Proof.
  intros A B f k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
  - apply implMD_pure. destruct (f d). apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.125, l.133) *)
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

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.55-97, l.101, l.111) *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].

(** (11-15 D17b/DP/Sp/P_dgetdict.v l.67, l.74, l.80) *)
Lemma dgd_refused_nil7 : forall ds rcv dd, deflateGetDictionary_m ds = (rcv, dd) -> rcv <> Z_OK -> dd = [].
Proof.
  intros ds rcv dd E NE. unfold deflateGetDictionary_m in E. destruct (Deflate.deflateStateCheck ds); inversion E; subst; [reflexivity|].
  exfalso. apply NE. reflexivity.
Qed.
Lemma rw_cells_CB_bytes7 : forall m A n bs, rw_cells psegs m A [CB n bs] -> bytes_at psegs m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

(** (11-15 D17b/DP/Sp/P_fr_note.v l.82, l.87, l.93) *)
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

(** (11-15 D17b/DP/Sp/P_fr_lib.v l.87) *)
Ltac dvcbn :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].

(** the note's line (11-15 D17b/DP/Sp/P_dgetdict.v l.94-106) *)
Definition dgetdict_line7 (rcv n : Z) : list Z := s"def_getdict rc=" ++ sdecZ rcv ++ s" n=" ++ udecZ n ++ nl.
Lemma dgetdict_line7_len : forall r n, 1 <= zlength (dgetdict_line7 r n) <= 239.
Proof.
  intros r n. unfold dgetdict_line7, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length r) as L1. pose proof (udecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dgetdict_line7_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (dgetdict_line7 r n).
Proof.
  intros r n. unfold dgetdict_line7, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the D-state after a note, as the note site states it ([note_siteG_r2.vnote_d_r2], word for word the 11-15 PA_model.vnote_d):
    its frame facts, with the 11-15 proofs (PA_model.v l.172 vnote_d_mf, l.183 vnote_d_dinv; P_infO_lib.v l.119 vnote_d_pcfeO) *)
Lemma vnote_d_pcfeO : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d
  /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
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
Lemma vnote_d_dinv : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_d_r2. destruct W. destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add DslBytes.fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add DslBytes.fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add DslBytes.fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add DslBytes.fnv_fold zlength ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.

(* ===================================================================== *)
(** ** frame facts over the r2 UBSan vocabulary (RULING    )             *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/P_fr_lib.v l.334 presP_trans, PA_hnO.v l.42 presP_weakenO, l.67 rw_cells_presP_keepO, P_fr_lib.v l.232
    arena_chain_blocks_of) *)
Section FrU7.
Context {rc : runConstT}.
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.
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
(** (11-15 D17b/DP/Sp/P_fr_lib.v l.211) *)
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.

(** the window an arm-7 piece may write at / above SPF: V or the S / line band [SPF + P_S_OFF, SPF + P_V_OFF)
    (the 11-15 P_infO_lib.v l.145 W17 over the r2 UBSan frame: V or the hn + S band) *)
Definition W17 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_V_OFF).
Lemma winVP_W17 : forall F a, winVP F a -> W17 F a.
Proof. intros F a H. left. exact H. Qed.
Lemma hnWin0_W17 : forall F a, hnWinO_r2 F 0 a -> W17 F a.
Proof. intros F a [H|[H _]]; [left; exact H| exfalso; apply H; reflexivity]. Qed.
Lemma W17_arm : forall F a, W17 F a -> winArmP F a.
Proof. intros F a [H|H]; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; right; right; right; lia. Qed.

(** the line band from its three parts (11-15 P_infO_lib.v l.155 hn_band_of_parts, over the r2 UBSan band: no hn word) *)
Lemma hn_band_of_parts : forall F m (wlo whi : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + 264) [C4 wlo; C4 whi] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m wlo whi h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + 264) ([] ++ [C4 wlo; C4 whi; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. unfold P_S_OFF. exact Y.
Qed.

(** pscratch back from the four untouched bands and the line band (11-15 P_infO_lib.v l.288 pscratch_W17, five UBSan bands) *)
Lemma pscratch_W17 : forall F m m' scr sc2 sc3 loc,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc] ->
  presP F (W17 F) m m' -> (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) -> pscratch F m'.
Proof.
  intros F m m' scr sc2 sc3 loc AOK S0 S0b S0c S2 PR S1. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [| split; [| split; [exact S1|]]]].
  - exists scr. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF in X. cbn in Ha. lia.
  - exists sc2. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S0b| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF in X. cbn in Ha. lia.
  - exists sc3. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S0c| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF in X. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S2| exact PR| unfold P_LOCALS_OFF; lia| unfold P_LOCALS_OFF; cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF in X, Ha. cbn in Ha. lia.
Qed.

(** a store into the line band keeps everything outside W17 (11-15 P_infO_lib.v l.264 presP_armS, for one stack interval) *)
Lemma presP_armS : forall F st L m m' l h,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch [(l, h)] m m' -> wmono psegs m m' ->
  ac_sp F + P_S_OFF <= l -> h <= ac_sp F + P_V_OFF -> presP F (W17 F) m m'.
Proof.
  intros F st L m m' l h HP AOK MU WM L1 H1 a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB).
  pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
  unfold pclient, W17, winVP, plib_w, PRELRO_LO, GLOBALS_TOP, P_S_OFF, P_V_OFF, ARM_STACK_P in *.
  destruct HC as [[X1 X2]|[HC|[HC _]]].
  - intros R. apply X2. right. lia.
  - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
    lia.
  - lia.
Qed.

(** the constant bands across a store into the line band (11-15 PA_minv.v l.138 pconsts_transport, over the three UBSan bands) *)
Lemma pconsts_transport : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BANDC_OFF) 16 -> disjoint_from W (ac_sp F + P_BAND_OFF) 48 -> disjoint_from W (ac_sp F + P_BANDB_OFF) 112 ->
  PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & B1 & B2 & B3) MU WM D1 D2 D3. exists af, rp. unfold PCONSTS in *.
  split; [| split].
  - eapply rw_cells_transport; [exact B1| exact MU| exact WM|]. exact D1.
  - eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. exact D2.
  - eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. exact D3.
Qed.
End FrU7.

(* ===================================================================== *)
(** ** arm 7, r2 UBSan                                                    *)
(* ===================================================================== *)
Section ArmU7.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : MEM -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the representation laws (11-15 P_dgetdict.v l.120-127 srep_def_frame .. trep_fp, used as LR_FRAME / LR_VM l.144-145):
         , the arm_machP fields lr_frame and lr_vm over the free librep *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
      librep m d' ps LA LBL.
  (** 11-15 NOWIN13 (P_dgetdict.v l.139): the arm_machP field lr_ser_nowin13 (   ) *)
  Hypothesis LR_SER_NOWIN13 : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
      h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false.
  (** 11-15 TW (P_dgetdict.v l.131),     *)
  Hypothesis TW : towrite_stmt.
  (** 11-15 Z7 (P_dgetdict.v l.142), carried to r2 by R4 /      the r2 model's op 7 is ZArmsGen.op_def_getdict_r2
      (      ZArmsGen 154fbb12 l.951-964: op_def_getdict without the patch-13x refusal, as dsl.c fa6ddf48 l.974-986) *)
  Hypothesis Z7 : zstepD 7%N = ZArmsGen.op_def_getdict_r2 raw_malloc raw_free ps_so set_so_ps.
  (**      the budget lift's two model facts *)
  Hypothesis BK7 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 7%N.
  Hypothesis BKK7 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 7%N.
  (** the shared sites (R3,                       ) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.            (* 11-15 WD l.135 *)
  Hypothesis deflateGetDictionary_siteO_r2 : deflateGetDictionary_siteO_r2_stmt librep hp.  (* 11-15 ZD2 l.133 + l.302-458 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                          (* 11-15 A_noteGO.note_siteG *)
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.                                    (* 11-15 A_reportGO.report_siteGP *)
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.                       (* 11-15 KEEP l.137 *)
  Hypothesis minvc_reframe_r2 : minvc_reframe_r2_stmt librep hp.                           (* 11-15 PA_fr_lib.minvc_reframe *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.                   (* 11-15 tail_generic + acct_from_tailK7 l.148 *)

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Theorem U_A07_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 7%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB0b) & (sc3 & SB0c) & (hl & SB1) & (loc & SB2)).
    (* ---- the model: split off the accounting; the arm's own step is op_def_getdict_r2 ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 7%N d) with (zstepD 7%N d).
    rewrite Z7. unfold ZArmsGen.op_def_getdict_r2.
    unfold arm_regsP. rewrite <- U7_ENTRY_arm. unfold wz in *.
    (* ==== +0xd5c: want_def(V, NULL) ==== *)
    apply implM_prefix'. eapply (u7_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, P_V_OFF in WDs.
      eapply (WDs F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U7_RET_WD) by (unfold U7_RET_WD; cbn; lia).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PR02 : presP F (W17 F) m m2) by (eapply presP_weakenO; [exact (hnWin0_W17 F)| exact PR2]).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (OB2 : d_out_bytes d2 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF2); clear -H RM3; lia).
    (* the line band at m2 (want_def's window is V only, hn = NULL), split: dlen word | [268,272) | [272,504) *)
    assert (SB1m2 : rw_cells psegs m2 (ac_sp F + P_S_OFF) [CB 240 hl]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F 0) m m2); [exact SB1| exact PR2| unfold P_S_OFF; lia| unfold P_S_OFF; cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF, P_S_OFF in X, Ha; cbn in Ha; lia| apply X; reflexivity]. }
    unfold P_S_OFF in SB1m2.
    pose proof (rw_cells_split_CB psegs m2 (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1m2 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
    pose proof (rw_cells_cb_words m2 (ac_sp F + 264) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + 264) [] (Z_to_bv 64 w264) [CB 232 h2] SBw) as SB4. cbn [app] in SB4. clear SBw.
    set (wlo := Z_to_bv 64 (zjunk (firstn 4 (le8 (Z_to_bv 64 w264))))) in SB4.
    set (whi := Z_to_bv 64 (zjunk (skipn 4 (le8 (Z_to_bv 64 w264))))) in SB4.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SB4) as [FRw SHr]. cbn [cells_size csize Nat.add] in SHr. change (Z.of_nat 4) with 4 in SHr.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHr) as [SHhi SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 4) with 4 in SH2.
    replace (ac_sp F + 264 + 4) with (ac_sp F + 268) in SHr, SHhi, SH2 by lia.
    replace (ac_sp F + 268 + 4) with (ac_sp F + 272) in SH2 by lia.
    clear SB4.
    (* the statics' sc_dict cell *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* the relation at the memory after the dlen store, for both branches *)
    assert (REFR : forall m3, munch [(ac_sp F + 264, ac_sp F + 268)] m2 m3 -> wmono psegs m2 m3 -> mem_inv psegs m3 ->
                   MINVC F d2 st2 m3 c2 /\ presP F (W17 F) m2 m3 /\ stk psegs m3 (ac_lo F) (ac_sp F)).
    { intros m3 MU3 WM3 MI3.
      assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
      assert (BAND3 : PCONSTS_any F m3).
      { eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
      split; [| split; [| exact ST3]].
      - eapply (minvc_reframe_r2 LR_FRAME LR_VM F d2 d2 st2 m2 m3 _ c2 c2 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                    | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| reflexivity].
        all: try (eapply arena_chain_blocks_of; exact CH2).
        all: try (unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: unfold zlength in *; lia.
      - eapply (presP_armS F st2 (LA2 ++ LBL2) m2 m3 (ac_sp F + 264) (ac_sp F + 268));
          [exact HP2| exact AOK| exact MU3| exact WM3| unfold P_S_OFF; lia| unfold P_V_OFF; lia]. }
    (* ==== +0xd68: dlen := 0 ; s10 := 2 ; the NULL tests ==== *)
    apply implM_prefix'.
    eapply (u7_s1 _ (ac_sp F) pv (A3 + 16) wlo m2 FR2 fc2);
      [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact FRw| exact SD24| |].
    - (* ===== want_def gave NULL: DSL_SKIP ===== *)
      intros m3 PV0 FR3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      destruct (REFR m3 MU3 WM3 MI3) as (MC3 & PR23 & ST3).
      assert (SHr3 : rw_cells psegs m3 (ac_sp F + 268) [C4 whi; CB 232 h2]) by (eapply rw_cells_transport; [exact SHr| exact MU3| exact WM3| cbn; lia]).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHr3) as [SHhi3 SH23]. cbn [cells_size csize Nat.add] in SH23. change (Z.of_nat 4) with 4 in SH23.
      replace (ac_sp F + 268 + 4) with (ac_sp F + 272) in SH23 by lia.
      assert (DL3 : rw_cells psegs m3 (ac_sp F + 264) [C4 (Z_to_bv 64 0); C4 whi]).
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact FR3|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 4) with 4.
        replace (ac_sp F + 264 + 4) with (ac_sp F + 268) by lia. exact SHhi3. }
      assert (PR3 : presP F (W17 F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
      pose proof (pscratch_W17 F m m3 scr sc2 sc3 loc AOK SB0 SB0b SB0c SB2 PR3 (hn_band_of_parts F m3 _ whi h2 DL3 SH23)) as PSCR3.
      assert (PRA3 : presP F (winArmP F) m m3) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR3]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 7%N d d2 m m3 st2 c2 DSL_SKIP) as TL.
      unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
      eapply TL. unfold acct_pre, DSL_SKIP.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC3 (conj PSCR3 (conj PRA3 (conj DI2 (conj AF2 FRM2))))))))))); [lia| cbn; lia].
    - (* ===== want_def gave the stream at pv: deflateGetDictionary(pv, sc_dict, &dlen = SPF + 264) ===== *)
      intros m3 PNZ FR3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      (* the deflateGetDictionary site asks the window fact of the call (dslp_win13 ds = false, the contract's
         strstart + lookahead <= high_water): LR_SER_NOWIN13 gives it at this represented stream *)
      assert (HPS : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
      assert (W13 : dslp_win13 ds = false) by exact (LR_SER_NOWIN13 m2 d2 (pws c2) LA2 LBL2 slot z ds LR2 HPS).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb]. cbn beta iota zeta.
      destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
      destruct (REFR m3 MU3 WM3 MI3) as (MC3 & PR23 & ST3).
      assert (SD24m3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3| cbn; lia]. }
      assert (SHr3 : rw_cells psegs m3 (ac_sp F + 268) [C4 whi; CB 232 h2]) by (eapply rw_cells_transport; [exact SHr| exact MU3| exact WM3| cbn; lia]).
      assert (PR03 : presP F (W17 F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
      (* ==== deflateGetDictionary (the shared site, sp = SPF) ==== *)
      subst pv.
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (deflateGetDictionary_siteO_r2 F d2 st2 m3 c2 slot z ds hnv (A3 + 16) (Z_to_bv 64 0));
          [ exact AOK | exact MC3 | exact SLT | exact NTH | exact W13 | exact SD24m3 | clear - Y1 Y4 AH; lia | unfold P_S_OFF; exact FR3
          | unfold U7_RET_DGD; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM2 ]. }
      cbv beta. intros ms5 PO5. unfold dgd_postO in PO5. rewrite EGD in PO5.
      destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & MC5 & DLC5 & DLR & DDB & SD24m5 & DICTB5 & PR35).
      apply evt_done.
      assert (DLC5' : rw_cells psegs m5 (ac_sp F + 264) [C4 (Z_to_bv 64 (zlength dd))]).
      { unfold P_S_OFF in DLC5. destruct (Z.eqb_spec rcv Z_OK) as [_|NE]; [exact DLC5|]. rewrite (dgd_refused_nil7 _ _ _ EGD NE). exact DLC5. }
      clear DLC5.
      assert (DLR' : 0 <= zlength dd <= 32768) by (pose proof (zlength_nonneg' dd); zlen7; lia).
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      assert (PRW5 : presP F (W17 F) m3 m5).
      { eapply presP_weakenO; [| exact PR35]. intros a X. right. unfold P_S_OFF, P_V_OFF in *. lia. }
      assert (PR05 : presP F (W17 F) m m5) by (eapply presP_trans; [exact PR03| exact PRW5]).
      assert (SHr5 : rw_cells psegs m5 (ac_sp F + 268) [C4 whi; CB 232 h2]).
      { eapply (rw_cells_presP_keepO F _ m3 m5); [exact SHr3| exact PR35| lia| cbn; lia|]. intros a Ha X. unfold P_S_OFF in X. cbn in Ha. lia. }
      (* ==== +0xd8c: the note's arguments; rc kept in s0 ==== *)
      rewrite (ret_pc_even U7_RET_DGD) by (unfold U7_RET_DGD; cbn; lia).
      apply implM_prefix'.
      eapply (u7_s2 _ (ac_sp F) rcv (zlength dd) m5 FR2 fc5); [lia| lia| exact RCR| lia| exact MEMI5| exact DLC5'|].
      apply evt_done.
      unfold U7_NOTE, U7_FMT.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d2 st2 m5 c2 ZF_def_getdict_rc _ [PA_i rcv; PA_u (zlength dd)] AddrU.a_target_run_26 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [lu17 DLR'| exact I]
          | unfold nl; apply A7_zlines.zline_def_getdict; [exact RCR| clear - DLR'; lia]
          | vm_compute; reflexivity
          | apply dgetdict_line7_len
          | apply dgetdict_line7_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB2; lia
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"def_getdict rc=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply dgetdict_line7_len).
      pose proof (vnote_d_pcfeO true l1 d2) as (P6 & F6 & O6).
      assert (DI6 : dinv (vnote_d_r2 true l1 d2)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB2; lia| exact DI2]).
      assert (MF6 : mf 7 d (vnote_d_r2 true l1 d2)).
      { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF2| apply vnote_d_mf; [clear - LL1; lia| exact PC2]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d2) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c2 (zlength l1) (vnote_emitted_r2 c2 (zlength l1))) in *.
      assert (PR06 : presP F (W17 F) m m6) by (eapply presP_trans; [exact PR05| eapply presP_weakenO; [exact (winVP_W17 F)| exact PR6]]).
      rewrite (ret_pc_even U7_RET_NOTE) by (unfold U7_RET_NOTE; cbn; lia).
      (* the dlen word, the line band, the statics and the dictionary at m6 (the note writes below SPF, in V and in stdout) *)
      assert (DL6 : rw_cells psegs m6 (ac_sp F + 264) [C4 (Z_to_bv 64 (zlength dd))]).
      { eapply rw_cells_transport; [exact DLC5'| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      assert (SHr6 : rw_cells psegs m6 (ac_sp F + 268) [C4 whi; CB 232 h2]).
      { eapply rw_cells_transport; [exact SHr5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      assert (SD24m6 : rw_cells psegs m6 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24m5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      assert (DICTB6 : bytes_at psegs m6 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DICTB5| exact MU6|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen7. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO DLR'. lia. }
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite O6; clear - OB2 LL1; lia).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHr6) as [SHhi6 SH26]. cbn [cells_size csize Nat.add] in SH26. change (Z.of_nat 4) with 4 in SH26.
      replace (ac_sp F + 268 + 4) with (ac_sp F + 272) in SH26 by lia.
      assert (DLW6 : rw_cells psegs m6 (ac_sp F + 264) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact DL6|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 4) with 4.
        replace (ac_sp F + 264 + 4) with (ac_sp F + 268) by lia. exact SHhi6. }
      (* ==== +0xda8: rc != 0 or dlen > 32768: the tail piece at +0x1950 | else (through + 0xe8c) the report ==== *)
      apply implM_prefix'.
      eapply (u7_s3 _ (ac_sp F) rcv (zlength dd) (A3 + 16) m6 FR6 fc6);
        [lia| lia| exact RCR| lia| clear - Y1 Y4 AH; lia| exact MEMI6| exact DL6| exact SD24m6| |].
      + (* ===== rc != Z_OK (dlen <= 32768 always): no report, DSL_LIBERR ===== *)
        intros NRZ.
        assert (RNZ : rcv <> 0) by (intros ->; apply NRZ; split; [reflexivity| lia]).
        destruct ((rcv =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (RNZ CN1). }
        apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
        pose proof (pscratch_W17 F m m6 scr sc2 sc3 loc AOK SB0 SB0b SB0c SB2 PR06 (hn_band_of_parts F m6 _ whi h2 DLW6 SH26)) as PSCR6.
        assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR06]).
        assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (u7_s5 _ rcv m6 FR6 fc6); [exact RCR|].
        pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 7%N d d6 m m6 st6 c6 (rc_okZ rcv)) as TL.
        unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
        replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
        eapply TL. unfold acct_pre.
        assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
        refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC6 (conj PSCR6 (conj PRA6 (conj DI6 (conj AF6 FRM6))))))))))); [lia| cbn; lia].
      + (* ===== rc = Z_OK, dlen <= 32768: report "  dict", keep(K_RAW, sc_dict, dlen), DSL_OK ===== *)
        intros R0 DLE. subst rcv.
        destruct ((0 =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND. unfold SC_DICT in CND. clear - CND DLE. lia. }
        apply evt_done. unfold U7_REPORT, U7_STR_DICT.
        apply implMD_bind_assoc17.
        eapply implMD_bind.
        { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c6 (s"  dict") dd AddrU.a_target_run_27 (A3 + 16) 0 []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
            | vm_compute; reflexivity
            | cbn; lia
            | lia
            | exact DDB | exact DICTB6 | clear - Y1; lia | clear - Y1 Y4 Y5 AH DLR'; zlen7; lia
            | exact OB6
            | exact FRM6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
        rewrite (ret_pc_even U7_RET_REPORT) by (unfold U7_RET_REPORT; cbn; lia).
        set (l2 := firstn 239 (report_line (s"  dict") 0 dd)) in *.
        assert (LL2 : zlength l2 <= 239) by (subst l2; zlen7; rewrite length_firstn; clear; lia).
        set (d7 := vnote_d_r2 true l2 d6) in *.
        pose proof (vnote_d_pcfeO true l2 d6) as (P7 & F7 & O7). fold d7 in P7, F7, O7.
        assert (DI7 : dinv d7) by (subst d7; apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
        assert (MF7 : mf 1 d6 d7) by (subst d7; apply vnote_d_mf; [exact LL2| subst d6; rewrite P6, F6; exact PC2]).
        assert (PR07 : presP F (W17 F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W17 F)| exact PR7]]).
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 264) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
        { eapply rw_cells_transport; [exact DLW6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (SD24m7 : rw_cells psegs m7 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24m6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (DICTB7 : bytes_at psegs m7 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DICTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen7. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO DLR'. lia. }
        pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) DL7) as [DL7lo _].
        (* ==== +0xe98 (arm 17's code): keep(V, K_RAW, sc_dict, dlen) ==== *)
        apply implM_prefix'.
        eapply (u7_s4 _ (ac_sp F) (zlength dd) (A3 + 16) m7 FR7 fc7); [lia| lia| lia| clear - Y1 Y4 AH; lia| exact MEMI7| exact DL7lo| exact SD24m7|].
        apply evt_done. unfold U7_KEEP.
        (* sc_dict's block at m7 *)
        pose proof SCR7 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA7 & SCC7 & _ & _ & _).
        pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC7) as [_ SCC34'']. cbn [cells_size csize Nat.add] in SCC34''.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34'') as [SD24'' _].
        replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24'' by lia.
        assert (IN3L7 : In (pp3, A3'', 32784) (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; cbn; tauto).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN3L7) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
        assert (EA3 : A3'' = A3).
        { pose proof (rw_cells_C8_eqO _ _ _ _ SD24m7 SD24'') as E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by (clear - X1 X4 Y1 Y4 AH; lia). clear - E; lia. }
        subst A3''. clear X5.
        change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
        eapply implMD_bind.
        { eapply (keep_siteO_stmt_r2 F d7 st7 m7 _ LA7 LBL7 errv7 K_RAW dd (A3 + 16) (pp3, A3, 32784));
            [ exact AOK | exact V7 | exact REL7 | exact WF7 | exact BAND7 | exact CH7 | exact SCR7 | exact HP7 | exact LR7 | exact AEF7 | exact SO7 | exact PAY7 | exact CFG7
            | exact IB17 | exact IB27 | exact IB37 | exact ERR7 | exact UP7 | exact UR7 | exact MEMI7 | exact AUX7 | exact ST7 | exact DI7
            | subst d7 d6; rewrite P7, F7, P6, F6; exact PC2
            | left; reflexivity | exact DDB | clear - DLR'; lia | exact DICTB7
            | apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; cbn; tauto
            | cbn [blk_addr fst snd]; lia
            | cbn [blk_addr blk_size fst snd]; clear - DLR'; lia
            | unfold U7_RET_KEEP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
            | exact FRM7 ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (ra8 & u0' & u1' & u2' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3' & u4' & u5' & u6' & FR8 & fc8 & m8 & c8 & -> & FRM8 & MC8 & PR8 & DI8 & MF8 & _).
        cbn [snd] in MC8, DI8, MF8.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (PR08 : presP F (W17 F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W17 F)| exact PR8]]).
        assert (DL8 : rw_cells psegs m8 (ac_sp F + 264) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
        { eapply (rw_cells_presP_keepO F (winVP F) m7 m8); [exact DL7| exact PR8| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        assert (SH28 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
        { eapply (rw_cells_presP_keepO F (winVP F) m7 m8); [exact SH27| exact PR8| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        pose proof (pscratch_W17 F m m8 scr sc2 sc3 loc AOK SB0 SB0b SB0c SB2 PR08 (hn_band_of_parts F m8 _ whi h2 DL8 SH28)) as PSCR8.
        assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR08]).
        assert (MF68 : mf 1 d6 d8) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF7| exact MF8| lia| lia]).
        assert (MF08 : mf 8 d d8) by (replace 8 with (7 + 1) by reflexivity; eapply mf_trans; [exact MF6| exact MF68| lia| lia]).
        assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        rewrite (ret_pc_even U7_RET_KEEP) by (unfold U7_RET_KEEP; cbn; lia).
        eapply (u7_s5k _ 0 m8 FR8 fc8); [lia|].
        pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 7%N d d8 m m8 st8 c8 (rc_okZ 0)) as TL.
        unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
        replace (if 0 =? 0 then 0 else 1) with (rc_okZ 0) by (unfold rc_okZ, Z_OK, DSL_OK; reflexivity).
        eapply TL. unfold acct_pre.
        assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
        refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC8 (conj PSCR8 (conj PRA8 (conj DI8 (conj AF8 FRM8))))))))))); [lia| cbn; lia].
  Qed.

  (** the fixed statement: the x form (ArmStmtP.arm_stmtPx_of), then the budget lift (sites/du/ArmBud_r2,    ) *)
  Theorem U_A07_proof : U_A07_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A07_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 7%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 7%N U_A07_core) BK7 BKK7).
  Qed.
End ArmU7.
