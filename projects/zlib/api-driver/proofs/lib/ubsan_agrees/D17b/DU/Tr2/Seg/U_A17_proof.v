(*                       target_run segment U_A17 = ARM 17 [inf_getdict] on the r2 UBSan pin (api r2         , pin            
           , lps         ), INLINED in target_run: D17b/DU/Tr2/Seg/U_A17.U_A17_stmt = D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 17.
                   11-15                        (getdict_O; plain-tactic source in w2) by symbol plus offset: in the r2 UBSan
   pin dsl_step is inlined, so the UBSan walk has the plain shape (       , UBSan section). The machine pieces are
   the first part of this file (ug_s0 .. ug_s5, the 11-15 og_s0 .. og_s5 on the r2 UBSan listing); the sites are Section hypotheses
   (        R1,    , R3, R7,    ,    ,    ,    ), each a published statement over the free librep / hp; the frame library is
         's BUILT D17b/DU/Tr2/Sp/{PA_fr_lib, PA_minv, PA_hnO, PA_model} (RULING    ); the small pure pieces are the second part of this file (RULING    ).
   Exits (as 11-15): want_inf = NULL -> DSL_SKIP (s10 = 2); rc != Z_OK -> +0x1950 with s10 = 1; rc = Z_OK -> report, keep,
   +0xeac, +0x1950 with s10 = 0; each closed by the accounting tail target_run+0x2944 (acct_post_generic_r2). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD BudDef BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_hnO PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 inflateGetDictionary_siteO_r2 note_siteG_r2 report_siteGP_r2 keep_siteO_stmt_r2 acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A17.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** * Part 1: the machine pieces (the r2 UBSan listing below) *)
(* ===================================================================== *)
(*                      (api r2          UBSAN, pin                     , lps         ): the machine pieces of ARM 17
   (OP_INF_GETDICT) inlined in target_run on the r2 UBSan pin,                 11-15                             (og_s0 .. og_s5;
   via          's r2 plain port src/P_A17_walk.v) by symbol plus offset. dsl_step is inlined in the r2 UBSan target_run, so
   the walk has the plain shape (       , UBSan section). Changes read off the r2 UBSan listing (dis/target_run.dis,
   target_run+0xe24 .. +0xeb0, +0x1950 .. +0x1958):
     - entry target_run+0xe24 = P_ARM_ENTRY 17 (D17b/DU/Tr2/PSpFrame);
     - V = SPF + 504; the dlen u32 = SPF + 264 = P_S_OFF, the head of pscratch's line band [SPF+264, SPF+504);
     - dsl.c's statics in s8 (x24) as on plain; 24(s8) = sc_dict;
     - rc in s10 (x26) (plain: s11), op index in s5 (x21); the arm's tail [snez s10,s0 ; j +0x2944] at target_run+0x1950
       (shared with the arm whose region ends there), the accounting tail P_ACCT = target_run+0x2944;
     - keep returns to target_run+0xeac [j +0x1950] (plain: keep's ra was the tail itself);
     - frame 1312.
   The listing (r2 UBSan):
     +0xe24 add a0,sp,504 ; li a1,0 ; jal want_inf                                          (ug_s0)
     +0xe30 sw zero,264(sp) ; li s10,2 ; bnez a0,+0xe40 ; [+0xe3c j +0x2944]
     +0xe40 ld a1,24(s8) ; bnez a1,+0xe4c ; [+0xe48 j +0x2944]
     +0xe4c add a2,sp,264 ; jal inflateGetDictionary                                        (ug_s1)
     +0xe54 lw a3,264(sp) ; mv s0,a0 ; auipc+add a1 = fmt ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note   (ug_s2)
     +0xe70 bnez s0,+0x1950 ; lw a4,264(sp) ; lui a0,0x8 ; bltu a0,a4,+0x1950 ;
            ld a3,24(s8) ; auipc+add a1 = "  dict" ; add a0,sp,504 ; li a2,0 ; jal dsl_report         (ug_s3)
     +0xe98 ld a2,24(s8) ; lwu a3,264(sp) ; add a0,sp,504 ; li a1,1 ; jal keep                        (ug_s4)
     +0xeac j +0x1950                                                                       (ug_s4k)
     +0x1950 snez s10,s0 ; j +0x2944                                                        (ug_s5) *)
Definition U_G_ENTRY : Z := (addr! (AddrU.f_target_run + 0xe24)).       (** = P_ARM_ENTRY 17 *)
Definition U_G_RET_WI : Z := (addr! (AddrU.f_target_run + 0xe30)).      (** ra of the jal want_inf *)
Definition U_G_RET_IGD : Z := (addr! (AddrU.f_target_run + 0xe54)).     (** ra of the jal inflateGetDictionary *)
Definition U_G_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0xe70)).    (** ra of the jal dsl_note *)
Definition U_G_RET_REPORT : Z := (addr! (AddrU.f_target_run + 0xe98)).  (** ra of the jal dsl_report *)
Definition U_G_RET_KEEP : Z := (addr! (AddrU.f_target_run + 0xeac)).    (** ra of the jal keep: [j +0x1950] *)
Definition U_IGD_TAIL : Z := (addr! (AddrU.f_target_run + 0x1950)).     (** snez s10,s0 ; j +0x2944 *)
Definition U_G_WANT_INF : Z := AddrU.f_want_inf.
Definition U_INFLATEGETDICT : Z := AddrU.f_inflateGetDictionary.
Definition U_G_NOTE : Z := AddrU.f_dsl_note.
Definition U_G_REPORT : Z := AddrU.f_dsl_report.
Definition U_G_KEEP : Z := AddrU.f_keep.
Definition U_FMT_INF_GETDICT : Z := AddrU.a_target_run_28.   (** "inf_getdict rc=%d n=%u\n" *)
Definition U_STR_DICT : Z := AddrU.a_target_run_27.          (** "  dict" *)

Lemma U_G_ENTRY_arm : U_G_ENTRY = P_ARM_ENTRY 17.
Proof. vm_compute. reflexivity. Qed.

(** (11-15 P_getdict_head.land64_nzO, unchanged) *)
Lemma land64_nzU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0xe24: want_inf(V, NULL) *)
Lemma ug_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_G_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_WANT_INF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold U_G_ENTRY, U_G_WANT_INF, U_G_RET_WI in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0xe30: back from want_inf (a0 = the stream word): dlen := 0, s10 := 2, the two NULL tests, inflateGetDictionary's call *)
Lemma ug_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (wlo whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 wlo; C4 whi] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: the shared accounting tail with s10 = 2 (DSL_SKIP) *)
  (forall m', pv = 0 -> rw_cells psegs m' (SP + 264) [C4 (Z_to_bv 64 0); C4 whi] -> munch [(SP + 264, SP + 268)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* s <> NULL: at inflateGetDictionary's entry, dict = sc_dict, &dlen = SP + 264 *)
  (forall m', pv <> 0 -> rw_cells psegs m' (SP + 264) [C4 (Z_to_bv 64 0); C4 whi] -> munch [(SP + 264, SP + 268)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_G_RET_IGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) (Z_to_bv 64 (SP + 264))
                      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_INFLATEGETDICT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  unfold U_INFLATEGETDICT, U_G_RET_WI, U_G_RET_IGD, P_ACCT, PDSL_STATICS in *.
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
    (* add a2,sp,264 ; jal inflateGetDictionary *)
    zstep. zstep.
    eapply (KC _); [exact PNZ| | exact MU| exact WM|]; assumption.
Qed.

(** +0xe54: back from inflateGetDictionary (rc in a0, dlen written at SP + 264) -> the note's arguments; rc kept in s0 *)
Lemma ug_s2 : forall (Q : machine_state -> Prop) (SP rcz dlen : Z) (whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 (Z_to_bv 64 dlen); C4 whi] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_G_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_FMT_INF_GETDICT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_IGD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold U_G_NOTE, U_FMT_INF_GETDICT, U_G_RET_IGD, U_G_RET_NOTE in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw a3,264(sp) ; mv s0,a0 ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s0 ; jal dsl_note *)
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

(** +0xe70: noted -> rc <> 0 or dlen > 32768: the tail at +0x1950 | else the report's arguments *)
Lemma ug_s3 : forall (Q : machine_state -> Prop) (SP rcz dlen sdict : Z) (whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 (Z_to_bv 64 dlen); C4 whi] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                      (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_IGD_TAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_G_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_STR_DICT) (Z_to_bv 64 0)
                      (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_G_REPORT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  unfold U_G_REPORT, U_STR_DICT, U_IGD_TAIL, U_G_RET_NOTE, U_G_RET_REPORT, PDSL_STATICS in *.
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
      (* ld a3,24(s8) ; auipc a0 ; add a1,"  dict" ; add a0,sp,504 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(apply (land64_nzU rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

(** +0xe98: reported -> keep(V, K_RAW, sc_dict, dlen)'s arguments and the call (keep returns to +0xeac) *)
Lemma ug_s4 : forall (Q : machine_state -> Prop) (SP dlen sdict : Z) (whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 264) [C4 (Z_to_bv 64 dlen); C4 whi] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_G_RET_KEEP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_KEEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  unfold U_G_KEEP, U_G_RET_REPORT, U_G_RET_KEEP, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrU.d_dsl_alloc_armed + 24) with AddrU.d_sc_dict in SD by reflexivity.
  (* ld a2,24(s8) ; lwu a3,264(sp) ; add a0,sp,504 ; li a1,1 ; jal keep *)
  zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  zstep. zstep. zstep. exact K.
Qed.

(** +0xeac: back from keep: j +0x1950 *)
Lemma ug_s4k : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IGD_TAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_G_RET_KEEP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U_G_RET_KEEP, U_IGD_TAIL in *.
  (* j +0x1950 *)
  zstep. exact K.
Qed.

(** +0x1950: s10 := (s0 != 0), then j +0x2944: the shared accounting tail with rc in s10 *)
Lemma ug_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  forall x26 : word,
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_IGD_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K x26. unfold P_ACCT, U_IGD_TAIL in *.
  (* sltu x26,x0,x8 ; j +0x2944 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nzU rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(* ===================================================================== *)
(** * Part 2: small pure pieces (RULING    ) *)
(* ===================================================================== *)
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(* ===================================================================== *)
(** ** monad glue                                                          *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/P_arm_lib.v:76 implMD_bind_cps) a D-bind in continuation-passing form *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v:126 implMD_ret_bind17) *)
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
(** (11-15 D17b/DP/Sp/P_infO_lib.v:134 implMD_bind_assoc17) *)
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(* ===================================================================== *)
(** ** small byte / cell facts (11-15 D17b/DP/Sp/P_infO_lib.v:52-118)       *)
(* ===================================================================== *)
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

(** a C8 cell read as two C4 cells (its low and high halves) *)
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

(** two readings of one 8-byte cell agree (11-15 P_infO_lib.v:85 rw_cells_C8_eqO) *)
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

(** an empty frame's cells (the inlined arm calls at sp = SPF) *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** a note's two register arguments as args_static wants them: a signed and an unsigned 32-bit value *)
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].

(* ===================================================================== *)
(** ** the model side of arm 17 (11-15 D17b/DP/Sp/P_getdict.v:62-84)        *)
(* ===================================================================== *)
(** inflateGetDictionary's model: a refused call hands back no bytes *)
Lemma igd_refused_nilO : forall s rcv dd, InflateApi2.inflateGetDictionary_m s = (rcv, dd) -> rcv <> Z_OK -> dd = [].
Proof.
  intros s rcv dd E NE. unfold InflateApi2.inflateGetDictionary_m in E.
  destruct (Inflate.inflateStateCheck s); [inversion E; reflexivity|].
  destruct (is_whave s =? 0); inversion E; subst; exfalso; apply NE; reflexivity.
Qed.

(** the note's line (udecZ_length / sdecZ_length:       's built D17b/DU/Tr2/Sp/PA_model) *)
Definition getdict_lineO (rcv n : Z) : list Z := s"inf_getdict rc=" ++ sdecZ rcv ++ s" n=" ++ udecZ n ++ nl.
Lemma getdict_lineO_len : forall r n, 1 <= zlength (getdict_lineO r n) <= 239.
Proof.
  intros r n. unfold getdict_lineO, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length r) as L1. pose proof (udecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma getdict_lineO_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (getdict_lineO r n).
Proof.
  intros r n. unfold getdict_lineO, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(* ===================================================================== *)
(** ** a note at the D-state: the DU note site's vnote_d_r2                 *)
(* ===================================================================== *)
(** the three 11-15 note facts restated over the DU note site's own definition vnote_d_r2 (a different constant from
    PA_model.vnote_d, so       's built PA_model lemmas do not apply to it): suffix _r2 as the definition's *)
(** (11-15 D17b/DP/Sp/P_infO_lib.v:120 vnote_d_pcfeO) *)
Lemma vnote_d_r2_pcfe : forall fold l (d : DS), d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.
(** (11-15 D17b/DP/Sp/PA_model.v:172 vnote_d_mf) *)
Lemma vnote_d_r2_mf : forall fold l d, zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
(** (11-15 D17b/DP/Sp/PA_model.v:183 vnote_d_dinv) *)
Lemma vnote_d_r2_dinv : forall fold l d, zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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
(** ** presP and the arm's window (11-15 D17b/DP/Sp/PA_hnO.v:42-79, P_infO_lib.v:145-301)   *)
(* ===================================================================== *)
(* presP_weakenO and rw_cells_presP_keepO:       's built D17b/DU/Tr2/Sp/PA_hnO (11-15 PA_hnO.v:42, :67) *)

(** the arm's window (11-15 P_infO_lib.v:145 W17, on the r2 UBSan frame): V, or the line band [SPF+264, SPF+504) where the
    arm keeps its dlen word *)
Definition W17 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_V_OFF).

Lemma winVP_W17 : forall F a, winVP F a -> W17 F a.
Proof. intros F a H. left. exact H. Qed.
Lemma hnWin0_W17 : forall F a, want_inf_site_stmtO_r2.hnWinO F 0 a -> W17 F a.
Proof. intros F a [H|[H _]]; [left; exact H| exfalso; apply H; reflexivity]. Qed.
Lemma dlenW_W17 : forall F a, ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 4 -> W17 F a.
Proof. intros F a H. right. unfold P_S_OFF, P_V_OFF in *. lia. Qed.
Lemma W17_arm : forall F a, W17 F a -> winArmP F a.
Proof. intros F a [H|H]; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.

Section ArmWin.
Context {rc : runConstT}.
(** (11-15 P_infO_lib.v:264 presP_armS, at S = []: the arm's own stores, below SPF or in the line band) *)
Lemma presP_armS0 : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_V_OFF)) W ->
  presP F (W17 F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + P_S_OFF <= x < ac_sp F + P_V_OFF))) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. destruct F1 as [F1|F1]; unfold P_S_OFF, P_V_OFF in *; lia. }
  unfold pclient, W17, winVP, plib_w, GLOBALS_TOP, P_V_OFF, P_S_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - apply OUT. lia.
Qed.

(** the line band as one CB 240 cell again, from its two pieces around the 4 + 4 byte word at SPF + 264 *)
Lemma line_band_of_parts : forall F m (wlo whi : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + P_S_OFF) [C4 wlo; C4 whi] -> rw_cells psegs m (ac_sp F + P_S_OFF + 8) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m wlo whi h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + P_S_OFF) ([] ++ [C4 wlo; C4 whi; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    change (Z.of_nat 8) with 8. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** (11-15 P_infO_lib.v:288 pscratch_W17, on the r2 UBSan bands) the four pscratch bands outside the line band ride across a
    [presP F (W17 F)]; the line band is handed in at the end *)
Lemma pscratch_W17 : forall F m m' scr sc2 sc3 loc,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc] ->
  presP F (W17 F) m m' -> (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) -> pscratch F m'.
Proof.
  intros F m m' scr sc2 sc3 loc AOK S0 S1 S2 S4 PR S3. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [| split; [| split; [exact S3|]]]].
  - exists scr. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF in X. cbn in Ha. lia.
  - exists sc2. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S1| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF in X. cbn in Ha. lia.
  - exists sc3. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S2| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF in X. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S4| exact PR| unfold P_LOCALS_OFF; lia| cbn; unfold P_LOCALS_OFF; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF in X, Ha. cbn in Ha. lia.
Qed.
End ArmWin.

(* ===================================================================== *)
(** * Part 3: the arm *)
(* ===================================================================== *)
Lemma P_TAIL_GENERIC_acct : P_TAIL_GENERIC = P_ACCT.
Proof. vm_compute. reflexivity. Qed.

Section ArmU17.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the arm_machP fields lr_frame / lr_vm (D17b/DU/Tr2/ArmStmtP), the r2 form of the 11-15 Section's srep_def_frame,
      srep_inf_frame, trep_frame, trep_fp (P_getdict.v:99-105, used through lr_frame_ok / lr_vm_ok l.119-120) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  (** rl's stdio for the note and the report (11-15 P_getdict.v:109;    ) *)
  Hypothesis TW : towrite_stmt.
  (** the arm family has op_inf_getdict at index 17 (11-15 P_getdict.v:117; R4: unchanged on r2) *)
  Hypothesis Z17 : zstepD 17%N = ZArmsGen.op_inf_getdict raw_malloc raw_free ps_so set_so_ps.
  (** the budget lift's two model facts (   ) *)
  Hypothesis BK17 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.
  Hypothesis BKK17 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.
  (** the sites (R3,                       ) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.                  (* 11-15 P_getdict.v:113 WI *)
  Hypothesis inflateGetDictionary_siteO_r2 : inflateGetDictionary_siteO_r2_stmt librep hp.    (* 11-15 P_getdict.v:111 ZI, R7 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                              (* 11-15 A_noteGO.note_siteG, P_getdict.v:397 *)
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.                                        (* 11-15 A_reportGO.report_siteGP, P_getdict.v:463 *)
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.                          (* 11-15 P_getdict.v:115 KEEP *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.                      (* 11-15 P_getdict.v:121 ACCT + P_tails.tail_generic *)

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  Theorem U_A17_core : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 17%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SB3) & (loc & SB4)).
    (* ---- the model: split off the accounting; the arm's own step is op_inf_getdict ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 17%N d) with (zstepD 17%N d).
    rewrite Z17. unfold ZArmsGen.op_inf_getdict.
    unfold arm_regsP. rewrite <- U_G_ENTRY_arm. unfold wz in *.
    (* ==== +0xe24: want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (ug_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { pose proof want_inf_site_stmtO_r2 as WIs. unfold want_inf_site_stmtO_r2_stmt, P_V_OFF in WIs.
      eapply (WIs F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even U_G_RET_WI) by (unfold U_G_RET_WI; cbn; lia).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PR02 : presP F (W17 F) m m2) by (eapply presP_weakenO; [exact (hnWin0_W17 F)| exact PR2]).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (OB2 : d_out_bytes d2 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF2) as MOB; clear - MOB RM3; lia).
    (* the line band at m2 (want_inf's window is V only, hn = NULL), split: dlen | [268,272) | [272,504) *)
    assert (SB3m2 : rw_cells psegs m2 (ac_sp F + P_S_OFF) [CB 240 hl]).
    { eapply (rw_cells_presP_keepO F (want_inf_site_stmtO_r2.hnWinO F 0) m m2); [exact SB3| exact PR2| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF, P_S_OFF in *; cbn in Ha; lia| apply X; reflexivity]. }
    pose proof (rw_cells_split_CB psegs m2 (ac_sp F + P_S_OFF) [] 240 hl [] [8; 232]%nat SB3m2 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m2 (ac_sp F + P_S_OFF) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + P_S_OFF) [] (Z_to_bv 64 w264) [CB 232 h2] SBw) as SB4c. cbn [app] in SB4c. clear SBw.
    set (wlo := Z_to_bv 64 (zjunk (firstn 4 (le8 (Z_to_bv 64 w264))))) in SB4c.
    set (whi := Z_to_bv 64 (zjunk (skipn 4 (le8 (Z_to_bv 64 w264))))) in SB4c.
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SB4c) as [FRw SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    clear SB4c.
    (* the statics' sc_dict cell and sc_dict's block *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== +0xe30: dlen := 0 ; s10 := 2 ; the NULL tests ==== *)
    apply implM_prefix'.
    eapply (ug_s1 _ (ac_sp F) pv (A3 + 16) wlo whi m2 FR2 fc2);
      [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact FRw| exact SD24| |].
    - (* ===== want_inf gave NULL: DSL_SKIP ===== *)
      intros m3 PV0 FR3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      (* the opened relation at m3: the dlen store [SPF+264, SPF+268) is in the line band, apart from V, the constant bands and
         the stack below SPF *)
      assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
      assert (BAND3 : PCONSTS_any F m3).
      { eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| | | ]; cbn; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia. }
      assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
      assert (MC3 : MINVC F d2 st2 m3 c2).
      { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d2 st2 m2 m3 _ c2 c2 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                    | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| reflexivity].
        all: try (eapply arena_chain_blocks_of; exact CH2).
        all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: unfold zlength in *; lia. }
      (* the scratch bands at m3, the window, the frame *)
      assert (SH2' : rw_cells psegs m3 (ac_sp F + P_S_OFF + 8) [CB 232 h2]).
      { eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| cbn; unfold P_S_OFF; lia]. }
      assert (PR23 : presP F (W17 F) m2 m3).
      { eapply (presP_armS0 F st2 LA2 LBL2 m2 m3); [exact HP2| exact AOK| exact MU3| exact WM3|].
        constructor; [cbn; right; unfold P_S_OFF, P_V_OFF; lia| constructor]. }
      assert (PR3 : presP F (W17 F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
      pose proof (pscratch_W17 F m m3 scr sc2 sc3 loc AOK SB0 SB1 SB2 SB4 PR3 (line_band_of_parts F m3 (Z_to_bv 64 0) whi h2 FR3 SH2')) as PSCR3.
      assert (PRA3 : presP F (winArmP F) m m3) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR3]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      (* the accounting, DSL_SKIP: the shared tail with s10 = 2 *)
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      rewrite <- P_TAIL_GENERIC_acct.
      eapply (acct_post_generic_r2 LR_FRAME LR_VM F 17%N d d2 m m3 st2 c2 DSL_SKIP).
      unfold acct_pre. refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC3 (conj PSCR3 (conj PRA3 (conj DI2 (conj AF2 FRM2)))))))))));
        [unfold DSL_SKIP; lia| cbn; lia].
    - (* ===== want_inf gave the stream at pv: inflateGetDictionary(pv, sc_dict, &dlen = SPF + 264) ===== *)
      intros m3 PNZ FR3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
      (* the opened relation at m3, as on the NULL exit *)
      assert (ST3 : stk psegs m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]).
      assert (BAND3 : PCONSTS_any F m3).
      { eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| | | ]; cbn; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; lia. }
      assert (V3 : VAT psegs m3 (ac_sp F + P_V_OFF) c2).
      { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
      assert (MC3 : MINVC F d2 st2 m3 c2).
      { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d2 d2 st2 m2 m3 _ c2 c2 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32
                    | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| reflexivity].
        all: try (eapply arena_chain_blocks_of; exact CH2).
        all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: unfold zlength in *; lia. }
      assert (SD24m3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3| cbn; lia]. }
      assert (SH2' : rw_cells psegs m3 (ac_sp F + P_S_OFF + 8) [CB 232 h2]).
      { eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| cbn; unfold P_S_OFF; lia]. }
      assert (PR23 : presP F (W17 F) m2 m3).
      { eapply (presP_armS0 F st2 LA2 LBL2 m2 m3); [exact HP2| exact AOK| exact MU3| exact WM3|].
        constructor; [cbn; right; unfold P_S_OFF, P_V_OFF; lia| constructor]. }
      assert (PR03 : presP F (W17 F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR3) as [FR3lo FR3hi]. cbn [cells_size csize Nat.add] in FR3hi. change (Z.of_nat 4) with 4 in FR3hi.
      clear V2 REL2 CH2 SCR2 LR2 AEF2 SO2 PAY2 CFG2 ERR2 UP2 UR2 MEMI2 ST2 AUX2 FRw FR3 SB3m2.
      (* ==== inflateGetDictionary (the DU site, sp = SPF) ==== *)
      apply implM_prefix'.
      eapply evt_cut.
      { pose proof inflateGetDictionary_siteO_r2 as IG. unfold inflateGetDictionary_siteO_r2_stmt in IG.
        specialize (IG F d2 st2 m3 c2 slot z ist hnv (A3 + 16) (Z_to_bv 64 0)).
        rewrite PWSL in IG. unfold wz, P_INFLATEGETDICTIONARY_r2 in IG.
        (eapply IG).
        (* the premises, dispatched by their shape (the       copy may or may not carry the        premise 0 <= sdict < 2^64) *)
        all: lazymatch goal with
             | |- pactx_ok _ => exact AOK
             | |- MemInvPc _ _ _ _ _ _ _ => exact MC3
             | |- (_ < _)%N => exact SLT
             | |- nthN _ _ _ = _ => exact NTH
             | |- rw_cells _ _ (PDSL_STATICS + 24) _ => exact SD24m3
             | |- rw_cells _ _ (ac_sp _ + _) _ => exact FR3lo
             | |- bv_unsigned _ mod 2 = 0 => unfold U_G_RET_IGD; vm_compute; reflexivity
             | |- frm0 _ => exact FRM2
             | |- 0 <= _ < 2^64 => clear - Y1 Y4 AH; lia
             end. }
      cbv beta. intros ms5 PO5. unfold igd_postO in PO5. rewrite EGD in PO5.
      destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & MC5 & DLC5 & DLR0 & DDB & SD24m5 & DICTB5 & PR35).
      apply evt_done.
      assert (DLC5' : rw_cells psegs m5 (ac_sp F + P_S_OFF) [C4 (Z_to_bv 64 (zlength dd))]).
      { destruct (Z.eqb_spec rcv Z_OK) as [_|NE]; [exact DLC5|]. rewrite (igd_refused_nilO _ _ _ EGD NE). exact DLC5. }
      clear DLC5.
      assert (DLR : 0 <= zlength dd <= 32768) by (pose proof (zlength_nonneg' dd); zlen; lia).
      (* ---- the line band (the dlen word now holds the length) at m5 ---- *)
      assert (FR3hi5 : rw_cells psegs m5 (ac_sp F + P_S_OFF + 4) [C4 whi]).
      { eapply (rw_cells_presP_keepO F _ m3 m5); [exact FR3hi| exact PR35| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
        intros a Ha X. cbn in Ha. lia. }
      assert (SH25 : rw_cells psegs m5 (ac_sp F + P_S_OFF + 8) [CB 232 h2]).
      { eapply (rw_cells_presP_keepO F _ m3 m5); [exact SH2'| exact PR35| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
        intros a Ha X. cbn in Ha. lia. }
      assert (DL5 : rw_cells psegs m5 (ac_sp F + P_S_OFF) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact DLC5'|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 4) with 4. exact FR3hi5. }
      assert (PR35W : presP F (W17 F) m3 m5) by (eapply presP_weakenO; [exact (dlenW_W17 F)| exact PR35]).
      assert (PR05 : presP F (W17 F) m m5) by (eapply presP_trans; [exact PR03| exact PR35W]).
      pose proof MC5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI5 & ST5 & _).
      clear FR3lo FR3hi FR3hi5 DLC5' SH2 SH2' MU3 WM3 SD24.
      (* ==== +0xe54: the note's arguments; rc kept in s0 ==== *)
      rewrite (ret_pc_even U_G_RET_IGD) by (unfold U_G_RET_IGD; cbn; lia).
      apply implM_prefix'.
      eapply (ug_s2 _ (ac_sp F) rcv (zlength dd) whi m5 FR2 fc5); [lia| lia| exact RCR| lia| exact MEMI5| exact DL5|].
      apply evt_done.
      unfold U_G_NOTE, U_FMT_INF_GETDICT.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d2 st2 m5 c2 ZF_inf_getdict_rc _ [PA_i rcv; PA_u (zlength dd)] AddrU.a_target_run_28 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear -ALO CE AL AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [lu17 DLR| exact I]
          | unfold nl; apply U_zlines.zline_inf_getdict; [exact RCR| clear - DLR; lia]
          | vm_compute; reflexivity
          | apply getdict_lineO_len
          | apply getdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB2; lia
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := s"inf_getdict rc=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply getdict_lineO_len).
      pose proof (vnote_d_r2_pcfe true l1 d2) as (P6 & F6 & O6).
      assert (DI6 : dinv (vnote_d_r2 true l1 d2)) by (apply vnote_d_r2_dinv; [clear - LL1; lia| clear - OB2; lia| exact DI2]).
      assert (MF6 : mf 2 d (vnote_d_r2 true l1 d2)).
      { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF2| apply vnote_d_r2_mf; [clear - LL1; lia| exact PC2]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d2) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c2 (zlength l1) (vnote_emitted_r2 c2 (zlength l1))) in *.
      assert (PR06 : presP F (W17 F) m m6) by (eapply presP_trans; [exact PR05| eapply presP_weakenO; [exact (winVP_W17 F)| exact PR6]]).
      rewrite (ret_pc_even U_G_RET_NOTE) by (unfold U_G_RET_NOTE; cbn; lia).
      (* the dlen word, the line band's tail, the statics and the dictionary at m6 (the note writes below SPF, in V and in stdout) *)
      assert (DL6 : rw_cells psegs m6 (ac_sp F + P_S_OFF) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
      { eapply rw_cells_transport; [exact DL5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF, P_S_OFF; clear - CE AL ALO; lia]. }
      assert (SH26 : rw_cells psegs m6 (ac_sp F + P_S_OFF + 8) [CB 232 h2]).
      { eapply rw_cells_transport; [exact SH25| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF, P_S_OFF; clear - CE AL ALO; lia]. }
      assert (SD24m6 : rw_cells psegs m6 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24m5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      assert (DICTB6 : bytes_at psegs m6 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DICTB5| exact MU6|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO DLR. lia. }
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite O6; clear - OB2 LL1; lia).
      (* ==== +0xe70: rc != 0 or dlen > 32768: the tail at +0x1950 | else the report ==== *)
      apply implM_prefix'.
      eapply (ug_s3 _ (ac_sp F) rcv (zlength dd) (A3 + 16) whi m6 FR6 fc6);
        [lia| lia| exact RCR| lia| clear - Y1 Y4 AH; lia| exact MEMI6| exact DL6| exact SD24m6| |].
      + (* ===== rc != Z_OK: no report, DSL_LIBERR ===== *)
        intros NRZ.
        assert (RNZ : rcv <> 0) by (intros ->; apply NRZ; split; [reflexivity| lia]).
        destruct ((rcv =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (RNZ CN1). }
        apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
        destruct (line_band_of_parts F m6 _ _ h2 DL6 SH26) as [hl6 HN6].
        pose proof (pscratch_W17 F m m6 scr sc2 sc3 loc AOK SB0 SB1 SB2 SB4 PR06 (ex_intro _ hl6 HN6)) as PSCR6.
        assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR06]).
        assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (ug_s5 _ rcv m6 FR6 fc6); [exact RCR|].
        rewrite <- P_TAIL_GENERIC_acct.
        replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
        eapply (acct_post_generic_r2 LR_FRAME LR_VM F 17%N d d6 m m6 st6 c6 (rc_okZ rcv)).
        unfold acct_pre. refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MC6 (conj PSCR6 (conj PRA6 (conj DI6 (conj AF6 FRM6)))))))))));
          cbn; lia.
      + (* ===== rc = Z_OK, dlen <= 32768: report "  dict", keep(K_RAW, sc_dict, dlen), DSL_OK ===== *)
        intros R0 DLE. subst rcv.
        destruct ((0 =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND. unfold SC_DICT in CND. clear - CND DLE. lia. }
        apply evt_done. unfold U_G_REPORT, U_STR_DICT.
        apply implMD_bind_assoc17.
        eapply implMD_bind.
        { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c6 (s"  dict") dd AddrU.a_target_run_27 (A3 + 16) 0 []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
            | vm_compute; reflexivity
            | cbn; lia
            | lia
            | exact DDB | exact DICTB6 | clear - Y1; lia | clear - Y1 Y4 AH DLR; zlen; lia
            | exact OB6
            | exact FRM6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
        rewrite (ret_pc_even U_G_RET_REPORT) by (unfold U_G_RET_REPORT; cbn; lia).
        set (l2 := firstn 239 (report_line (s"  dict") 0 dd)) in *.
        assert (LL2 : zlength l2 <= 239) by (subst l2; zlen; rewrite length_firstn; clear; lia).
        set (d7 := vnote_d_r2 true l2 d6) in *.
        pose proof (vnote_d_r2_pcfe true l2 d6) as (P7 & F7 & O7). fold d7 in P7, F7, O7.
        assert (DI7 : dinv d7) by (subst d7; apply vnote_d_r2_dinv; [exact LL2| exact OB6| exact DI6]).
        assert (MF7 : mf 1 d6 d7) by (subst d7; apply vnote_d_r2_mf; [exact LL2| subst d6; rewrite P6, F6; exact PC2]).
        assert (PR07 : presP F (W17 F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_weakenO; [exact (winVP_W17 F)| exact PR7]]).
        assert (DL7 : rw_cells psegs m7 (ac_sp F + P_S_OFF) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
        { eapply rw_cells_transport; [exact DL6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF, P_S_OFF; clear - CE AL ALO; lia]. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + P_S_OFF + 8) [CB 232 h2]).
        { eapply rw_cells_transport; [exact SH26| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF, P_S_OFF; clear - CE AL ALO; lia]. }
        assert (SD24m7 : rw_cells psegs m7 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24m6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (DICTB7 : bytes_at psegs m7 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DICTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO DLR. lia. }
        pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
        (* ==== +0xe98: keep(V, K_RAW, sc_dict, dlen) ==== *)
        apply implM_prefix'.
        eapply (ug_s4 _ (ac_sp F) (zlength dd) (A3 + 16) whi m7 FR7 fc7); [lia| lia| lia| clear - Y1 Y4 AH; lia| exact MEMI7| exact DL7| exact SD24m7|].
        apply evt_done. unfold U_G_KEEP.
        (* sc_dict's block at m7 *)
        pose proof SCR7 as (_ & _ & _ & _ & LA0'' & pp1 & pp2 & pp3 & pp4 & A1'' & A2'' & A3'' & A4'' & _ & _ & _ & ELA7 & SCC7 & _ & _ & _).
        pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC7) as [_ SCC34'']. cbn [cells_size csize Nat.add] in SCC34''.
        pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34'') as [SD24'' _].
        replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24'' by lia.
        assert (IN3L7 : In (pp3, A3'', 32784) (ac_lb F ++ LA7 ++ LBL7)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; cbn; tauto).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7 IN3L7) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5. clear X5.
        assert (EA3 : A3'' = A3).
        { pose proof (rw_cells_C8_eqO _ _ _ _ SD24m7 SD24'') as E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by (clear - X1 X4 Y1 Y4 AH; lia). clear - E; lia. }
        subst A3''.
        change (Z_to_bv 64 1) with (Z_to_bv 64 K_RAW).
        eapply implMD_bind.
        { eapply (keep_siteO_stmt_r2 F d7 st7 m7 _ LA7 LBL7 errv7 K_RAW dd (A3 + 16) (pp3, A3, 32784));
            [ exact AOK | exact V7 | exact REL7 | exact WF7 | exact BAND7 | exact CH7 | exact SCR7 | exact HP7 | exact LR7 | exact AEF7 | exact SO7 | exact PAY7 | exact CFG7
            | exact IB17 | exact IB27 | exact IB37 | exact ERR7 | exact UP7 | exact UR7 | exact MEMI7 | exact AUX7 | exact ST7 | exact DI7
            | subst d7 d6; rewrite P7, F7, P6, F6; exact PC2
            | left; reflexivity | exact DDB | clear - DLR; lia | exact DICTB7
            | apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; cbn; tauto
            | cbn [blk_addr fst snd]; lia
            | cbn [blk_addr blk_size fst snd]; clear - DLR; lia
            | vm_compute; reflexivity
            | exact FRM7 ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (ra8 & u0' & u1' & u2' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3' & u4' & u5' & u6' & FR8 & fc8 & m8 & c8 & -> & FRM8 & MC8 & PR8 & DI8 & MF8 & _).
        cbn [snd] in MC8, DI8, MF8.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (PR08 : presP F (W17 F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_weakenO; [exact (winVP_W17 F)| exact PR8]]).
        assert (DL8 : rw_cells psegs m8 (ac_sp F + P_S_OFF) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
        { eapply (rw_cells_presP_keepO F (winVP F) m7 m8); [exact DL7| exact PR8| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
          intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in X, Ha. cbn in Ha. lia. }
        assert (SH28 : rw_cells psegs m8 (ac_sp F + P_S_OFF + 8) [CB 232 h2]).
        { eapply (rw_cells_presP_keepO F (winVP F) m7 m8); [exact SH27| exact PR8| unfold P_S_OFF; lia| cbn; unfold P_S_OFF; lia|].
          intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF in X, Ha. cbn in Ha. lia. }
        destruct (line_band_of_parts F m8 _ _ h2 DL8 SH28) as [hl8 HN8].
        pose proof (pscratch_W17 F m m8 scr sc2 sc3 loc AOK SB0 SB1 SB2 SB4 PR08 (ex_intro _ hl8 HN8)) as PSCR8.
        assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_weakenO; [exact (W17_arm F)| exact PR08]).
        assert (MF68 : mf 1 d6 d8) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF7| exact MF8| lia| lia]).
        assert (MF08 : mf 3 d d8) by (replace 3 with (2 + 1) by reflexivity; eapply mf_trans; [exact MF6| exact MF68| lia| lia]).
        assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        rewrite (ret_pc_even U_G_RET_KEEP) by (unfold U_G_RET_KEEP; cbn; lia).
        eapply ug_s4k.
        eapply (ug_s5 _ 0 m8 FR8 fc8); [lia|].
        rewrite <- P_TAIL_GENERIC_acct.
        replace (if 0 =? 0 then 0 else 1) with (rc_okZ 0) by (unfold rc_okZ, Z_OK, DSL_OK; reflexivity).
        eapply (acct_post_generic_r2 LR_FRAME LR_VM F 17%N d d8 m m8 st8 c8 (rc_okZ 0)).
        unfold acct_pre. refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB0 (conj _ (conj MC8 (conj PSCR8 (conj PRA8 (conj DI8 (conj AF8 FRM8)))))))))));
          cbn; lia.
  Qed.

  (** the x form, then the xB form by the shared budget lift (     sites/du/ArmBud_r2.v, PROVED) *)
  Theorem U_A17_proof : U_A17_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A17_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 17%N); [| exact BK17| exact BKK17].
    apply arm_stmtPx_of. exact U_A17_core.
  Qed.
End ArmU17.
