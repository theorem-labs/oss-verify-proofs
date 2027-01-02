(*                      (api r2          PLAIN, pin            , lps         ): PROOF of the fixed statement
   D17b/DP/Tr2/Seg/P_A17.v P_A17_stmt (= Tr2/ArmStmtP.arm_stmtPxB .. 17, ARM 17 inf_getdict, entry target_run+0xb2c,
   exit target_run+0x3b2c),                 11-15 proof                        (getdict_O, l.124-538) and its machine pieces
   D17b/DP/Sp/P_getdict_head.v (og_s0 .. og_s5) by symbol plus offset.
   r2 changes (read off the r2 plain listing, target_run+0xb2c .. +0xbb8): every arm offset + 0x24; V = SPF + 520 (11-15 536);
   the dlen u32 = SPF + 280, the head of pscratch's line band [SPF+280, SPF+520) (11-15: SPF + 296 in the hn + S band); dsl.c's
   statics in s8 (11-15 s6); the shared accounting tail target_run+0x3acc (11-15 +0x3c88); frame 1328 (11-15 1344).
   Premises (        R1,    , R3, R7,    ,    ): the Section hypotheses below, each with its 11-15 source. Shared facts are R3 site
   statements of               (module root D17b.DP.Tr2.Sites,    ). Small pure lemmas without a built r2 twin are restated here
   under their 11-15 names (   ). The budget lift is ArmBud_r2.arm_stmtPxB_of0 (   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A17.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_inf_site_stmtO_r2 inflateGetDictionary_siteO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 report_siteGP_r2 keep_siteO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST *)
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
(** ** The machine pieces of arm 17 on r2 (11-15 P_getdict_head.v og_s0 .. og_s5, r2 offsets)  *)
(* ===================================================================== *)
(* The r2 listing (target_run+0xb2c .. +0xbb8):
     +0xb2c add a0,sp,520 ; li a1,0 ; jal want_inf                                      (og_s0)
     +0xb38 sw zero,280(sp) ; li s11,2 ; bnez a0,+0xb48 ; [+0xb44 j +0x3acc]
     +0xb48 ld a1,24(s8) ; bnez a1,+0xb54 ; [+0xb50 j +0x3acc]
     +0xb54 add a2,sp,280 ; jal inflateGetDictionary                                    (og_s1)
     +0xb5c lw a3,280(sp) ; mv s0,a0 ; auipc+add a1 = fmt ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note   (og_s2)
     +0xb78 bnez s0,+0xbb4 ; lw a4,280(sp) ; lui a0,0x8 ; bltu a0,a4,+0xbb4 ;
            ld a3,24(s8) ; auipc+add a1 = "  dict" ; add a0,sp,520 ; li a2,0 ; jal dsl_report         (og_s3)
     +0xba0 ld a2,24(s8) ; lwu a3,280(sp) ; add a0,sp,520 ; li a1,1 ; jal keep                        (og_s4)
     +0xbb4 snez s11,s0 ; j +0x3acc                                                     (og_s5) *)
Definition P_G_ENTRY : Z := (addr! (AddrP.f_target_run + 0xb2c)).       (** = P_ARM_ENTRY 17 *)
Definition P_G_RET_WI : Z := (addr! (AddrP.f_target_run + 0xb38)).      (** ra of the jal want_inf *)
Definition P_G_RET_IGD : Z := (addr! (AddrP.f_target_run + 0xb5c)).     (** ra of the jal inflateGetDictionary *)
Definition P_G_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0xb78)).    (** ra of the jal dsl_note *)
Definition P_G_RET_REPORT : Z := (addr! (AddrP.f_target_run + 0xba0)).  (** ra of the jal dsl_report *)
Definition P_IGD_TAIL : Z := (addr! (AddrP.f_target_run + 0xbb4)).      (** snez s11,s0 ; j +0x3acc (also keep's ra) *)
Definition P_G_WANT_INF : Z := AddrP.f_want_inf.
Definition P_INFLATEGETDICT : Z := AddrP.f_inflateGetDictionary.
Definition P_G_NOTE : Z := AddrP.f_dsl_note.
Definition P_G_REPORT : Z := AddrP.f_dsl_report.
Definition P_G_KEEP : Z := AddrP.f_keep.
Definition P_FMT_INF_GETDICT : Z := AddrP.a_target_run_18.   (** "inf_getdict rc=%d n=%u\n" *)
Definition P_STR_DICT : Z := AddrP.a_target_run_17.          (** "  dict" *)

Lemma P_G_ENTRY_arm : P_G_ENTRY = P_ARM_ENTRY 17.
Proof. vm_compute. reflexivity. Qed.

(** (11-15 P_getdict_head.land64_nzO, unchanged) *)
Lemma land64_nzO : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** +0xb2c: want_inf(V, NULL) *)
Lemma og_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_G_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_WANT_INF) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_G_ENTRY, P_G_WANT_INF, P_G_RET_WI in *.
  (* add a0,sp,520 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0xb38: back from want_inf (a0 = the stream word): dlen := 0, s11 := 2, the two NULL tests, inflateGetDictionary's call *)
Lemma og_s1 : forall (Q : machine_state -> Prop) (SP pv sdict : Z) (wlo whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C4 wlo; C4 whi] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (* s = NULL: the shared tail with s11 = 2 (DSL_SKIP) *)
  (forall m', pv = 0 -> rw_cells psegs m' (SP + 280) [C4 (Z_to_bv 64 0); C4 whi] -> munch [(SP + 280, SP + 284)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* s <> NULL: at inflateGetDictionary's entry, dict = sc_dict, &dlen = SP + 280 *)
  (forall m', pv <> 0 -> rw_cells psegs m' (SP + 280) [C4 (Z_to_bv 64 0); C4 whi] -> munch [(SP + 280, SP + 284)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_G_RET_IGD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 sdict) (Z_to_bv 64 (SP + 280))
                      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 (Z_to_bv 64 2) x28 x29 x30 x31)
           F (Z_to_bv 64 P_INFLATEGETDICT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SDR MI FR SD KS KC.
  assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity.
  unfold P_INFLATEGETDICT, P_G_RET_WI, P_G_RET_IGD, P_ACCT, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  pose proof (munch_refl [(SP + 280, SP + 284)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,280(sp) ; li s11,2 ; bnez a0 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x3acc *) zstep.
    eapply (KS _); [reflexivity| | exact MU| exact WM|]; assumption.
  - br_t B0. try clear B0.
    (* ld a1,24(s8) ; bnez a1 *)
    zstep. zstep. br_t B1. try clear B1.
    (* add a2,sp,280 ; jal inflateGetDictionary *)
    zstep. zstep.
    eapply (KC _); [exact PNZ| | exact MU| exact WM|]; assumption.
Qed.

(** +0xb5c: back from inflateGetDictionary (rc in a0, dlen written at SP + 280) -> the note's arguments; rc kept in s0 *)
Lemma og_s2 : forall (Q : machine_state -> Prop) (SP rcz dlen : Z) (whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C4 (Z_to_bv 64 dlen); C4 whi] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_G_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_FMT_INF_GETDICT)
                   (Z_to_bv 64 rcz) (Z_to_bv 64 dlen) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rcz) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_RET_IGD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL MI FR K. unfold P_G_NOTE, P_FMT_INF_GETDICT, P_G_RET_IGD, P_G_RET_NOTE in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw a3,280(sp) ; mv s0,a0 ; auipc a0 ; add a1,a0,fmt ; add a0,sp,520 ; mv a2,s0 ; jal dsl_note *)
  zstep. rewrite (sx32_small dlen) by lia || idtac.
  do 6 zstep. exact K.
Qed.

(** +0xb78: noted -> rc <> 0 or dlen > 32768: the tail at +0xbb4 | else the report's arguments *)
Lemma og_s3 : forall (Q : machine_state -> Prop) (SP rcz dlen sdict : Z) (whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> -2^31 <= rcz < 2^31 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C4 (Z_to_bv 64 dlen); C4 whi] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  (~ (rcz = 0 /\ dlen <= 32768) ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (if rcz =? 0 then 32768 else bv_unsigned x10)) x11 x12 x13
                      (Z_to_bv 64 (if rcz =? 0 then dlen else bv_unsigned x14)) x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_IGD_TAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 -> dlen <= 32768 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_G_RET_REPORT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_STR_DICT) (Z_to_bv 64 0)
                      (Z_to_bv 64 sdict) (Z_to_bv 64 dlen) x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_G_REPORT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC DL SDR MI FR SD KF KR.
  assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity.
  unfold P_G_REPORT, P_STR_DICT, P_IGD_TAIL, P_G_RET_NOTE, P_G_RET_REPORT, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* bnez s0,+0xbb4 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_f B0. try clear B0.
    (* lw a4,280(sp) ; lui a0,0x8 ; bltu a0,a4,+0xbb4 *)
    zstep. rewrite (sx32_small dlen) by lia || idtac. zstep. zstep.
    destruct (Z.lt_ge_cases 32768 dlen) as [GT|LE].
    + br_t B1. try clear B1. cbn [Z.eqb] in KF. apply KF. lia.
    + br_f B1. try clear B1.
      (* ld a3,24(s8) ; auipc a0 ; add a1,"  dict" ; add a0,sp,520 ; li a2,0 ; jal dsl_report *)
      do 6 zstep. apply KR; [reflexivity| exact LE].
  - br_t_by B0 ltac:(apply (land64_nzO rcz); [lia| exact RNZ| exact B0]). all: try clear B0.
    replace (rcz =? 0) with false in KF by (symmetry; apply Z.eqb_neq; exact RNZ).
    rewrite !MState.Z_to_bv_bv_unsigned in KF.
    apply KF. lia.
Qed.

(** +0xba0: reported -> keep(V, K_RAW, sc_dict, dlen)'s arguments and the call (keep returns to +0xbb4) *)
Lemma og_s4 : forall (Q : machine_state -> Prop) (SP dlen sdict : Z) (whi : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= dlen < 2^31 -> 0 < sdict < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 280) [C4 (Z_to_bv 64 dlen); C4 whi] ->
  rw_cells psegs m (PDSL_STATICS + 24) [C8 (Z_to_bv 64 sdict)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_IGD_TAIL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 1) (Z_to_bv 64 sdict) (Z_to_bv 64 dlen)
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_KEEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_G_RET_REPORT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DL SDR MI FR SD K.
  assert (HPS : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity.
  unfold P_G_KEEP, P_G_RET_REPORT, P_IGD_TAIL, PDSL_STATICS in *.
  pose proof (munch_refl ([] : list (Z * Z)) m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrP.d_dsl_alloc_armed + 24) with AddrP.d_sc_dict in SD by reflexivity.
  (* ld a2,24(s8) ; lwu a3,280(sp) ; add a0,sp,520 ; li a1,1 ; jal keep *)
  zstep. zstep.
  replace (zx32 (Z_to_bv 64 dlen)) with (Z_to_bv 64 dlen) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  zstep. zstep. zstep. exact K.
Qed.

(** +0xbb4: s11 := (s0 != 0), then j +0x3acc: the shared accounting tail with rc in s11 *)
Lemma og_s5 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_IGD_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_ACCT, P_IGD_TAIL in *.
  (* sltu x27,x0,x8 ; j +0x3acc *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nzO rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(* ===================================================================== *)
(** ** Small pure facts (RULING      restated under their 11-15 names, the 11-15 source named on each)  *)
(* ===================================================================== *)
(** 11-15 P_getdict.v l.63: inflateGetDictionary's model: a refused call hands back no bytes *)
Lemma igd_refused_nilO : forall s rcv dd, InflateApi2.inflateGetDictionary_m s = (rcv, dd) -> rcv <> Z_OK -> dd = [].
Proof.
  intros s rcv dd E NE. unfold InflateApi2.inflateGetDictionary_m in E.
  destruct (Inflate.inflateStateCheck s); [inversion E; reflexivity|].
  destruct (is_whave s =? 0); inversion E; subst; exfalso; apply NE; reflexivity.
Qed.

(** 11-15 PA_model.v l.67-79 (udigits_aux_length, udecZ_length, sdecZ_length) *)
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

(** 11-15 P_getdict.v l.72-84: the note's line *)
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

(** 11-15 P_infO_lib.v l.55-111 *)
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
(** 11-15 P_infO_lib.v l.125-136 *)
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
(** 11-15 P_arm_lib.v l.76 (implMD_bind_cps) and PA_fr_lib.v l.105 (implM_prefix') *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** a note's two register arguments as args_static wants them (11-15 P_infO_lib.v l.139-140) *)
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].

(** 11-15 PA_model.v l.172-193 (vnote_d_mf, vnote_d_dinv) and P_infO_lib.v l.119 (vnote_d_pcfeO), at note_siteG_r2's vnote_d_r2
    (its body is the 11-15 vnote_d word for word) *)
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

(** 11-15 PA_hnO.v l.67 (rw_cells_presP_keepO) and l.50 (presP_storeO), over the Tr2 presP *)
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
Lemma presP_storeO {rc : runConstT} : forall F st (L : list block) m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
  munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
  presP F W m m'.
Proof.
  intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

(* ===================================================================== *)
(** ** The arm's window on r2: V and the line band [SPF+280, SPF+520) (11-15 P_infO_lib.v l.145-167, 288 -> 280, 536 -> 520) *)
(* ===================================================================== *)
Definition W17 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + 280 <= a < ac_sp F + 520).
Lemma winVP_W17 : forall F a, winVP F a -> W17 F a.
Proof. intros F a H. left. exact H. Qed.
Lemma hnWin0_W17 : forall F a, hnWinO F 0 a -> W17 F a.
Proof. intros F a [H|[H _]]; [left; exact H| exfalso; apply H; reflexivity]. Qed.
Lemma W17_arm : forall F a, W17 F a -> winArmP F a.
Proof. intros F a [H|H]; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.

(** the line band as one CB 240 cell again, from the dlen word's two halves and the rest *)
Lemma line_band_of_parts : forall F m (wlo whi : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + 280) [C4 wlo; C4 whi] -> rw_cells psegs m (ac_sp F + 288) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + 280) [CB 240 hl].
Proof.
  intros F m wlo whi h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + 280) ([] ++ [C4 wlo; C4 whi; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_; _] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 280 + Z.of_nat 8) with (ac_sp F + 288) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** the four pscratch bands ride across a [presP F (W17 F)]; the line band is handed in at the end (11-15 pscratch_W17) *)
Lemma pscratch_W17 {rc : runConstT} : forall F m m' scr hn loc,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 264) [CB 8 hn] ->
  rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] ->
  presP F (W17 F) m m' -> (exists hl, rw_cells psegs m' (ac_sp F + 280) [CB 240 hl]) -> pscratch F m'.
Proof.
  intros F m m' scr hn loc AOK S0 SH S2 PR S1. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME in *.
  unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split; [exact S1|]]].
  - exists scr. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF in X. cbn in Ha. lia.
  - exists hn. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact SH| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF in X. cbn in Ha. lia.
  - exists loc. eapply (rw_cells_presP_keepO F (W17 F) m m'); [exact S2| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W17, winVP, P_V_OFF in X. cbn in Ha. lia.
Qed.

(* ===================================================================== *)
(** ** THE ARM                                                              *)
(* ===================================================================== *)
Section Arm17.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the librep laws the 11-15 proof derived from srep_def_frame .. trep_fp (P_getdict.v l.99-106, 119-120: LR_FRAME,
      LR_VM), as the arm_machP fields lr_frame / lr_vm over the free librep *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  (** 11-15 P_getdict.v l.109 (TW : towrite_stmt;    ) *)
  Hypothesis TW : towrite_stmt.
  (** 11-15 P_getdict.v l.117 (Z17); R4: unchanged (dsl.c fa6ddf48 l.1269-1281 = ZArmsGen.op_inf_getdict) *)
  Hypothesis Z17 : zstepD 17%N = ZArmsGen.op_inf_getdict raw_malloc raw_free ps_so set_so_ps.
  (** 11-15 P_getdict.v l.113 (WI) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  (** 11-15 P_getdict.v l.111 (ZI : zi_libDP srep_inf) with the LibRepP steps l.256-389 (R7): the arm-level site *)
  Hypothesis inflateGetDictionary_siteO_r2 : inflateGetDictionary_siteO_r2_stmt librep hp.
  (** 11-15 P_getdict.v l.397 / l.463 (A_noteGO.note_siteG, A_reportGO.report_siteGP, PROVED there from LR_FRAME, LR_VM, TW;
      R3 sites on r2) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  (** 11-15 P_getdict.v l.115 (KEEP) *)
  Hypothesis keep_siteO_stmt_r2 : keep_siteO_stmt_r2_stmt librep hp.
  (** 11-15 P_getdict.v l.121 (ACCT := P_infO_lib.acct_from_tailK) and P_tails.tail_generic (R3 site, row P_H1_ACCT) *)
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  (**      the budget keep facts at k = 17 (11-15: OrigPlainArmsO / ZdBudLiftP.LIFT_P, BudConc.bud_keep_nd, BlkConc.blk_keep_nd) *)
  Hypothesis BK17 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.
  Hypothesis BKK17 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.

  (** the arm's own dlen store [sw zero,280(sp)] keeps the relation (the 11-15 proof used PA_fr_lib.minvc_reframe; this is the
      proof of the built r2 D17b/DP/Tr2/Pf/P_fr_lib.minv_reframe with V's cell record kept) *)
  Lemma minvc_dlen17 : forall F (d : DS) st m m' c,
    pactx_ok F -> MemInvPc librep hp F d st m c ->
    munch [(ac_sp F + 280, ac_sp F + 284)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    MemInvPc librep hp F d st m' c.
  Proof.
    intros F d st m m' c AOK MI MU WM MI'.
    destruct MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    set (W := [(ac_sp F + 280, ac_sp F + 284)]) in MU.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + 1168)) by (subst W; repeat constructor; cbn; lia).
    exists LA, LBL, errv.
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. subst W. unfold P_V_OFF. cbn. lia. }
    split; [exact REL|]. split; [exact WF|].
    split. { destruct BAND as (af & rp & PB & PP). exists af, rp. unfold PCONSTS. split.
             - eapply rw_cells_transport; [exact PB| exact MU| exact WM|]. rewrite const_cells_size. subst W. unfold P_BAND_OFF. cbn. lia.
             - eapply rw_cells_transport; [exact PP| exact MU| exact WM|]. subst W. unfold P_PRIME_OFF. cbn. lia. }
    split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| reflexivity].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|].
    split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| subst W; cbn; lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** THE ARM, x form (11-15 getdict_O: arm_stmtP; the libc exit cells premise is not used) *)
  Theorem getdict_O : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 17%N.
  Proof.
    unfold arm_stmtPx.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM XK.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn0 & SBH) & (hl & SB1) & (loc & SB2)). unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SB1, SB2.
    (* ---- the model: split off the accounting; the arm's own step is op_inf_getdict ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 17%N d) with (zstepD 17%N d).
    rewrite Z17. unfold ZArmsGen.op_inf_getdict.
    unfold arm_regsP. rewrite <- P_G_ENTRY_arm. unfold wz in *.
    (* ==== +0xb2c: want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (og_s0 _ (ac_sp F) m FR fc); [lia| lia|]. apply evt_done.
    eapply implMD_bind.
    { pose proof want_inf_site_stmtO_r2 as WIs. unfold want_inf_site_stmtO_r2_stmt, P_V_OFF, P_WANT_INF in WIs.
      unfold P_G_WANT_INF.
      eapply (WIs F d st m c LA LBL errv 0);
        first [ exact AOK| exact V| exact REL| exact WF| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_G_RET_WI) by (unfold P_G_RET_WI; cbn; lia).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PR02 : presP F (W17 F) m m2) by (eapply presP_mono; [exact (hnWin0_W17 F)| exact PR2]).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (OB2 : d_out_bytes d2 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF2) as OBm; clear - OBm RM3; lia).
    (* the line band at m2 (want_inf's window is V only, hn = NULL), split: dlen [280,284) | [284,288) | [288,520) *)
    assert (SB1m2 : rw_cells psegs m2 (ac_sp F + 280) [CB 240 hl]).
    { eapply (rw_cells_presP_keepO F (hnWinO F 0) m m2); [exact SB1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    pose proof (rw_cells_split_CB psegs m2 (ac_sp F + 280) [] 240 hl [] [8; 232]%nat SB1m2 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
    pose proof (rw_cells_cb_words m2 (ac_sp F + 280) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w280 := zjunk _) in SBw.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + 280) [] (Z_to_bv 64 w280) [CB 232 h2] SBw) as SB4. cbn [app] in SB4. clear SBw.
    set (wlo := Z_to_bv 64 (zjunk (firstn 4 (le8 (Z_to_bv 64 w280))))) in SB4.
    set (whi := Z_to_bv 64 (zjunk (skipn 4 (le8 (Z_to_bv 64 w280))))) in SB4.
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SB4) as [FRw SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 280 + 8) with (ac_sp F + 288) in SH2 by lia.
    clear SB4.
    (* the statics' sc_dict cell and sc_dict's block *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN3L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== +0xb38: dlen := 0 ; s11 := 2 ; the NULL tests ==== *)
    apply implM_prefix'.
    eapply (og_s1 _ (ac_sp F) pv (A3 + 16) wlo whi m2 FR2 fc2);
      [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact FRw| exact SD24| |].
    - (* ===== want_inf gave NULL: DSL_SKIP ===== *)
      intros m3 PV0 FR3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      assert (MC3 : MemInvPc librep hp F d2 st2 m3 c2) by (eapply minvc_dlen17; [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3]).
      assert (SH2' : rw_cells psegs m3 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| cbn; lia]).
      assert (PR23 : presP F (W17 F) m2 m3).
      { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m3 (W17 F) (ac_sp F + 280) (ac_sp F + 284)); [exact HP2| exact AOK| lia| exact MU3| exact WM3|].
        intros a Ha. right. lia. }
      assert (PR3 : presP F (W17 F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
      pose proof (pscratch_W17 F m m3 scr hn0 loc AOK SB0 SBH SB2 PR3 (line_band_of_parts F m3 _ _ h2 FR3 SH2')) as PSCR3.
      assert (PRA3 : presP F (winArmP F) m m3) by (eapply presP_mono; [exact (W17_arm F)| exact PR3]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      (* the accounting, DSL_SKIP: the shared tail with s11 = 2 *)
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 17%N d d2 m m3 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC3 PSCR3 PRA3 DI2 AF2)
        as (WFC3 & V3' & MEMI3 & SP0 & SPB & PRM3 & TK).
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC3 m3 17 DSL_SKIP);
        [lia| unfold DSL_SKIP; lia| exact V3'| exact PRM3| exact MEMI3|].
      eapply TK. exact FRM2.
    - (* ===== want_inf gave the stream at pv: inflateGetDictionary(pv, sc_dict, &dlen = SPF + 280) ===== *)
      intros m3 PNZ FR3 MU3 WM3 MI3.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T3. cbn [negb].
      destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
      assert (MC3 : MemInvPc librep hp F d2 st2 m3 c2) by (eapply minvc_dlen17; [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3]).
      assert (SD24m3 : rw_cells psegs m3 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24| exact MU3| exact WM3| cbn; lia]. }
      assert (SH2' : rw_cells psegs m3 (ac_sp F + 288) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU3| exact WM3| cbn; lia]).
      assert (PR23 : presP F (W17 F) m2 m3).
      { eapply (presP_storeO F st2 (LA2 ++ LBL2) m2 m3 (W17 F) (ac_sp F + 280) (ac_sp F + 284)); [exact HP2| exact AOK| lia| exact MU3| exact WM3|].
        intros a Ha. right. lia. }
      assert (PR03 : presP F (W17 F) m m3) by (eapply presP_trans; [exact PR02| exact PR23]).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) FR3) as [FR3lo FR3hi]. cbn [cells_size csize Nat.add] in FR3hi. change (Z.of_nat 4) with 4 in FR3hi.
      (* ==== inflateGetDictionary (the arm-level site) ==== *)
      apply implM_prefix'.
      rewrite <- PWSL.
      eapply evt_cut.
      { pose proof inflateGetDictionary_siteO_r2 as IGs. unfold inflateGetDictionary_siteO_r2_stmt, P_INFLATEGETDICTIONARY_r2, P_S_OFF in IGs.
        unfold P_INFLATEGETDICT.
        eapply (IGs F d2 st2 m3 c2 slot z ist hnv (A3 + 16) (Z_to_bv 64 0));
          [exact AOK| exact MC3| exact SLT| exact NTH| exact SD24m3| clear - Y1 Y4 AH; lia| exact FR3lo| unfold P_G_RET_IGD; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity| exact FRM2]. }
      cbv beta. intros ms5 PO5. unfold igd_postO in PO5. rewrite EGD in PO5.
      destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & MC5 & DLC5 & DLR & DDB & SD24m5 & DICTB5 & PR35).
      apply evt_done.
      assert (DLC5' : rw_cells psegs m5 (ac_sp F + 280) [C4 (Z_to_bv 64 (zlength dd))]).
      { unfold P_S_OFF in DLC5. destruct (Z.eqb_spec rcv Z_OK) as [_|NE]; [exact DLC5|]. rewrite (igd_refused_nilO _ _ _ EGD NE). exact DLC5. }
      clear DLC5.
      assert (DLR' : 0 <= zlength dd <= 32768) by (pose proof (zlength_nonneg' dd); lia).
      (* the dlen word, the line band rest at m5: outside the site's window *)
      assert (FR3hi5 : rw_cells psegs m5 (ac_sp F + 280 + 4) [C4 whi]).
      { eapply (rw_cells_presP_keepO F _ m3 m5); [exact FR3hi| exact PR35| lia| cbn; lia|]. intros a Ha X. unfold P_S_OFF in X. cbn in Ha. lia. }
      assert (SH25 : rw_cells psegs m5 (ac_sp F + 288) [CB 232 h2]).
      { eapply (rw_cells_presP_keepO F _ m3 m5); [exact SH2'| exact PR35| lia| cbn; lia|]. intros a Ha X. unfold P_S_OFF in X. cbn in Ha. lia. }
      assert (DL5 : rw_cells psegs m5 (ac_sp F + 280) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
      { apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact DLC5'|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 4) with 4. exact FR3hi5. }
      assert (PR35' : presP F (W17 F) m3 m5) by (eapply presP_mono; [| exact PR35]; intros a Ha; right; unfold P_S_OFF in Ha; lia).
      assert (PR05 : presP F (W17 F) m m5) by (eapply presP_trans; [exact PR03| exact PR35']).
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      (* ==== +0xb5c: the note's arguments; rc kept in s0 ==== *)
      rewrite (ret_pc_even P_G_RET_IGD) by (unfold P_G_RET_IGD; cbn; lia).
      apply implM_prefix'.
      eapply (og_s2 _ (ac_sp F) rcv (zlength dd) whi m5 FR2 fc5); [lia| lia| exact RCR| lia| exact MEMI5| exact DL5|].
      apply evt_done.
      unfold P_G_NOTE, P_FMT_INF_GETDICT.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d2 st2 m5 c2 ZF_inf_getdict_rc _ [PA_i rcv; PA_u (zlength dd)] AddrP.a_target_run_18 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [li17 RCR|]; split; [lu17 DLR'| exact I]
          | unfold nl; apply U_zlines.zline_inf_getdict; [exact RCR| clear - DLR'; lia]
          | vm_compute; reflexivity
          | apply getdict_lineO_len
          | apply getdict_lineO_bytes
          | unfold zlength; cbn [length Z.of_nat]; lia
          | clear - OB2; lia
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6.
      set (l1 := s"inf_getdict rc=" ++ _ ++ _) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply getdict_lineO_len).
      pose proof (vnote_d_pcfeO true l1 d2) as (P6 & F6 & O6).
      assert (DI6 : dinv (vnote_d_r2 true l1 d2)) by (apply vnote_d_dinv; [clear - LL1; lia| clear - OB2; lia| exact DI2]).
      assert (MF6 : mf 2 d (vnote_d_r2 true l1 d2)).
      { replace 2 with (1 + 1) by reflexivity. eapply mf_trans; [exact MF2| apply vnote_d_mf; [clear - LL1; lia| exact PC2]| lia| lia]. }
      set (d6 := vnote_d_r2 true l1 d2) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c2 (zlength l1) (vnote_emitted_r2 c2 (zlength l1))) in *.
      assert (PR06 : presP F (W17 F) m m6) by (eapply presP_trans; [exact PR05| eapply presP_mono; [exact (winVP_W17 F)| exact PR6]]).
      rewrite (ret_pc_even P_G_RET_NOTE) by (unfold P_G_RET_NOTE; cbn; lia).
      (* the dlen word, the line band, the statics and the dictionary at m6 (the note writes below SPF, in V and in stdout) *)
      assert (DL6 : rw_cells psegs m6 (ac_sp F + 280) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact DL5| exact PR6| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (SH26 : rw_cells psegs m6 (ac_sp F + 288) [CB 232 h2]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact SH25| exact PR6| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (SD24m6 : rw_cells psegs m6 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24m5| exact MU6| exact WM6| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
      assert (DICTB6 : bytes_at psegs m6 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DICTB5| exact MU6|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO DLR'. lia. }
      pose proof MC6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI6 & ST6 & _).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite O6; clear - OB2 LL1; lia).
      (* ==== +0xb78: rc != 0 or dlen > 32768: the tail at +0xbb4 | else the report ==== *)
      apply implM_prefix'.
      eapply (og_s3 _ (ac_sp F) rcv (zlength dd) (A3 + 16) whi m6 FR6 fc6);
        [lia| lia| exact RCR| lia| clear - Y1 Y4 AH; lia| exact MEMI6| exact DL6| exact SD24m6| |].
      + (* ===== rc != Z_OK (dlen <= 32768 always): no report, DSL_LIBERR ===== *)
        intros NRZ.
        assert (RNZ : rcv <> 0) by (intros ->; apply NRZ; split; [reflexivity| lia]).
        destruct ((rcv =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (RNZ CN1). }
        apply evt_done. apply implMD_ret_bind17. apply implMD_ret. apply evt_done. cbn [fst snd].
        pose proof (pscratch_W17 F m m6 scr hn0 loc AOK SB0 SBH SB2 PR06 (line_band_of_parts F m6 _ _ h2 DL6 SH26)) as PSCR6.
        assert (PRA6 : presP F (winArmP F) m m6) by (eapply presP_mono; [exact (W17_arm F)| exact PR06]).
        assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 17%N d d6 m m6 st6 c6 (rc_okZ rcv) AOK NOK NLE NSK RCB MC6 PSCR6 PRA6 DI6 AF6)
          as (WFC6 & V6' & MEMI6' & SP0 & SPB & PRM6 & TK).
        eapply (og_s5 _ rcv m6 FR6 fc6); [exact RCR|].
        replace (if rcv =? 0 then 0 else 1) with (rc_okZ rcv) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
        eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c6 FR6 fc6 WFC6 m6 17 (rc_okZ rcv));
          [lia| exact RCB| exact V6'| exact PRM6| exact MEMI6'|].
        eapply TK. exact FRM6.
      + (* ===== rc = Z_OK, dlen <= 32768: report "  dict", keep(K_RAW, sc_dict, dlen), DSL_OK ===== *)
        intros R0 DLE. subst rcv.
        destruct ((0 =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT))%bool eqn:CND.
        2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND. unfold SC_DICT in CND. clear - CND DLE. lia. }
        apply evt_done. unfold P_G_REPORT, P_STR_DICT.
        apply implMD_bind_assoc17.
        eapply implMD_bind.
        { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d6 st6 m6 c6 (s"  dict") dd AddrP.a_target_run_17 (A3 + 16) 0 []);
            [ exact AOK | exact MC6 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
            | vm_compute; reflexivity
            | cbn; lia
            | lia
            | exact DDB | exact DICTB6 | clear - Y1; lia | clear - Y1 Y4 Y5 AH DLR'; zlen; lia
            | exact OB6
            | exact FRM6 ]. }
        cbv beta. intros [] d7 st7 ms7 PO7.
        destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR7 & MU7 & WM7).
        cbn [snd] in Ed7. subst d7.
        rewrite (ret_pc_even P_G_RET_REPORT) by (unfold P_G_RET_REPORT; cbn; lia).
        set (l2 := firstn 239 (report_line (s"  dict") 0 dd)) in *.
        assert (LL2 : zlength l2 <= 239) by (subst l2; zlen; rewrite length_firstn; clear; lia).
        set (d7 := vnote_d_r2 true l2 d6) in *.
        pose proof (vnote_d_pcfeO true l2 d6) as (P7 & F7 & O7). fold d7 in P7, F7, O7.
        assert (DI7 : dinv d7) by (subst d7; apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
        assert (MF7 : mf 1 d6 d7) by (subst d7; apply vnote_d_mf; [exact LL2| subst d6; rewrite P6, F6; exact PC2]).
        assert (PR07 : presP F (W17 F) m m7) by (eapply presP_trans; [exact PR06| eapply presP_mono; [exact (winVP_W17 F)| exact PR7]]).
        assert (DL7 : rw_cells psegs m7 (ac_sp F + 280) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
        { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact DL6| exact PR7| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        assert (SH27 : rw_cells psegs m7 (ac_sp F + 288) [CB 232 h2]).
        { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact SH26| exact PR7| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        assert (SD24m7 : rw_cells psegs m7 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
        { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SD24m6| exact MU7| exact WM7| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
        assert (DICTB7 : bytes_at psegs m7 (A3 + 16) (to_bytes dd)).
        { eapply bytes_at_transport; [exact DICTB6| exact MU7|]. unfold noteW_G_r2. rewrite to_bytes_length. cbn [disjoint_from fst snd]. zlen. unfold P_V_OFF. clear - Y1 Y4 Y5 CE AL ALO DLR'. lia. }
        pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
        (* ==== +0xba0: keep(V, K_RAW, sc_dict, dlen) ==== *)
        apply implM_prefix'.
        eapply (og_s4 _ (ac_sp F) (zlength dd) (A3 + 16) whi m7 FR7 fc7); [lia| lia| lia| clear - Y1 Y4 AH; lia| exact MEMI7| exact DL7| exact SD24m7|].
        apply evt_done. unfold P_G_KEEP.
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
        { pose proof keep_siteO_stmt_r2 as KPs. unfold keep_siteO_stmt_r2_stmt, P_V_OFF, P_KEEP_A in KPs.
          eapply (KPs F d7 st7 m7 _ LA7 LBL7 errv7 K_RAW dd (A3 + 16) (pp3, A3, 32784));
            [ exact AOK | exact V7 | exact REL7 | exact WF7 | exact BAND7 | exact CH7 | exact SCR7 | exact HP7 | exact LR7 | exact AEF7 | exact SO7 | exact PAY7 | exact CFG7
            | exact IB17 | exact IB27 | exact IB37 | exact ERR7 | exact UP7 | exact UR7 | exact MEMI7 | exact AUX7 | exact ST7 | exact DI7
            | subst d7 d6; rewrite P7, F7, P6, F6; exact PC2
            | left; reflexivity | exact DDB | clear - DLR'; lia | exact DICTB7
            | exact IN3L7
            | cbn [blk_addr fst snd]; lia
            | cbn [blk_addr blk_size fst snd]; clear - DLR'; lia
            | vm_compute; reflexivity
            | exact FRM7 ]. }
        cbv beta. intros [] d8 st8 ms8 PO8.
        destruct PO8 as (ra8 & u0' & u1' & u2' & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3' & u4' & u5' & u6' & FR8 & fc8 & m8 & c8 & -> & FRM8 & MC8 & PR8 & DI8 & MF8 & _).
        cbn [snd] in MC8, DI8, MF8.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (PR08 : presP F (W17 F) m m8) by (eapply presP_trans; [exact PR07| eapply presP_mono; [exact (winVP_W17 F)| exact PR8]]).
        assert (DL8 : rw_cells psegs m8 (ac_sp F + 280) [C4 (Z_to_bv 64 (zlength dd)); C4 whi]).
        { eapply (rw_cells_presP_keepO F (winVP F) m7 m8); [exact DL7| exact PR8| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        assert (SH28 : rw_cells psegs m8 (ac_sp F + 288) [CB 232 h2]).
        { eapply (rw_cells_presP_keepO F (winVP F) m7 m8); [exact SH27| exact PR8| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
        pose proof (pscratch_W17 F m m8 scr hn0 loc AOK SB0 SBH SB2 PR08 (line_band_of_parts F m8 _ _ h2 DL8 SH28)) as PSCR8.
        assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_mono; [exact (W17_arm F)| exact PR08]).
        assert (MF68 : mf 1 d6 d8) by (replace 1 with (1 + 0) by reflexivity; eapply mf_trans; [exact MF7| exact MF8| lia| lia]).
        assert (MF08 : mf 3 d d8) by (replace 3 with (2 + 1) by reflexivity; eapply mf_trans; [exact MF6| exact MF68| lia| lia]).
        assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        assert (RCB0 : 0 <= rc_okZ 0 <= 2) by (unfold rc_okZ, Z_OK, DSL_OK; cbn; lia).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 17%N d d8 m m8 st8 c8 (rc_okZ 0) AOK NOK NLE NSK RCB0 MC8 PSCR8 PRA8 DI8 AF8)
          as (WFC8 & V8' & MEMI8' & SP0 & SPB & PRM8 & TK).
        rewrite (ret_pc_even P_IGD_TAIL) by (unfold P_IGD_TAIL; cbn; lia).
        eapply (og_s5 _ 0 m8 FR8 fc8); [lia|].
        change (if 0 =? 0 then 0 else 1) with (rc_okZ 0).
        eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c8 FR8 fc8 WFC8 m8 17 (rc_okZ 0));
          [lia| exact RCB0| exact V8'| exact PRM8| exact MEMI8'|].
        eapply TK. exact FRM8.
  Qed.

  (** THE STATEMENT: the xB form by the shared budget lift (   ) *)
  Theorem P_A17_proof : P_A17_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A17_stmt.
    exact (ArmBud_r2.arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 17%N getdict_O BK17 BKK17).
  Qed.
End Arm17.
