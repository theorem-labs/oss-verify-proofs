(*                       ROW U_A12 = ARM 12 (OP_DEF_COPY) on the r2 UBSan pin (api r2         ,             ubsan         ,
   lps         ). Closed theorem U_A12_thm : U_A12_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp
   (D17b/DU/Tr2/Seg/U_A12.v = D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 12), librep and hp FREE (R1, R7).
   ROUTE: the 11-15 plain proof D17b/DP/Sp/P_dcopyO.v (dcopy_O, dcopy_exit; w2 plain-tactic source), with the r2 UBSan values,
   machine pieces from 11-15 D17b/DP/Sp/P_dcopyO_head.v (dc12_s0 .. dc12_s4) and P_cpputO.v (cpput_s0, cpput_s1, cpfail_s); the alloc step is the
   CALLED dsl_zalloc of the UBSan pin (11-15 UBSan route D17b/DU/Sp/A12.v), through du/zalloc_siteA_r2; the budget lift is
   du/ArmBud_r2.arm_stmtPxB_of0 (   ).
   r2 UBSan code (symbol + offset): target_run+0x930 .. +0x99c (own region), put piece target_run+0x2520 .. +0x252c, LIBERR exit
   target_run+0x19b4, accounting tail target_run+0x2944 (du/acct_post_r2) .. +0x29a0 (P_ARM_EXIT). R4: dsl.c l.1161-1174 =
   ZArmsGen.op_def_copy (Z12 kept). R6: arm 12 never reloads s6 (no PK_CFG).      no LO_FRAME needed (no stack-bound use).
   SECTION HYPOTHESES (each closed over the Section Variables; 11-15 source):
     LR_FRAME, LR_VM, LR_ARENA   arm_machP fields lr_frame / lr_vm / lr_arena (   )   P_dcopyO.v l.145-153 (srep/trep laws)
     MALLOC : rmalloc_stmt                                                          P_dcopyO.v l.210 ; DU/Sp/A12.v l.96
     TW : towrite_stmt                                                              P_dcopyO.v l.159
     want_def_site_stmtO_r2  (du/want_def_site_stmtO_r2.v d452b996)                 P_dcopyO.v l.161 WD
     zalloc_siteA_r2         (du/zalloc_siteA_r2.v 2a2413e6)                        DU/Sp/A_sites.v l.168 (DU/Sp/A12.v l.2-4)
     minv_reframe_r2         (du/minv_reframe_r2.v 8c21322b)                        P_dcopyO.v l.368 (minvc_reframe)
     acct_post_generic_r2    (du/acct_post_r2.v 3aacca57)                           P_dcopyO.v l.214 ACCT, P_tails.tail_generic
     dcopy_call_site_r2      (du/dcopy_call_site_r2.v         )                     P_dcopyO.v l.160 ZD_COPY (R7,    )
     note_siteG_r2           (du/note_siteG_r2.v 8ae56269)                          P_dcopyO.v l.606 (A_noteGO.note_siteG)
     hput_siteL_r2           (du/PendRep_r2.v         , hput_siteL_stmt_r2)         P_dcopyO.v l.162 HPUT (   )
     Z12 : zstepD 12 = ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps     P_dcopyO.v l.163
     BK12, BKK12 : bud_keep / blk_keep (fun _ => True) 12 (   )                     11-15 ArmBudP.arm_stmtPxB_of0's premises
   Small pure lemmas restated by     (11-15 source at each). Every proof is closed with Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import A_copyL.   (* copy_line, zline_def_copy: image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslZlibD ZHooksD SpinePure BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 want_def_site_stmtO_r2 minv_reframe_r2 acct_tailK_r2 acct_post_r2
  PendRep_r2 note_siteG_r2 icopy_call_site_r2 dcopy_call_site_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A12.   (* the row's fixed statement U_A12_stmt *)
Import U_A12.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Bytes.   (* the walk's *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** THE MACHINE PIECES (11-15 P_dcopyO_head.v dc12_s*, P_cpputO.v cpput_s* / cpfail_s; raw machine level) *)
(* ===================================================================== *)
Definition P_U12_ENTRY : Z := (addr! (AddrU.f_target_run + 0x930)).       (** = P_ARM_ENTRY 12 *)
Definition P_U12_RET_WD : Z := (addr! (AddrU.f_target_run + 0x940)).      (** ra of the jal want_def *)
Definition P_U12_RET_ZA : Z := (addr! (AddrU.f_target_run + 0x95c)).      (** ra of the jal dsl_zalloc *)
Definition P_U12_RET_COPY : Z := (addr! (AddrU.f_target_run + 0x970)).    (** ra of the jal deflateCopy *)
Definition P_U12_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x988)).    (** ra of the jal dsl_note *)
Definition P_U12_PUT : Z := (addr! (AddrU.f_target_run + 0x2520)).        (** the put piece (shared with +0x2514) *)
Definition P_U12_RET_HPUT : Z := (addr! (AddrU.f_target_run + 0x2528)).   (** ra of its jal dsl_hput *)
Definition P_U12_FAIL : Z := (addr! (AddrU.f_target_run + 0x19b4)).       (** the LIBERR exit (li s10,1 ; j +0x2944) *)

Lemma P_U12_ENTRY_arm : P_U12_ENTRY = P_ARM_ENTRY 12.
Proof. vm_compute. reflexivity. Qed.

(** +0x930: hn := 0 ; want_def(V, &hn) *)
Lemma u12_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U12_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_def) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_U12_ENTRY, P_U12_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x940: s10 := 2 ; the NULL test ; s1 := the source stream ; dsl_zalloc(V, 112) (to its entry) *)
Lemma u12_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 ->
  (* exit N: want_def gave NULL: the accounting tail with s10 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit Z: at dsl_zalloc's entry with a0 = V, a1 = 112, s1 = the source *)
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U12_RET_ZA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR KN KZ.
  unfold P_U12_RET_WD, P_U12_RET_ZA, P_ACCT in *.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. br_f B0. clear B0. zstep. apply KN. reflexivity. }
  br_t B0. clear B0.
  (* mv s1,a0 ; add a0,sp,504 ; li a1,112 ; jal dsl_zalloc *)
  zstep. zstep. zstep. zstep.
  apply KZ. exact PNZ.
Qed.

(** +0x95c: back from dsl_zalloc (a0 = the payload q, or 0): the NULL test ; s0 := q ; deflateCopy(q, the source) *)
Lemma u12_s2 : forall (Q : machine_state -> Prop) (SP q : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= q < 2^64 ->
  (* exit G: no grant: the accounting tail, s10 as it came *)
  (q = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit C: at deflateCopy's entry: a0 = s0 = q, a1 = s1 = the source *)
  (q <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U12_RET_COPY) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 q) x9 (Z_to_bv 64 q) x9 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_deflateCopy) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_RET_ZA) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB QR KG KC.
  unfold P_U12_RET_ZA, P_U12_RET_COPY, P_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  { subst q. br_f B0. clear B0. zstep. apply KG. reflexivity. }
  br_t B0. clear B0.
  (* mv s0,a0 ; mv a1,s1 ; jal deflateCopy *)
  zstep. zstep. zstep.
  apply KC. exact QNZ.
Qed.

(** +0x970: back from deflateCopy: s1 := rc ; dsl_note(V, "def_copy rc=%d\n", rc) *)
Lemma u12_s3 : forall (Q : machine_state -> Prop) (SP : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U12_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 r (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 AddrU.a_target_run_21) r x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_RET_COPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U12_RET_COPY, P_U12_RET_NOTE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x988: back from dsl_note: rc <> 0 -> +0x19b4 ; else a3 := hn ; a0 := V ; a1 := 3 (K_DEF) ; j +0x2520, the put piece *)
Lemma u12_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 -> rw_cells psegs m (SP + 264) [C8 hw] ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U12_FAIL) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3) x12 hw x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U12_PUT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC HW KF KP. unfold P_U12_RET_NOTE, P_U12_FAIL, P_U12_PUT in *.
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. clear B0. zstep. zstep. zstep. zstep. apply KP. reflexivity.
  - if_cases B0.
    + exfalso. zify_cond B0.
      change 18446744073709551615 with (Z.ones 64) in B0. rewrite ?Z.land_ones in B0 by lia.
      clear -B0 RC RNZ. Z.div_mod_to_equations. lia.
    + zstep. apply KF. exact RNZ.
Qed.

(** +0x2520: a2 := s0 (the pending stream's word) ; jal dsl_hput. The caller has a0 = V, a1 = the kind, a3 = n *)
Lemma uput_s0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U12_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x8 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_hput) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_U12_PUT, P_U12_RET_HPUT in *.
  zstep. zstep. exact K.
Qed.

(** +0x2528: back from dsl_hput: s10 := 0 ; j +0x2944 *)
Lemma uput_s1 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_U12_RET_HPUT, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

(** +0x19b4: the LIBERR exit: s10 := 1 ; j +0x2944 *)
Lemma ufail_s : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U12_FAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_U12_FAIL, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** THE ARM: helpers (   ), the Section, the core lemma and the row theorem *)
(* ===================================================================== *)

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the window of arm 12 at / above SPF: V and the hn word at SPF + 264 (11-15 P_dcopyO.v l.131 W12, UBSan values) *)
Definition W12 (F : actxP) (a : Z) : Prop := hnWinO_r2 F (ac_sp F + 264) a.

(* ===================================================================== *)
(** ** small pure lemmas restated by     (same names, 11-15 sources)    *)
(* ===================================================================== *)
(** 11-15                       (presP_refl / presP_trans / presP_mono; built twin only for DP:                        ) *)
Lemma presP_refl : forall F W m, presP F W m m.
Proof. intros F W m a Ha HC. split; [reflexivity| intros X; exact X]. Qed.
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 P12 P23 a Ha HC. destruct (P12 a Ha HC) as [E1 V1]. destruct (P23 a Ha HC) as [E2 V2].
  split; [congruence| intros X; apply V2, V1, X].
Qed.
Lemma presP_mono : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; exact HC].
Qed.

(** 11-15 D17b/DP/Sp/PA_hnO.v l.67 (rw_cells_presP_keepO) *)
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

Section Helpers.
Context {rc : runConstT}.

(** 11-15 D17b/DP/Sp/PA_hnO.v l.50 (presP_storeO) *)
Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
  munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) ->
  presP F W m m'.
Proof.
  intros F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclient, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

(** 11-15 D17b/DU/Sp/A_sites.v l.771 (implMD_bind_cps) and D17b/DU/Sp/U_fr_lib.v l.93 (implM_prefix') *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** the UBSan constant band (three runs, PSpFrame.PCONSTS) rides across a munch that misses it (11-15 PA_minv.pconsts_transport,
    the r2 UBSan bands: C [SPF+48, +64), A [SPF+96, +144), B [SPF+152, +264)) *)
Lemma pconsts_transportU : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BANDC_OFF) 16 -> disjoint_from W (ac_sp F + P_BAND_OFF) 48 -> disjoint_from W (ac_sp F + P_BANDB_OFF) 112 ->
  PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & PC1 & PC2 & PC3) MU WM D1 D2 D3. exists af, rp. unfold PCONSTS.
  split; [| split].
  - eapply rw_cells_transport; [exact PC1| exact MU| exact WM| exact D1].
  - eapply rw_cells_transport; [exact PC2| exact MU| exact WM| exact D2].
  - eapply rw_cells_transport; [exact PC3| exact MU| exact WM| rewrite const_cellsB_size; exact D3].
Qed.

(** the band rides across a [presP] whose window misses it (11-15 P_dcopyO.v l.210 band_presO, the UBSan bands) *)
Lemma band_presO : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
  (forall a, ac_sp F + P_BANDC_OFF <= a < ac_sp F + P_S_OFF -> ~ W a) -> PCONSTS_any F m'.
Proof.
  intros F W m m' (af & rp & PC1 & PC2 & PC3) PR AOK NW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
  unfold P_TR_FRAME, ARM_STACK_P, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF in *.
  exists af, rp. unfold PCONSTS, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *. split; [| split].
  - eapply (rw_cells_presP_keepO F W m m'); [exact PC1| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
  - eapply (rw_cells_presP_keepO F W m m'); [exact PC2| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
  - eapply (rw_cells_presP_keepO F W m m'); [exact PC3| exact PR| lia| rewrite const_cellsB_size; cbn; lia|].
    intros a Ha. apply NW. rewrite const_cellsB_size in Ha. cbn in Ha. lia.
Qed.
End Helpers.

(** 11-15 D17b/DP/Sp/P_infO_lib.v l.101 (mod64_mod32_gdO), l.111 (rw_cells_nil17),     *)
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v l.66-79 (udigits_aux_length, udecZ_length, sdecZ_length),     *)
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

(** 11-15 D17b/DP/Sp/P_dcopyO.v l.104 (zgrant_mf0O), l.109 (copy_line_lenO), l.116 (copy_line_bytesO),     *)
Lemma zgrant_mf0O : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Lemma copy_line_lenO : forall tag rc, zlength tag <= 200 -> 1 <= zlength (copy_line tag rc) <= 239.
Proof.
  intros tag rc LT. unfold copy_line, zlength, DslZlib.nl in *. cbv delta [DslBytes.byte] in *.
  pose proof (sdecZ_length rc) as L1. cbv delta [DslBytes.byte] in L1. generalize dependent (sdecZ rc). intros.
  rewrite !length_app. cbn [Datatypes.length]. lia.
Qed.
Lemma copy_line_bytesO : forall tag rc, Forall (fun ch => 0 <= ch < 256) tag -> Forall (fun ch => 0 <= ch < 256) (copy_line tag rc).
Proof.
  intros tag rc BT. unfold copy_line, DslZlib.nl.
  repeat first [exact BT| apply bytes_ok_sdecZ| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the note's D-state (du/note_siteG_r2's vnote_d_r2, the 11-15 PA_model.vnote_d text): 11-15 D17b/DP/Sp/PA_model.v l.172
    (vnote_d_mf), l.183 (vnote_d_dinv),     *)
Lemma vnote_d_mf_r2 : forall fold l (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mf 1 d (vnote_d_r2 fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_d_r2. destruct d; cbn -[Z.ltb Z.add DslBytes.fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add DslBytes.fnv_fold zlength].
  - constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add DslBytes.fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.
Lemma vnote_d_dinv_r2 : forall fold l (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 -> dinv d -> dinv (vnote_d_r2 fold l d).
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

(** dsl_hput's D-state step is a 0-graded frame (11-15 P_dcopyO.v l.122 mf0_hput_shapeO, over du/PendRep_r2's u8D_r2;
    its PA_model.prstep_mf / u8D_prstep steps inlined),     *)
Lemma mf0_hput_shapeO : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D_r2 dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC. rewrite E. unfold u8D_r2, hclr.
  destruct dA; cbn in *. destruct (Z.leb_spec d_fe d_pc); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** the model's arm 12 (definitional check against ZArmsGen; 11-15 P_dcopyO.v l.83 c12_kO, l.94 op_def_copy_unfoldO) *)
Definition c12_kO (z : zstrm) (ds : deflate_state) (hn : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) ;;
  let '(od, rc) := r in
  znote ps_so set_so_ps (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp.A_copyL.copy_line (s"def_copy rc=") rc) ;;;
  match od with
  | Some dd => if rc =? Z_OK
               then (_ <- DslPrimD.dsl_hput DslZlib.Lz (z_killD (zkillD_def raw_malloc raw_free) (zkillD_inf raw_malloc raw_free)) K_DEF (Some (ZO_def z dd)) hn ;; ret DSL_OK)
               else ret DSL_LIBERR
  | None => ret DSL_LIBERR
  end.

Lemma op_def_copy_unfoldO : ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps =
  (w <- want_def_mP_r2 ;;
   match w with
   | None => ret DSL_SKIP
   | Some (slot, hn, z, st) =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then ret DSL_SKIP else c12_kO z st hn
   end).
Proof. reflexivity. Qed.

Section Arm12U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the librep laws, the arm_machP field shapes (Tr2/ArmStmtP lr_frame, lr_vm, lr_arena); 11-15 P_dcopyO.v l.145-153 *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  (** the heap's contract and towrite (11-15 P_dcopyO.v l.159 TW, l.210 MALLOC) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  (** the shared sites (R3,    ) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.   (* 11-15 P_dcopyO.v l.161 WD *)
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.                 (* 11-15 DU/Sp/A12.v l.96 MALLOC + A_sites.zalloc_siteA *)
  Hypothesis minv_reframe_r2 : minv_reframe_r2_stmt librep hp.                 (* 11-15 P_dcopyO.v l.368 (minvc_reframe) *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.       (* 11-15 P_dcopyO.v l.214 ACCT + P_tails.tail_generic *)
  Hypothesis dcopy_call_site_r2 : dcopy_call_site_r2_stmt librep hp.           (* 11-15 P_dcopyO.v l.160 ZD_COPY (R7,    ) *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                               (* 11-15 P_dcopyO.v l.606 (A_noteGO.note_siteG) *)
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.                     (* 11-15 P_dcopyO.v l.162 HPUT (   ) *)
  (** the model op (R4: unchanged on r2) *)
  Hypothesis Z12 : zstepD 12%N = ZArmsGen.op_def_copy raw_malloc raw_free ps_so set_so_ps.   (* 11-15 P_dcopyO.v l.163 *)

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** EVERY EXIT (11-15 P_dcopyO.v l.296 dcopy_exit): at the accounting tail with s10 = rcv; the scratch bands ride from the
      entry memory across the arm's window, the hn word is given at the last memory *)
  Lemma dcopy_exit : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z) (scr sc2 sc3 loc h2 : list byte) (wn : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MINVC F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
    presP F (W12 F) m mn -> rw_cells psegs mn (ac_sp F + 264) [C8 wn] -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 12%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 12%N) rcv dn) stn)
      (MS (arm_regsP F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 12) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_TAIL_GENERIC) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn SB0 SB1 SB2 SBL SH2 PRn HNn FRMn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (NW : forall A n, ac_sp F <= A -> A + n <= ac_sp F + 264 \/ (ac_sp F + 272 <= A /\ A + n <= ac_sp F + 504) \/ ac_sp F + 1152 <= A ->
                   forall a, A <= a < A + n -> ~ W12 F a).
    { intros A n HA HR a Ha X. unfold W12, hnWinO_r2, winVP, P_V_OFF in X. lia. }
    assert (K : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A ->
                  A + Z.of_nat (cells_size cs) <= ac_sp F + 264 \/ (ac_sp F + 272 <= A /\ A + Z.of_nat (cells_size cs) <= ac_sp F + 504)
                  \/ ac_sp F + 1152 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 -> rw_cells psegs mn A cs).
    { intros A cs H HA HR HB. eapply (rw_cells_presP_keepO F (W12 F) m mn); [exact H| exact PRn| exact HA| exact HB|].
      apply (NW A); [exact HA| exact HR]. }
    unfold P_LOCALS_OFF in SBL.
    pose proof (K _ _ SB0 ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as SB0n.
    pose proof (K _ _ SB1 ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as SB1n.
    pose proof (K _ _ SB2 ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as SB2n.
    pose proof (K _ _ SBL ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as SBLn.
    pose proof (K _ _ SH2 ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)) as SH2n.
    assert (HLn : exists hl, rw_cells psegs mn (ac_sp F + P_S_OFF) [CB 240 hl]).
    { assert (X : rw_cells psegs mn (ac_sp F + 264) ([] ++ [C8 wn; CB 232 h2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact HNn|]. cbn [cells_size csize Nat.add].
        replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact SH2n. }
      pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (PSCRn : pscratch F mn).
    { split; [eexists; exact SB0n|]. split; [eexists; exact SB1n|]. split; [eexists; exact SB2n|]. split; [exact HLn|].
      eexists. unfold P_LOCALS_OFF. exact SBLn. }
    assert (PRAn : presP F (winArmP F) m mn).
    { eapply presP_mono; [| exact PRn]. intros a X. unfold W12, hnWinO_r2, winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
    eapply (acct_post_generic_r2 LR_FRAME LR_VM F 12%N d dn m mn stn cn rcv).
    unfold acct_pre. repeat (split; [first [eassumption| lia]|]). exact FRMn.
  Qed.

  (** 11-15                           l.232 (arena_chain_blocks_of; built twin only for DP),     *)
  Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
  Proof.
    intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
    destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
  Qed.

  Theorem dcopy_U_head : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 12%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SBH) & (loc & SBL)). unfold P_S_OFF in SBH.
    (* the hn + line band: [264,272) the hn word | [272,504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SBH ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SBs; set (h2 := b) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SBs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SHw SBs.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 12%N d) with (zstepD 12%N d).
    rewrite Z12, op_def_copy_unfoldO.
    unfold arm_regsP. rewrite <- P_U12_ENTRY_arm. unfold wz in *.
    (* ==== +0x930: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (u12_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (DJ1 : forall A n, A + n <= ac_sp F + 264 \/ ac_sp F + 272 <= A -> disjoint_from [(ac_sp F + 264, ac_sp F + 272)] A n).
    { intros A n HA. unfold disjoint_from. constructor; [cbn; lia| constructor]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| apply DJ1; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transportU; [exact BAND| exact MU1| exact WM1| apply DJ1; unfold P_BANDC_OFF; lia| apply DJ1; unfold P_BAND_OFF; lia| apply DJ1; unfold P_BANDB_OFF; lia]. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| apply DJ1; unfold P_V_OFF; lia]. }
    assert (MC1 : MemInvP librep hp F d st m1).
    { eapply (minv_reframe_r2 LR_FRAME LR_VM F d d st m m1 [(ac_sp F + 264, ac_sp F + 272)] c c LA LBL errv);
        first [ exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG
              | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1
              | exact MI1| exact ST1| exact V1| reflexivity| idtac ].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W12 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 264) (ac_sp F + 272)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. split; lia. }
    destruct MC1 as (c1 & LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_def ==== *)
    eapply implMD_bind.
    { eapply (want_def_site_stmtO_r2 F d st m1 c1 LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    unfold wz in *.
    rewrite (ret_pc_even P_U12_RET_WD) by (unfold P_U12_RET_WD; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PR02 : presP F (W12 F) m m2) by (eapply presP_trans; [exact PR01| exact PR2]).
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 6); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: SKIP (+0x944 -> the accounting tail with s10 = 2) ===== *)
      subst pv.
      apply implM_prefix'.
      eapply (u12_s1 _ (ac_sp F) 0 m2 FR2 fc2); [lia| lia| lia| |].
      - intros _. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (dcopy_exit F d d2 m m2 st2 c2 DSL_SKIP scr sc2 sc3 loc h2 w2);
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2| exact SB0| exact SB1| exact SB2
          | exact SBL| exact SH2| exact PR02| exact HN2| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ===== the source stream at pv: dsl_zalloc(V, 112) (the CALL, du/zalloc_siteA_r2) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst w2.
    apply implM_prefix'.
    eapply (u12_s1 _ (ac_sp F) pv m2 FR2 fc2); [lia| lia| lia| intros X; exfalso; lia|].
    intros PNZ. apply evt_done. cbn beta iota zeta.
    change SIZEOF_z_stream with (Z.to_N 112).
    eapply implMD_bind.
    { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d2 st2 m2 c2 LA2 LBL2 errv2 (ac_sp F) 112 FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact FRM2
              | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia| idtac ]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & m4 & errv4 & -> & ZC & CASE).
    unfold wz in *.
    rewrite (ret_pc_even P_U12_RET_ZA) by (unfold P_U12_RET_ZA; cbn; lia).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
    assert (PR04 : presP F (W12 F) m m4).
    { eapply presP_trans; [exact PR02|]. eapply presP_mono; [| exact PR24]. intros a H. left. exact H. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_BANDC_OFF, P_S_OFF in *. lia. }
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact HN2| exact PR24| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; back at +0x95c with a0 = 0 -> the accounting tail ======== *)
      destruct CASE as (Edz & -> & V4 & CH4 & SCR4 & HP4 & LR4). subst dz. cbn [negb].
      assert (MC4 : MINVC F d2 st4 m4 c2).
      { exists LA2, LBL2, errv4.
        split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
        split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
      apply implM_prefix'.
      eapply (u12_s2 _ (ac_sp F) 0 m4 FR2 fc2); [lia| lia| lia| |].
      - intros _. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (dcopy_exit F d d2 m m4 st4 c2 DSL_SKIP scr sc2 sc3 loc h2 (Z_to_bv 64 hnv));
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI2| exact AF2| exact SB0| exact SB1| exact SB2
          | exact SBL| exact SH2| exact PR04| exact HN4| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ======== granted: the fresh zeroed 128-byte block at A heads the arena; back at +0x95c with a0 = A + 16 ======== *)
    destruct CASE as (p & A & -> & -> & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4). cbn [negb].
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    assert (GP : zinl_grantP librep hp F d2 st2 c2 LA2 LBL2 m2 (ac_sp F) 112 st4 m4 errv4 p A).
    { unfold zinl_grantP. split; [exact ZC|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V4|]. split; [exact REL4|].
      split; [exact WF4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4| exact ZB4]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    apply implM_prefix'.
    eapply (u12_s2 _ (ac_sp F) (A + 16) m4 FR2 fc2); [lia| lia| lia| intros X; exfalso; lia|].
    intros _. apply evt_done.
    unfold c12_kO.
    (* ==== the copy call: du/dcopy_call_site_r2 at sp = SPF ==== *)
    eapply implMD_bind.
    { eapply (dcopy_call_site_r2 F d2 st2 st4 m2 m4 c2 LA2 LBL2 errv4 p A pv hnv slot z ds);
        first [ exact AOK| exact GP| exact BAND4| exact IB12| exact IB22| exact IB32| exact DI2| exact PC2| exact SLT| exact NTH| exact PWSL
              | exact HNR| exact FRM2| (unfold ZD_TICKS; pose proof (mf_alloc_n _ _ _ MF2); lia)| lia
              | (unfold P_U12_RET_COPY; vm_compute; reflexivity)| idtac ]. }
    cbv beta. intros [od rcv] d1 st5 ms5 PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR5 & fc5 & m5 & -> & FRM5 & RCR & DI1 & MF1 & PR45 & FRK5 & OD).
    unfold wz in *.
    rewrite (ret_pc_even P_U12_RET_COPY) by (unfold P_U12_RET_COPY; cbn; lia).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply FRK5; [exact HN4| lia| unfold P_V_OFF; cbn; lia]).
    set (cg := zgrow_c c2 A (16 + 112)) in *.
    set (dg := zgrant d2 p (16 + 112)) in *.
    assert (MFg : mf 6 d dg).
    { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF2| apply zgrant_mf0O; exact PC2| lia| lia]. }
    assert (MF01 : mf 11 d d1).
    { replace 11 with (6 + 5) by reflexivity. eapply mf_trans; [exact MFg| unfold ZD_TICKS in MF1; exact MF1| lia| lia]. }
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mf_pc _ _ _ MF01); pose proof (mf_fe _ _ _ MF01); lia).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF01); lia).
    assert (TAGL : zlength (s"def_copy rc=") <= 200) by (vm_compute; discriminate).
    assert (TAGB : Forall (fun ch => 0 <= ch < 256) (s"def_copy rc=")) by (apply bytes_ok_s).
    pose proof (copy_line_lenO (s"def_copy rc=") rcv TAGL) as LL1. pose proof (copy_line_bytesO (s"def_copy rc=") rcv TAGB) as LB1.
    assert (ZL1 : renders ZF_def_copy_rc [PA_i rcv] (copy_line (s"def_copy rc=") rcv)) by (apply zline_def_copy; exact RCR).
    set (l1 := copy_line (s"def_copy rc=") rcv) in *.
    assert (PR05 : presP F (W12 F) m m5).
    { eapply presP_trans; [exact PR04|]. eapply presP_mono; [| exact PR45]. intros a H. left. exact H. }
    assert (ARG : args_static_r2 ([Z_to_bv 64 rcv; a3'; a4'; a5'; a6'; a7'] ++ []) [PA_i rcv]).
    { cbn [args_static_r2 arg_static_r2 app]. split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]. }
    assert (FMT : fmt_static_r2 AddrU.a_target_run_21 ZF_def_copy_rc = true) by (vm_compute; reflexivity).
    assert (FPC : fp_calls (length ZF_def_copy_rc) ZF_def_copy_rc [PA_i rcv] = []) by (vm_compute; reflexivity).
    (* ==== +0x970: rc into s1 ; the note's arguments ==== *)
    apply implM_prefix'. eapply (u12_s3 _ (ac_sp F) (Z_to_bv 64 rcv) m5 FR5 fc5); [lia| lia|]. apply evt_done.
    cbv beta iota.
    destruct od as [dd|].
    + (* ======== Z_OK: the copy is PENDING (   ), the note under P, then dsl_hput files it ======== *)
      destruct OD as (RC0 & P & nb & PL & MP5).
      pose proof PL as [PLpv PLF PLV PLK PLC PLKD PLKI PLFI].
      eapply implMD_bind.
      { eapply (note_siteG_r2 P hp PLF PLV TW F (ac_sp F) d1 st5 m5 cg ZF_def_copy_rc l1 [PA_i rcv] AddrU.a_target_run_21 [] []);
          [ exact AOK | exact MP5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia | exact FMT | exact ARG | exact ZL1 | exact FPC | exact LL1 | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MP6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6, MP6. subst d6.
      unfold wz in *.
      rewrite (ret_pc_even P_U12_RET_NOTE) by (unfold P_U12_RET_NOTE; cbn; lia).
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv_r2; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 12 d (vnote_d_r2 true l1 d1)).
      { replace 12 with (11 + 1) by reflexivity. eapply mf_trans; [exact MF01| apply vnote_d_mf_r2; [clear - LL1; lia| exact PC1]| lia| lia]. }
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      cbv beta iota. rewrite RC0. replace (Z_OK =? Z_OK) with true by reflexivity. cbv iota.
      apply implM_prefix'.
      eapply (u12_s4 _ (ac_sp F) Z_OK (Z_to_bv 64 hnv) m6 FR6 fc6); [lia| lia| unfold Z_OK; lia| exact HN6| intros X; exfalso; apply X; reflexivity| intros RZ].
      eapply uput_s0. apply evt_done.
      eapply implMD_bind.
      { eapply (hput_siteL_r2 P F (vnote_d_r2 true l1 d1) st6 m6 _ K_DEF (ZO_def z dd) (A + 16) hnv nb (ac_sp F) []);
          [ exact PL| exact AOK| exact MP6| exact DI6| apply rw_cells_nil17; lia| cbn; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; lia
          | left; split; [reflexivity| exists z, dd; reflexivity]| exact HNR| unfold P_U12_RET_HPUT; vm_compute; reflexivity| exact FRM6 ]. }
      cbv beta. intros slot7 d7 st7 ms7 PO7. unfold hputL_post_r2 in PO7.
      destruct PO7 as (ra7 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & dk & c7 & -> & FRM7 & MC7 & FRc7 & PR67
                       & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      unfold wz in *.
      rewrite (ret_pc_even P_U12_RET_HPUT) by (unfold P_U12_RET_HPUT; cbn; lia).
      assert (MF7 : mf 12 d d7).
      { rewrite Ed7. replace 12 with (12 + 0) by lia. eapply mf_trans; [exact MF06| eapply mf0_hput_shapeO; [exact KF7|]| lia| lia].
        pose proof (vw_cur _ (di_wf _ DI6)) as (_ & X & _). exact X. }
      assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact HN6| exact PR67| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (PR07 : presP F (W12 F) m m7).
      { eapply presP_trans; [exact PR05|]. eapply presP_mono; [intros a H; left; exact H|]. eapply presP_trans; [exact PR56| exact PR67]. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply uput_s1.
      eapply (dcopy_exit F d d7 m m7 st7 c7 DSL_OK scr sc2 sc3 loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; lia| exact MC7| exact DI7
        | eapply (mf_arm_frame 12); [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact SB0| exact SB1| exact SB2| exact SBL| exact SH2| exact PR07| exact HN7| exact FRM7].
    + (* ======== rc <> Z_OK: the note under librep, then LIBERR (+0x98c -> +0x19b4 -> the accounting tail with s10 = 1) ======== *)
      destruct OD as (RCNZ & MC5).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d1 st5 m5 cg ZF_def_copy_rc l1 [PA_i rcv] AddrU.a_target_run_21 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia | exact FMT | exact ARG | exact ZL1 | exact FPC | exact LL1 | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia | exact OB1 | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MP6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6, MP6. subst d6.
      unfold wz in *.
      rewrite (ret_pc_even P_U12_RET_NOTE) by (unfold P_U12_RET_NOTE; cbn; lia).
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by (apply vnote_d_dinv_r2; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 12 d (vnote_d_r2 true l1 d1)).
      { replace 12 with (11 + 1) by reflexivity. eapply mf_trans; [exact MF01| apply vnote_d_mf_r2; [clear - LL1; lia| exact PC1]| lia| lia]. }
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (PR06 : presP F (W12 F) m m6).
      { eapply presP_trans; [exact PR05|]. eapply presP_mono; [intros a H; left; exact H| exact PR56]. }
      apply implM_prefix'.
      eapply (u12_s4 _ (ac_sp F) rcv (Z_to_bv 64 hnv) m6 FR6 fc6); [lia| lia| exact RCR| exact HN6| intros _| intros X; exfalso; apply RCNZ; unfold Z_OK; lia].
      eapply ufail_s. apply evt_done.
      cbv beta iota. apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (dcopy_exit F d (vnote_d_r2 true l1 d1) m m6 st6 _ DSL_LIBERR scr sc2 sc3 loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; lia| exact MP6| exact DI6
        | eapply (mf_arm_frame 12); [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact SB0| exact SB1| exact SB2| exact SBL| exact SH2| exact PR06| exact HN6| exact FRM6].
  Qed.

  (**      the model's budget and block keep facts at op 12 (image-free BudLift / BlkLift definitions); the composition
      discharges them from Z12 + 11-15 BudKeepB.kb_op12 / BlkKeepOps.kk_op12 *)
  Hypothesis BK12 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 12%N.
  Hypothesis BKK12 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 12%N.

  (** THE ROW: U_A12_stmt (D17b/DU/Tr2/Seg/U_A12.v) = arm_stmtPxB 12, by the shared lift du/ArmBud_r2.arm_stmtPxB_of0 *)
  Theorem U_A12_thm : U_A12_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A12_stmt.
    apply arm_stmtPxB_of0; [| exact BK12| exact BKK12].
    apply arm_stmtPx_of. exact dcopy_U_head.
  Qed.
End Arm12U.

