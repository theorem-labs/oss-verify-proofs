(*                      (api r2          UBSAN, pin             ubsan         , lps         ): THE PROOF OF ROW U_A23 =
   ARM 23 (OP_INF_COPY) of the r2 UBSan target_run: U_A23_stmt (               , tree D17b/DU/Tr2/Seg/U_A23.v) =
   D17b/DU/Tr2/ArmStmtP.arm_stmtPxB 23.
   ROUTE (        UBSan section: dsl_step is inlined in the r2 UBSan target_run, so the walk has the plain shape): the plain
   11-15 proof w2 D17b/DP/Sp/P_icopyO.v (icopy_O, icopy_exit;       ) with the r2 UBSan offsets, frame and registers, and the
   11-15 UBSan route for the alloc (D17b/DU/Sp/U_copy.v: dsl_zalloc is a CALL on the UBSan pin, A_sites.zalloc_siteA).
   The machine pieces: src/U_A23_walk.v (u23_s0 .. u23_ok; merged into the published file).
   THE SECTION HYPOTHESES (R1,    , R3,    ,    ,    , C3; each with its 11-15 source in             /                    ):
   - laws of the free representation (   , arm_machP field shapes of D17b/DU/Tr2/ArmStmtP): LR_FRAME (lr_frame), LR_VM (lr_vm),
     LR_ARENA (lr_arena) <- 11-15 srep_def_frame / srep_inf_frame / trep_frame / trep_fp / trep_arena (P_icopyO.v l.144-152);
   - MALLOC : rmalloc_stmt (P_icopyO.v l.209), TW : towrite_stmt (l.158), Z23 (l.162), BK23 / BKK23 (   );
   - the shared sites (R3,    , all published in                  ): want_inf_site_stmtO_r2 (11-15 WI l.160),
     zalloc_siteA_r2 (11-15 UBSan A_sites.zalloc_siteA; plain ZINL23 l.164-291), icopy_call_site_r2 (11-15 ZI_COPY l.159 with
     the steps l.442-647), note_siteG_r2 (11-15 A_noteGO.note_siteG, used l.588 / l.649), hput_siteL_r2 = PendRep_r2's
     hput_siteL_stmt_r2 (11-15 HPUT l.161), acct_post_generic_r2 (11-15 ACCT l.213 + P_tails.tail_generic, used l.325-327).
   Library modules imported, BUILT in       (   ,    ): D17b/DU/Tr2/Sp/PA_fr_lib (minvc_reframe, presP_trans, implM_prefix',
   arena_chain_blocks_of), D17b/DU/Tr2/Sp/PA_minv (pconsts_transport), D17b/DU/Tr2/Sp/PA_hnO (presP_weakenO, presP_storeO,
   rw_cells_presP_keepO), D17b/DU/Tr2/Sp/PA_model (sdecZ_length, vnote_d_mf, vnote_d_dinv), du/ArmBud_r2 (arm_stmtPxB_of0).
   Local lemmas by     only where no built r2 twin exists (small, pure, same names, 11-15 source cited at each).
   r2 (      ): the     local copies of PA_hnO / PA_model lemmas replaced by the built DU twins (    "switch when built").
   r3 (      ):       's     note site (vnote_d_r2 = an abbreviation of PA_model.vnote_d,       l0r) makes the bridge rewrite a
   no-op: "try rewrite vnote_d_r2_eq" (builds under both site texts). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate Api14.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslRunD DslZlibD SpinePure ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_hnO PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_inf_site_stmtO_r2 dsl_zalloc_spec_r2 zalloc_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import PendRep_r2 icopy_call_site_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A23.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


(* ===================================================================== *)
(** ** The machine pieces (merged from src/U_A23_walk.v; its header follows) *)
(* ===================================================================== *)
(*                      (api r2          UBSAN, pin             ubsan         , lps         ): THE MACHINE PIECES OF ARM 23
   (OP_INF_COPY) on the r2 UBSan pin, the 11-15 plain texts carried to the r2 UBSan offsets and frame
   (D17b/DU/Tr2/PSpFrame: V @504 = P_V_OFF, hn out-cell @264 = P_S_OFF, frame 1312, rc register s10, accounting tail P_ACCT):
     11-15 D17b/DP/Sp/P_icopyO_head.v (w2 plain source): ic23_s0 .. ic23_s4  -> u23_s0 .. u23_s4;
     11-15 D17b/DP/Sp/P_cpputO.v (w2 plain source): cpput_s0, cpput_s1, cpfail_s -> u23_put, u23_ok, (the fail exit is inline in u23_s4).
   r2 UBSan listing (             ubsan target_run 0x0 0x3000; symbol + offset only):
     +0x1958 sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_inf                                   (u23_s0)
     +0x1968 li s10,2 ; bnez a0 (else j +0x2944) ; mv s1,a0 ; add a0,sp,504 ; li a1,112 ; jal dsl_zalloc       (u23_s1)
     +0x1984 bnez a0 (else j +0x2944) ; mv s0,a0 ; mv a1,s1 ; jal inflateCopy                                  (u23_s2)
     +0x1998 mv s1,a0 ; a1 = "inf_copy rc=%d\n" (AddrU.a_target_run_46) ; add a0,sp,504 ; mv a2,s1 ; jal dsl_note (u23_s3)
     +0x19b0 beqz s1 (to +0x2514) ; li s10,1 ; j +0x2944                                                      (u23_s4)
     +0x2514 ld a3,264(sp) ; add a0,sp,504 ; li a1,4 ; mv a2,s0 ; jal dsl_hput                                 (u23_put)
     +0x2528 li s10,0 ; j +0x2944                                                                             (u23_ok)
   r2 UBSan changes from the 11-15 plain route: offsets; V @504, hn @264; the rc register is s10 (plain s11); dsl_zalloc is a
   CALL in the UBSan pin (the plain 11-15 pin inlines it: ic23_s1 / ic23_s2's cap compare, malloc and memset are dsl_zalloc's
   body here, so u23_s1 ends at dsl_zalloc's entry and u23_s2 starts at its return); the source stream is in s1 and the copy
   in s0 (plain: s0 / s1); the LIBERR exit is inline (+0x19b4); every exit to the accounting tail goes to P_ACCT = +0x2944.
   RAW MACHINE LEVEL: no model, no invariant, no hypothesis. *)
Definition P_U23_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1958)).      (** = P_ARM_ENTRY 23 *)
Definition P_U23_RET_WI : Z := (addr! (AddrU.f_target_run + 0x1968)).     (** ra of the jal want_inf *)
Definition P_U23_RET_ZA : Z := (addr! (AddrU.f_target_run + 0x1984)).     (** ra of the jal dsl_zalloc *)
Definition P_U23_RET_COPY : Z := (addr! (AddrU.f_target_run + 0x1998)).   (** ra of the jal inflateCopy *)
Definition P_U23_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x19b0)).   (** ra of the jal dsl_note *)
Definition P_U23_PUT : Z := (addr! (AddrU.f_target_run + 0x2514)).        (** the put piece of arm 23 *)
Definition P_U23_RET_HPUT : Z := (addr! (AddrU.f_target_run + 0x2528)).   (** ra of its jal dsl_hput *)

Lemma P_U23_ENTRY_arm : P_U23_ENTRY = P_ARM_ENTRY 23.
Proof. vm_compute. reflexivity. Qed.

(** +0x1958: hn := 0 ; want_inf(V, &hn) *)
Lemma u23_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U23_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI W0 K. unfold P_U23_ENTRY, P_U23_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0x1968: s10 := 2 ; the NULL test ; s1 := the source stream ; dsl_zalloc(V, 112) (to its entry) *)
Lemma u23_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pv < 2^64 ->
  (* exit N: want_inf gave NULL: the accounting tail with s10 = 2 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit Z: at dsl_zalloc's entry with a0 = V, a1 = 112, s1 = the source *)
  (pv <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U23_RET_ZA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_dsl_zalloc) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR KN KZ.
  unfold P_U23_RET_WI, P_U23_RET_ZA, P_ACCT in *.
  (* li s10,2 ; bnez a0 *)
  zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  { subst pv. br_f B0. clear B0. zstep. apply KN. reflexivity. }
  br_t B0. clear B0.
  (* mv s1,a0 ; add a0,sp,504 ; li a1,112 ; jal dsl_zalloc *)
  zstep. zstep. zstep. zstep.
  apply KZ. exact PNZ.
Qed.

(** +0x1984: back from dsl_zalloc (a0 = the payload q, or 0): the NULL test ; s0 := q ; inflateCopy(q, the source) *)
Lemma u23_s2 : forall (Q : machine_state -> Prop) (SP q : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= q < 2^64 ->
  (* exit G: no grant: the accounting tail, s10 as it came *)
  (q = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (* exit C: at inflateCopy's entry: a0 = s0 = q, a1 = s1 = the source *)
  (q <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U23_RET_COPY) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 q) x9 (Z_to_bv 64 q) x9 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_inflateCopy) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 q) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_RET_ZA) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB QR KG KC.
  unfold P_U23_RET_ZA, P_U23_RET_COPY, P_ACCT in *.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec q 0) as [QZ|QNZ].
  { subst q. br_f B0. clear B0. zstep. apply KG. reflexivity. }
  br_t B0. clear B0.
  (* mv s0,a0 ; mv a1,s1 ; jal inflateCopy *)
  zstep. zstep. zstep.
  apply KC. exact QNZ.
Qed.

(** +0x1998: back from inflateCopy: s1 := rc ; dsl_note(V, "inf_copy rc=%d\n", rc) *)
Lemma u23_s3 : forall (Q : machine_state -> Prop) (SP : Z) (r : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U23_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 r (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 AddrU.a_target_run_46) r x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 r x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_RET_COPY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U23_RET_COPY, P_U23_RET_NOTE in *.
  zstep. zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x19b0: back from dsl_note: rc = 0 -> the put piece +0x2514 ; else s10 := 1 ; j +0x2944 (the LIBERR exit) *)
Lemma u23_s4 : forall (Q : machine_state -> Prop) (SP rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> -2^31 <= rcz < 2^31 ->
  (rcz <> 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 1) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs))) ->
  (rcz = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U23_PUT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 rcz) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB RC KF KP. unfold P_U23_RET_NOTE, P_U23_PUT, P_ACCT in *.
  (* beqz s1 *)
  zstep.
  destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
  - subst rcz. br_t B0. clear B0. apply KP. reflexivity.
  - if_cases B0.
    + exfalso. zify_cond B0.
      change 18446744073709551615 with (Z.ones 64) in B0. rewrite ?Z.land_ones in B0 by lia.
      clear -B0 RC RNZ. Z.div_mod_to_equations. lia.
    + zstep. zstep. apply KF. exact RNZ.
Qed.

(** +0x2514: a3 := hn ; a0 := V ; a1 := 4 (K_INF) ; a2 := s0 (the pending copy's word) ; jal dsl_hput *)
Lemma u23_put : forall (Q : machine_state -> Prop) (SP : Z) (hw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> rw_cells psegs m (SP + 264) [C8 hw] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U23_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 4) x8 hw x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_hput) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_PUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HW K. unfold P_U23_PUT, P_U23_RET_HPUT in *.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** +0x2528: back from dsl_hput: s10 := 0 ; j +0x2944 *)
Lemma u23_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U23_RET_HPUT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_U23_RET_HPUT, P_ACCT in *.
  zstep. zstep. exact K.
Qed.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation KILLDP := (z_killD zkillD_defP zkillD_infP : Z -> option DslZlib.zobj -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit).

(* ===================================================================== *)
(** ** Local lemmas (RULING      small, pure, the 11-15 name, source cited) *)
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

(** du/note_siteG_r2's vnote_d_r2 is D17b/DU/Tr2/Sp/PA_model's vnote_d (the same body;       's     pass makes it an abbreviation) *)
Lemma vnote_d_r2_eq : forall fold l (d : DS), vnote_d_r2 fold l d = vnote_d fold l d.
Proof. reflexivity. Qed.

(** the inlined choice byte is a 0-graded frame (11-15 D17b/DP/Sp/PA_model.v l.151 u8D_prstep + l.158 prstep_mf, composed;
    over du/PendRep_r2's u8D_r2, the same body as ArmD/A26D.u8D) *)
Lemma u8D_r2_mf0 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8D_r2 d)).
Proof.
  intros d LE. unfold u8D_r2. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply mf_refl; lia|].
  destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_icopyO.v l.121 (mf0_hput_shapeO), over u8D_r2 *)
Lemma mf0_hput_shapeO : forall (dA dk : DS) slot X, kill_frame (hclr slot (snd (u8D_r2 dA))) dk -> d_pc dA <= d_fe dA -> mf 0 dA (sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC.
  pose proof (u8D_r2_mf0 dA PC) as M.
  replace 0 with (0 + 0) by reflexivity. eapply mf_trans; [exact M| | lia| lia].
  destruct M. rewrite E. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/P_icopyO.v l.103 (zgrant_mf0O), over du/dsl_zalloc_spec_r2's zgrant (the same body) *)
Lemma zgrant_mf0O : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** 11-15 D17b/DP/Sp/P_icopyO.v l.108 / l.115 *)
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

(** arm 23 from inflateCopy's call on (11-15 D17b/DP/Sp/P_icopyO.v l.82 c23_kO; the hput's destructors as du/PendRep_r2's) *)
Definition c23_kU (z : zstrm) (ist : inflate_state) (hn : Z) : MD PState bptr DslZlib.zt DslZlib.zobj Z :=
  r <- ZHooksD.zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) ;;
  let '(od, rc) := r in
  znote ps_so set_so_ps (copy_line (s"inf_copy rc=") rc) ;;;
  match od with
  | Some dd => if rc =? Z_OK
               then (_ <- DslPrimD.dsl_hput DslZlib.Lz KILLDP K_INF (Some (ZO_inf z dd)) hn ;; DslPrimD.ret DSL_OK)
               else DslPrimD.ret DSL_LIBERR
  | None => DslPrimD.ret DSL_LIBERR
  end.

(** 11-15 D17b/DP/Sp/P_icopyO.v l.93 (op_inf_copy_unfoldO) *)
Lemma op_inf_copy_unfoldU : ZArmsGen.op_inf_copy raw_malloc raw_free ps_so set_so_ps =
  (w <- want_inf_mP ;;
   match w with
   | None => DslPrimD.ret DSL_SKIP
   | Some (slot, hn, z, st) =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then DslPrimD.ret DSL_SKIP else c23_kU z st hn
   end).
Proof. reflexivity. Qed.

(** the arm's window: V and the hn word at SPF + 264 (11-15 P_icopyO.v l.130 W23 = hnWinO F (SPF + 296); r2 UBSan: 264) *)
Definition W23 (F : actxP) (a : Z) : Prop := hnWinO F (ac_sp F + P_WIHN_OFF) a.

Section HnU.
  Context {rc : runConstT}.

  (** the constant band rides across a [presP] whose window misses it (11-15 P_icopyO.v l.216 band_presO; the r2 UBSan band
      has three pieces: C [SPF+48, +64), A [SPF+96, +144), B [SPF+152, +264)) *)
  Lemma band_presO : forall F (W : Z -> Prop) m m', PCONSTS_any F m -> presP F W m m' -> pactx_ok F ->
    (forall a, ac_sp F + P_BANDC_OFF <= a < ac_sp F + P_S_OFF -> ~ W a) -> PCONSTS_any F m'.
  Proof.
    intros F W m m' (af & rp & PCC & PCA & PCB) PR AOK NW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    exists af, rp. unfold PCONSTS in *. unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF in *.
    split; [| split].
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCC| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCA| exact PR| lia| cbn; lia|]. intros a Ha. apply NW. cbn in Ha. lia.
    - eapply (rw_cells_presP_keepO F W m m'); [exact PCB| exact PR| lia| rewrite const_cellsB_size; cbn; lia|].
      intros a Ha. apply NW. rewrite const_cellsB_size in Ha. cbn in Ha. lia.
  Qed.
End HnU.

Section Arm23U.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** laws of the free representation (     the arm_machP field shapes lr_frame, lr_vm, lr_arena of D17b/DU/Tr2/ArmStmtP) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  (** the libc contract, towrite, the model equation, the budget lift (C3,    , R4,    ) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis Z23 : zstepD 23%N = ZArmsGen.op_inf_copy raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK23 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 23%N.
  Hypothesis BKK23 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 23%N.
  (** the shared sites (R3,    ,                       ) *)
  Hypothesis want_inf_site_stmtO_r2 : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.
  Hypothesis icopy_call_site_r2 : icopy_call_site_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis hput_siteL_r2 : hput_siteL_stmt_r2 librep hp.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** EVERY EXIT (11-15 P_icopyO.v l.295 icopy_exit): at the accounting tail (P_ACCT) with s5 = 23 and s10 = rcv, the arm's
      post from the relation at the last memory; the scratch bands ride from the entry memory across the arm's window W23,
      the hn word is given at the last memory *)
  Lemma icopy_exitU : forall F (d dn : DS) (m mn : mem) (stn : PState) (cn : vmc) (rcv : Z) (scr sc2 sc3 loc h2 : list byte) (wn : word)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) (FRn : bvmap 5 word) (fcn : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> 0 <= rcv <= 2 ->
    MINVC F dn stn mn cn -> dinv dn -> arm_frame d dn ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    rw_cells psegs m (ac_sp F + 1152) [CB 56 loc] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
    presP F (W23 F) m mn -> rw_cells psegs mn (ac_sp F + 264) [C8 wn] -> frm0 fcn ->
    evt psegs (arm_postP librep hp F 23%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) (tt, account_fun (Z.of_N 23%N) rcv dn) stn)
      (MS (arm_regsP F x1 (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
             (Z_to_bv 64 23) (Z_to_bv 64 rcv) x28 x29 x30 x31)
          FRn (Z_to_bv 64 P_ACCT) fcn None mn (seg_rom psegs)).
  Proof.
    intros until fcn. intros AOK NOK NLE NSK RCB MCn DIn AFn SB0 SB1 SB2 SBL SH2 PRn HNn FRMn.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (NW : forall a, ~ (ac_sp F + 264 <= a < ac_sp F + 1152 + 56) -> ~ W23 F a)
      by (intros a Ha X; unfold W23, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X; lia).
    assert (SB0n : rw_cells psegs mn (ac_sp F) [CB 48 scr])
      by (eapply (rw_cells_presP_keepO F (W23 F) m mn); [exact SB0| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SB1n : rw_cells psegs mn (ac_sp F + 64) [CB 32 sc2])
      by (eapply (rw_cells_presP_keepO F (W23 F) m mn); [exact SB1| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SB2n : rw_cells psegs mn (ac_sp F + 144) [CB 8 sc3])
      by (eapply (rw_cells_presP_keepO F (W23 F) m mn); [exact SB2| exact PRn| lia| cbn; lia| intros a Ha; apply NW; cbn in Ha; lia]).
    assert (SBLn : rw_cells psegs mn (ac_sp F + 1152) [CB 56 loc]).
    { eapply (rw_cells_presP_keepO F (W23 F) m mn); [exact SBL| exact PRn| lia| cbn; lia|].
      intros a Ha X. unfold W23, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X. cbn in Ha. lia. }
    assert (SH2n : rw_cells psegs mn (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (W23 F) m mn); [exact SH2| exact PRn| lia| cbn; lia|].
      intros a Ha X. unfold W23, hnWinO, winVP, P_V_OFF, P_WIHN_OFF in X. cbn in Ha. lia. }
    assert (HLn : exists hl, rw_cells psegs mn (ac_sp F + 264) [CB 240 hl]).
    { assert (X : rw_cells psegs mn (ac_sp F + 264) ([] ++ [C8 wn; CB 232 h2] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact HNn|]. cbn [cells_size csize Nat.add].
        replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact SH2n. }
      pose proof (rw_cells_merge psegs mn _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
    assert (PSCRn : pscratch F mn).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF.
      split; [eexists; exact SB0n|]. split; [eexists; exact SB1n|]. split; [eexists; exact SB2n|]. split; [exact HLn| eexists; exact SBLn]. }
    assert (PRAn : presP F (winArmP F) m mn).
    { eapply presP_weakenO; [| exact PRn]. intros a X. unfold W23, hnWinO, winVP, winArmP, P_V_OFF, P_WIHN_OFF, P_S_OFF, P_SAVES_OFF in *. lia. }
    eapply (acct_post_generic_r2 LR_FRAME LR_VM F 23%N d dn m mn stn cn rcv x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
              x28 x29 x30 x31 FRn fcn).
    unfold acct_pre. split; [exact AOK|]. split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [exact RCB|].
    split; [cbn; lia|]. split; [exact MCn|]. split; [exact PSCRn|]. split; [exact PRAn|]. split; [exact DIn|]. split; [exact AFn| exact FRMn].
  Qed.

  (** THE ARM, the arm_stmtP form (     the core; the xB form below by du/ArmBud_r2) *)
  Theorem icopy_U : @arm_stmtP rc zstepD zkill_def zkill_inf zser_def zser_inf librep hp 23%N.
  Proof.
    unfold arm_stmtP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB1) & (sc3 & SB2) & (hl & SBH) & (loc & SBL)). unfold P_S_OFF, P_LOCALS_OFF in SBH, SBL.
    (* the S band: [264,272) the hn word | [272,504) *)
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SBH ltac:(reflexivity)) as SHs.
    cbn [mk_CB_cells app] in SHs.
    lazymatch type of SHs with rw_cells _ _ _ (CB 8 ?a :: CB 232 ?b :: _) => set (h1 := a) in SHs; set (h2 := b) in SHs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SHs) as SHw.
    cbn [zcells zjunks app map firstn skipn] in SHw. clear SHs.
    set (whn := zjunk _) in SHw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SHw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia.
    clear SHw.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 23%N d) with (zstepD 23%N d).
    rewrite Z23, op_inf_copy_unfoldU.
    unfold arm_regsP. rewrite <- P_U23_ENTRY_arm. unfold wz in *.
    (* ==== +0x1958: hn := 0 ; want_inf(V, &hn) ==== *)
    apply implM_prefix'. eapply (u23_s0 _ (ac_sp F) (Z_to_bv 64 whn) m FR fc); [lia| lia| exact MEMI| exact HN0|].
    intros m1 HN1 MU1 WM1 MI1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1)
      by (eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia]).
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W23 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 264) (ac_sp F + 272)); [exact HP| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. unfold W23, hnWinO, P_WIHN_OFF. right. split; lia. }
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    (* ==== w <- want_inf ==== *)
    eapply implMD_bind.
    { eapply (want_inf_site_stmtO_r2 F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (right; split; [reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_U23_RET_WI) by (unfold P_U23_RET_WI; cbn; lia).
    destruct (HNC ltac:(lia)) as (w2 & HN2 & HNV).
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PR02 : presP F (W23 F) m m2) by (eapply presP_trans; [exact PR01| exact PR2]).
    assert (AF2 : arm_frame d d2) by (eapply (mf_arm_frame 1); [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    destruct w as [[[[slot hnv] z] ist]|].
    2:{ (* ===== want_inf gave NULL: SKIP (+0x1968 -> the accounting tail with s10 = 2) ===== *)
      subst pv.
      apply implM_prefix'.
      eapply (u23_s1 _ (ac_sp F) 0 m2 FR2 fc2); [lia| lia| lia| |].
      - intros _. apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (icopy_exitU F d d2 m m2 st2 c2 DSL_SKIP scr sc2 sc3 loc h2 w2);
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC2| exact DI2| exact AF2| exact SB0| exact SB1| exact SB2
          | exact SBL| exact SH2| exact PR02| exact HN2| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ===== the source stream at pv: dsl_zalloc(V, 112) (the site zalloc_siteA_r2) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). cbn beta iota in HNV. subst w2.
    cbn beta iota zeta.
    apply implM_prefix'.
    eapply (u23_s1 _ (ac_sp F) pv m2 FR2 fc2); [lia| lia| lia| intros X; exfalso; lia|].
    intros _. apply evt_done.
    eapply implMD_bind.
    { change SIZEOF_z_stream with (Z.to_N 112).
      eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d2 st2 m2 c2 LA2 LBL2 errv2 (ac_sp F) 112 FR2 fc2);
        first [ exact AOK| exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LR2| exact AEF2| exact SO2| exact PAY2| exact CFG2
              | exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact MEMI2| exact AUX2| exact ST2| exact A16| exact FRM2
              | (unfold ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
    cbv beta. intros ok dz st4 ms4 PO.
    destruct PO as (q0' & q1' & q2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3' & q4' & q5' & q6' & m4 & errv4 & -> & ZC & CASE).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
    rewrite (ret_pc_even P_U23_RET_ZA) by (unfold P_U23_RET_ZA; cbn; lia).
    assert (PR04 : presP F (W23 F) m m4).
    { eapply presP_trans; [exact PR02|]. eapply presP_weakenO; [| exact PR24]. intros a H. unfold W23, hnWinO. left. exact H. }
    assert (BAND4 : PCONSTS_any F m4).
    { eapply (band_presO F (winVP F) m2 m4); [exact BAND2| exact PR24| exact AOK|]. intros a Ha X. unfold winVP, P_V_OFF, P_S_OFF, P_BANDC_OFF in *. lia. }
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK4 _ _ HN2); [lia| cbn; unfold P_V_OFF; lia]).
    destruct ok.
    2:{ (* ======== the arena refused: DSL_SKIP, nothing changed; back from dsl_zalloc with a0 = 0 ======== *)
      destruct CASE as (Edz & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst dz b0. cbn [negb].
      assert (MC4 : MINVC F d2 st4 m4 c2).
      { exists LA2, LBL2, errv4.
        split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
        split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|].
        split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST4| exact AUX4]. }
      apply implM_prefix'.
      eapply (u23_s2 _ (ac_sp F) 0 m4 FR2 fc2); [lia| lia| lia| |].
      - intros _. apply evt_done. apply implMD_ret. apply evt_done. cbn [fst snd].
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        eapply (icopy_exitU F d d2 m m4 st4 c2 DSL_SKIP scr sc2 sc3 loc h2 (Z_to_bv 64 hnv));
          [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_SKIP; lia| exact MC4| exact DI2| exact AF2| exact SB0| exact SB1| exact SB2
          | exact SBL| exact SH2| exact PR04| exact HN4| exact FRM2].
      - intros X. exfalso. apply X. reflexivity. }
    (* ======== granted: the fresh zeroed 128-byte block (p, A) heads the arena; back from dsl_zalloc with a0 = A + 16 ======== *)
    destruct CASE as (p & A & -> & -> & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4). cbn [negb].
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    apply implM_prefix'.
    eapply (u23_s2 _ (ac_sp F) (A + 16) m4 FR2 fc2); [lia| lia| lia| intros X; exfalso; lia|].
    intros _. apply evt_done.
    unfold c23_kU.
    (* ==== the copy call: the site icopy_call_site_r2 at inflateCopy's entry (a0 = s0 = A + 16, a1 = s1 = pv) ==== *)
    eapply implMD_bind.
    { eapply (icopy_call_site_r2 F d2 st2 st4 m2 m4 c2 LA2 LBL2 errv4 p A pv hnv slot z ist);
        [ exact AOK
        | unfold zinl_grantP; split; [exact ZC|]; split; [exact RBR|]; split; [exact LIVE|]; split; [exact V4|]; split; [exact REL4|];
          split; [exact WF4|]; split; [exact CH4|]; split; [exact SCR4|]; split; [exact HP4|]; split; [exact LR4| exact ZB4]
        | exact BAND4| exact IB12| exact IB22| exact IB32| exact DI2| exact PC2
        | pose proof (mf_alloc_n _ _ _ MF2); unfold ZI2_TICKS; lia
        | exact SLT| exact NTH| exact PWSL| exact PVP| exact HNR
        | unfold P_U23_RET_COPY; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
        | exact FRM2 ]. }
    cbv beta. intros [od rcv] d1 st1 ms1 PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m5 & -> & FRM5 & RCR & DI1 & MF1 & PR45 & FRK5 & OD).
    rewrite (ret_pc_even P_U23_RET_COPY) by (unfold P_U23_RET_COPY; cbn; lia).
    assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by (apply (FRK5 _ _ HN4); [lia| cbn; unfold P_V_OFF; lia]).
    assert (PR05 : presP F (W23 F) m m5).
    { eapply presP_trans; [exact PR04|]. eapply presP_weakenO; [| exact PR45]. intros a H. unfold W23, hnWinO. left. exact H. }
    set (cg := zgrow_c c2 A (16 + 112)) in *.
    set (dg := zgrant d2 p (16 + 112)) in *.
    assert (MFg : mf 0 d2 dg) by (apply zgrant_mf0O; exact PC2).
    assert (MF01 : mf 3 d d1).
    { replace 3 with (1 + 0 + ZI2_TICKS) by (unfold ZI2_TICKS; lia).
      eapply mf_trans; [eapply mf_trans; [exact MF2| exact MFg| lia| lia]| exact MF1| lia| unfold ZI2_TICKS; lia]. }
    assert (MFn : forall (dn : DS), mf 1 d1 dn -> mf 4 d dn).
    { intros dn M. replace 4 with (3 + 1) by lia. eapply mf_trans; [exact MF01| exact M| lia| lia]. }
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mf_pc _ _ _ MF01); pose proof (mf_fe _ _ _ MF01); lia).
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF01); lia).
    assert (TAGL : zlength (s"inf_copy rc=") <= 200) by (vm_compute; discriminate).
    assert (TAGB : Forall (fun ch => 0 <= ch < 256) (s"inf_copy rc=")) by (apply bytes_ok_s).
    pose proof (copy_line_lenO (s"inf_copy rc=") rcv TAGL) as LL1. pose proof (copy_line_bytesO (s"inf_copy rc=") rcv TAGB) as LB1.
    set (l1 := copy_line (s"inf_copy rc=") rcv) in *.
    (* ==== +0x1998: rc into s1 ; the note's arguments ==== *)
    apply implM_prefix'. eapply (u23_s3 _ (ac_sp F) (Z_to_bv 64 rcv) m5 FR1 fc1); [lia| lia|]. apply evt_done.
    cbv beta iota.
    destruct od as [dd|].
    + (* ======== Z_OK: the copy is pending, the note, then filed ======== *)
      destruct OD as (RC0 & P & nb & PL & MP5).
      eapply implMD_bind.
      { eapply (note_siteG_r2 P hp (pl_frame _ _ _ _ _ _ _ _ PL) (pl_vm _ _ _ _ _ _ _ _ PL) TW
                  F (ac_sp F) d1 st1 m5 cg ZF_inf_copy_rc l1 [PA_i rcv] AddrU.a_target_run_46 [] []);
          [ exact AOK | exact MP5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]
          | subst l1; apply zline_inf_copy; exact RCR
          | vm_compute; reflexivity
          | exact LL1
          | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MP6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MP6.
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by ((try rewrite vnote_d_r2_eq); apply vnote_d_dinv; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d1)) by ((try rewrite vnote_d_r2_eq); apply MFn; apply vnote_d_mf; [clear - LL1; lia| exact PC1]).
      rewrite (ret_pc_even P_U23_RET_NOTE) by (unfold P_U23_RET_NOTE; cbn; lia).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      (* ==== rc = 0: the put piece +0x2514: a3 := hn ; a0 := V ; a1 := 4 ; a2 := s0 ; dsl_hput(V, K_INF, the copy, n) ==== *)
      subst rcv. change (Z_OK =? Z_OK) with true. cbv iota.
      apply implM_prefix'.
      eapply (u23_s4 _ (ac_sp F) Z_OK m6 FR6 fc6); [lia| lia| unfold Z_OK; lia| intros X; exfalso; apply X; reflexivity| intros _].
      eapply (u23_put _ (ac_sp F) (Z_to_bv 64 hnv) m6 FR6 fc6); [lia| lia| exact HN6|]. apply evt_done.
      eapply implMD_bind.
      { eapply (hput_siteL_r2 P F (vnote_d_r2 true l1 d1) st6 m6 _ K_INF (ZO_inf z dd) (A + 16) hnv nb (ac_sp F) []);
          [ exact PL| exact AOK| exact MP6| exact DI6| apply rw_cells_nil17; lia| cbn; lia| exact A16| unfold ARM_STACK_P, KILL_STACK_P; lia
          | right; split; [reflexivity| exists z, dd; reflexivity]| exact HNR| unfold P_U23_RET_HPUT; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FRM6 ]. }
      cbv beta. intros slot7 d7 st7 ms7 PO7. unfold hputL_post_r2 in PO7.
      destruct PO7 as (ra7 & u0 & u1 & u2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & dk & c7' & -> & FRM7 & MC7 & FRc7 & PR67
                       & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7).
      assert (MF7 : mf 4 d d7).
      { rewrite Ed7. replace 4 with (4 + 0) by lia. eapply mf_trans; [exact MF06| eapply mf0_hput_shapeO; [exact KF7|]| lia| lia].
        pose proof (mf_pc _ _ _ MF06) as X1. pose proof (mf_fe _ _ _ MF06) as X2. lia. }
      assert (HN7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m6 m7); [exact HN6| exact PR67| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (PR07 : presP F (W23 F) m m7).
      { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [intros a H; unfold W23, hnWinO; left; exact H|]. eapply presP_trans; [exact PR56| exact PR67]. }
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      rewrite (ret_pc_even P_U23_RET_HPUT) by (unfold P_U23_RET_HPUT; cbn; lia).
      eapply u23_ok.
      eapply (icopy_exitU F d d7 m m7 st7 c7' DSL_OK scr sc2 sc3 loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_OK; lia| exact MC7| exact DI7
        | eapply (mf_arm_frame 4); [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact SB0| exact SB1| exact SB2| exact SBL| exact SH2| exact PR07| exact HN7| exact FRM7].
    + (* ======== the copy failed: the note; DSL_LIBERR through +0x19b4 ======== *)
      destruct OD as (RCN & MC5).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d1 st1 m5 cg ZF_inf_copy_rc l1 [PA_i rcv] AddrU.a_target_run_46 [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]; split; [split; [clear - RCR; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO]| exact I]
          | subst l1; apply zline_inf_copy; exact RCR
          | vm_compute; reflexivity
          | exact LL1
          | exact LB1
          | unfold zlength; cbn [length Z.of_nat]; lia
          | exact OB1
          | exact FRM5 ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (n0 & n1 & n2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      assert (DI6 : dinv (vnote_d_r2 true l1 d1)) by ((try rewrite vnote_d_r2_eq); apply vnote_d_dinv; [clear - LL1; lia| exact OB1| exact DI1]).
      assert (MF06 : mf 4 d (vnote_d_r2 true l1 d1)) by ((try rewrite vnote_d_r2_eq); apply MFn; apply vnote_d_mf; [clear - LL1; lia| exact PC1]).
      rewrite (ret_pc_even P_U23_RET_NOTE) by (unfold P_U23_RET_NOTE; cbn; lia).
      assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
      { eapply (rw_cells_presP_keepO F (winVP F) m5 m6); [exact HN5| exact PR56| lia| cbn; lia|]. intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      assert (PR06 : presP F (W23 F) m m6).
      { eapply presP_trans; [exact PR05|]. eapply presP_weakenO; [intros a H; unfold W23, hnWinO; left; exact H| exact PR56]. }
      cbv beta iota.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      eapply (u23_s4 _ (ac_sp F) rcv m6 FR6 fc6); [lia| lia| exact RCR| intros _| intros X; exfalso; apply RCN; rewrite X; reflexivity].
      eapply (icopy_exitU F d (vnote_d_r2 true l1 d1) m m6 st6 _ DSL_LIBERR scr sc2 sc3 loc h2 (Z_to_bv 64 hnv));
        [exact AOK| exact NOK| exact NLE| exact NSK| unfold DSL_LIBERR; lia| exact MC6| exact DI6
        | eapply (mf_arm_frame 4); [exact MF06| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]
        | exact SB0| exact SB1| exact SB2| exact SBL| exact SH2| exact PR06| exact HN6| exact FRM6].
  Qed.

  (** THE ROW: U_A23_stmt = arm_stmtPxB 23 (     du/ArmBud_r2.arm_stmtPxB_of0 from the core and BK23 / BKK23) *)
  Theorem U_A23_proof : U_A23_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A23_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 23%N
             (arm_stmtPx_of zstepD zkill_def zkill_inf zser_def zser_inf librep hp 23%N icopy_U) BK23 BKK23).
  Qed.
End Arm23U.
