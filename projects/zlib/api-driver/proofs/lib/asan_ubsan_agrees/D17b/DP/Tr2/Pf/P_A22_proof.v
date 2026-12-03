(*                       PROOF of the fixed statement P_A22_stmt (                = D17b/DP/Tr2/Seg/P_A22.v): ARM 22
   (OP_INF_SYNC) of target_run on the r2 PLAIN pin (           , driver         ), entry target_run+0xfbc, exit
   target_run+0x3b2c. Port of the 11-15 D17b/DP/Sp/P_syncO.v (sync_O; plain-tactic source in w2) over the r2 vocabulary
   (Tr2/{PSpFrame, ArmStmtP}) with the FREE librep / hp (        R1,    , R7), the shared sites of               (R3,    ,
      ,    ), the r2 model op Op22_r2 (R4) and the budget lift ArmBud_r2 (   ).
   The machine steps of the arm's own 37 instructions are os22_s0 .. os22_s6 below (11-15 P_syncO_head.v); every callee is a site.
   Closing theorem: P_A22_proof : P_A22_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp (inner: sync_core, arm_stmtPx).
   Section Hypotheses (name : statement -- 11-15 source):
     LR_FRAME : LR_FRAME_law librep            -- arm_machP.lr_frame (   ); 11-15 P_syncO.v l.129 LR_FRAME (from l.96-106)
     LR_VM : LR_VM_law librep                  -- arm_machP.lr_vm (   ); l.130 LR_VM
     LR_ZSTRM : arm_machP.lr_zstrm's shape     -- (   ); 11-15 LibRepP.slot_rep / pay_arena_sub, l.455-474
     TW : towrite_stmt                         -- l.112 TW (   )
     WI : want_inf_site_stmtO_r2_stmt          -- l.114 WI (A_wantinfO_stmt)
     STAGE : stage_siteP_r2_body               -- l.125 STAGE (A_stageO.stage_siteP_stmt)
     ZSYNC : inflateSync_site_r2_stmt          -- l.126 ZSYNC (+ the LibRepP re-file l.691-757; R7)
     LibRepCur_inf_cells_r2, LibRepCur_inf_frame_r2 -- l.117 SREP_INF_CUR, l.118 SREP_INF_CUR_FRAME (   )
     LR_INF_MSG : LR_INF_MSG_stmt              -- l.121 SREP_INF_MSG_P (   ,          's theme file)
     note_siteG_r2, note_msg_siteO_r2          -- A_noteGO.note_siteG, PA_notemsg.note_msg_siteO (imported lemmas in 11-15)
     acct_from_tailK_r2, og_t26c0_r2, tail_rc2_r2, og_t3788c_r2, tail_generic_r2 -- l.131 ACCT, P_tails / P_tails_x (R3.5)
     Z22 : zstepD 22 = op_inf_sync_r2 ..       -- l.127 Z22 (R4: Op22_r2)
     BK22, BKK22                               --     *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateSync.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Exec MState Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec SpinePure ArmKitP ZHooksD DslMonad DslPrimD DslZlibD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP.   (* qualified only: brem_remove, NoDup_brem (      , built) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Import Op22_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_inf_site_stmtO_r2 stage_consts_r2 stage_siteP_stmt_r2 inflateSync_site_r2
     LibRepCur_r2 LibRepMsg_r2 note_siteG_r2 note_msg_siteO_r2 acct_tailK_r2 ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A22.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the machine steps of the arm's own instructions (was SegA22.P_A22_walk) *)
(* ===================================================================== *)
(*                       the machine pieces of ARM 22 (OP_INF_SYNC) INLINED in target_run on the r2 PLAIN pin (           ,
   driver fa6ddf48), entry P_ARM_ENTRY 22 = target_run+0xfbc. Port of the 11-15 D17b/DP/Sp/P_syncO_head.v (os22_s0 .. os22_s6,
   plain-tactic source in w2) by symbol + offset to the r2 frame (Tr2/PSpFrame: frame 1328, V @520, op spill @264, the statics
   word of band A @256). Read off              plain target_run (dis/target_run.dis), 37 own instructions, exits
   target_run+0x2470 (the shared skip tail) and target_run+0x3964 (the shared rc pre-tail):
     +0xfbc  sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_inf                                         (os22_s0)
     +0xfcc  bnez a0 ; [j +0x2470] ; mv s0,a0 ; ld a0,256(sp) ; ld a1,8(a0) ; bnez a1 ; [j +0x2470] ;
             add a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes                                         (os22_s1)
     +0xff8  mv s1,a0 ; ld s8,256(sp) ; ld a0,8(s8) ; sw s1,8(s0) ; sd a0,0(s0) ; mv a0,s0 ; jal inflateSync  (os22_s2)
     +0x1014 lwu a4,8(s0) ; ld a5,16(s0) ; mv s2,a0 ; fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note  (os22_s34)
     +0x1038 add a0,sp,520 ; mv a1,s0 ; jal note_msg                                                        (os22_s5)
     +0x1044 sd zero,0(s0) ; sw zero,8(s0) ; snez s11,s2 ; j +0x3964                                         (os22_s6)
   r2 changes against 11-15: no inflateSyncPoint call (the 11-15 os22_s3 and the spt argument are gone: os22_s34 is the 11-15
   os22_s3 + os22_s4 without them); the statics register is s8 (11-15: s6); the format is AddrP.a_target_run_21
   ("inf_sync in=%lu rc=%d left=%lu tin=%lu\n"). Image-dependent (D17b/DP/AddrP, DPImg, Tr2/PSpFrame of w2). *)
Definition P_SY_ENTRY : Z := (addr! (AddrP.f_target_run + 0xfbc)).       (** = P_ARM_ENTRY 22 *)
Definition P_SY_RET_WI : Z := (addr! (AddrP.f_target_run + 0xfcc)).      (** ra of the jal want_inf *)
Definition P_SY_RET_STAGE : Z := (addr! (AddrP.f_target_run + 0xff8)).   (** ra of the jal stage_bytes *)
Definition P_SY_RET_SYNC : Z := (addr! (AddrP.f_target_run + 0x1014)).   (** ra of the jal inflateSync *)
Definition P_SY_RET_NOTE : Z := (addr! (AddrP.f_target_run + 0x1038)).   (** ra of the jal dsl_note *)
Definition P_SY_RET_MSG : Z := (addr! (AddrP.f_target_run + 0x1044)).    (** ra of the jal note_msg *)
Definition P_SY_FMT : Z := AddrP.a_target_run_21.                         (** "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" *)
Definition P_SY_SKIP : Z := (addr! (AddrP.f_target_run + 0x2470)).       (** the shared skip tail (rc 2) *)
Definition P_SY_ACCT : Z := (addr! (AddrP.f_target_run + 0x3964)).       (** the shared rc pre-tail (then target_run+0x3acc) *)

Lemma P_SY_ENTRY_arm : P_SY_ENTRY = P_ARM_ENTRY 22.
Proof. vm_compute. reflexivity. Qed.

(** +0xfbc: the op word saved at sp + 264 ; want_inf(V, NULL) *)
Lemma os22_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' (SP + 264) [C8 x19] -> munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_SY_RET_WI) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_want_inf) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_SY_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI OPC K. unfold P_SY_ENTRY, P_SY_RET_WI in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd s3,264(sp) ; add a0,sp,520 ; li a1,0 ; jal want_inf *)
  zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.

(** +0xfcc: back from want_inf (a0 = the stream word): the two NULL tests (s, sc_in), stage_bytes(V, sc_in, 8192, K_ZBUF) *)
Lemma os22_s1 : forall (Q : machine_state -> Prop) (SP pv scin : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 <= pv < 2^64 -> 0 <= scin < 2^64 -> mem_inv psegs m ->
  PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 scin)] ->
  (* s = NULL: +0x2470 *)
  (pv = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_SY_SKIP) fc None m (seg_rom psegs))) ->
  (* sc_in = NULL: +0x2470 *)
  (pv <> 0 -> scin = 0 ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 scin) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_SY_SKIP) fc None m (seg_rom psegs))) ->
  (* both live: at stage_bytes's entry *)
  (pv <> 0 -> scin <> 0 ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_SY_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 scin)
                      (Z_to_bv 64 8192) (Z_to_bv 64 2) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_stage_bytes) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_SY_RET_WI) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PVR SCR MI ST SC KS0 KS1 KC.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STp].
  unfold P_SY_RET_WI, P_SY_RET_STAGE, P_SY_SKIP, PDSL_STATICS in *.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SC by reflexivity.
  (* bnez a0 *)
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2470 *) zstep. exact (KS0 eq_refl).
  - br_t B0. try clear B0.
    (* mv s0,a0 ; ld a0,256(sp) ; ld a1,8(a0) ; bnez a1 *)
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec scin 0) as [DZ|DNZ].
    + subst scin. br_f B1. try clear B1. (* j +0x2470 *) zstep. exact (KS1 PNZ eq_refl).
    + br_t B1. try clear B1.
      (* add a0,sp,520 ; lui a2,0x2 ; li a3,2 ; jal stage_bytes *)
      zstep. zstep. zstep. zstep. exact (KC PNZ DNZ).
Qed.

(** +0xff8: back from stage_bytes (n in a0): s1 := n ; s8 := statics ; avail_in := n, next_in := sc_in ; jal inflateSync(s) *)
Lemma os22_s2 : forall (Q : machine_state -> Prop) (SP pv scin n : Z) (k : pconst) (af rp : Z) (ni ai : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < pv -> pv + 16 <= 2^64 -> 0 < scin < 2^64 -> 0 <= n < 2^32 ->
  mem_inv psegs m -> PCONSTS m SP k af rp ->
  rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 scin)] ->
  rw_cells psegs m pv [C8 ni] -> rw_cells psegs m (pv + 8) [C4 ai] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' pv [C8 (Z_to_bv 64 scin)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 n)] ->
     munch [(pv + 8, pv + 12); (pv, pv + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_SY_RET_SYNC) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 pv) x11 x12 x13 x14
                      x15 x16 x17 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrP.f_inflateSync) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_SY_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVH SCR NR MI ST SC NI AI K.
  unfold PCONSTS, const_cells, P_BAND_OFF, P_PRIME_OFF in ST. destruct ST as [ST STp].
  unfold P_SY_RET_STAGE, P_SY_RET_SYNC, PDSL_STATICS in *.
  pose proof (munch_refl [(pv + 8, pv + 12); (pv, pv + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  replace (AddrP.d_dsl_alloc_armed + 8) with AddrP.d_sc_in in SC by reflexivity.
  (* mv s1,a0 ; ld s8,256(sp) ; ld a0,8(s8) ; sw s1,8(s0) ; sd a0,0(s0) ; mv a0,s0 ; jal inflateSync *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [| | exact MU| exact WM|]; assumption.
Qed.

(** +0x1014: back from inflateSync (rc in a0): avail_in and total_in read back ; s2 := rc ; dsl_note(V, fmt, n, rc, left, tin) *)
Lemma os22_s34 : forall (Q : machine_state -> Prop) (SP pv left tin : Z) (n rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  0 < pv -> pv + 24 <= 2^64 -> 0 <= left < 2^32 -> 0 <= tin < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (pv + 8) [C4 (Z_to_bv 64 left)] -> rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 tin)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_SY_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 P_SY_FMT)
                   n rc (Z_to_bv 64 left) (Z_to_bv 64 tin) x16 x17 rc x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) n rc x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_SY_RET_SYNC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PV0 PVH LR TR MI LC TC K. unfold P_SY_RET_SYNC, P_SY_RET_NOTE, P_SY_FMT in *.
  (* lwu a4,8(s0) *)
  zstep.
  replace (zx32 (Z_to_bv 64 left)) with (Z_to_bv 64 left) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  (* ld a5,16(s0) ; mv s2,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,520 ; mv a2,s1 ; mv a3,s2 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(** +0x1038: back from the note: note_msg(V, s) *)
Lemma os22_s5 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_SY_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 520)) (Z_to_bv 64 pv) x12 x13 x14
                   x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f_note_msg) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_SY_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_SY_RET_NOTE, P_SY_RET_MSG in *.
  (* add a0,sp,520 ; mv a1,s0 ; jal note_msg *)
  do 3 zstep. exact K.
Qed.

(** +0x1044: back from note_msg: next_in := 0, avail_in := 0 ; snez s11,s2 ; j +0x3964 *)
Lemma os22_s6 : forall (Q : machine_state -> Prop) (pv rcz : Z) (ni ai : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 16 <= 2^64 -> -2^31 <= rcz < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m pv [C8 ni] -> rw_cells psegs m (pv + 8) [C4 ai] ->
  (forall (m' : word -> option byte),
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] ->
     munch [(pv, pv + 8); (pv + 8, pv + 12)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                      (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x28 x29 x30 x31)
           F (Z_to_bv 64 P_SY_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_SY_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVH RC MI NI AI K. unfold P_SY_RET_MSG, P_SY_ACCT in *.
  pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* snez's value in either of the two normal forms the step tactic leaves *)
  assert (E2 : Z.b2z (0 <? rcz mod 18446744073709551616) = (if rcz =? 0 then 0 else 1)).
  { destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551616 with (2 ^ 64).
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia]. }
  assert (E1 : Z.b2z (0 <? Z.land rcz 18446744073709551615) = (if rcz =? 0 then 0 else 1)).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. exact E2. }
  (* sd zero,0(s0) ; sw zero,8(s0) ; snez s11,s2 *)
  zstep. zstep. zstep.
  rewrite ?E1, ?E2.
  (* j +0x3964 *) zstep. eapply K; [| | exact MU| exact WM|]; assumption.
Qed.


(* ===================================================================== *)
(** ** small pure helpers (RULING      same names as their 11-15 sources) *)
(* ===================================================================== *)
(** 11-15 D17b/DP/Sp/P_arm_lib.v l.76 *)
Lemma implMD_bind_cps {rc : runConstT} : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** 11-15 D17b/DP/Sp/PA_fr_lib.v l.105 *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** the constant band across a write apart from both of its pieces (      's Tr2/Sp/PA_minv.pconsts_transport,     form) *)
Lemma pconsts_any_transport : forall F m m' W,
  PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 -> PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & B1 & B2) MU WM D1 D2. exists af, rp. split.
  - eapply rw_cells_transport; [exact B1| exact MU| exact WM| rewrite const_cells_size; exact D1].
  - eapply rw_cells_transport; [exact B2| exact MU| exact WM| exact D2].
Qed.

(** 11-15 D17b/DP/Sp/A_stageO.v l.61 *)
Lemma bytes_le_to_Z_of_le : forall n z, bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intros z.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH.
    rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
    assert (P : 0 < 2 ^ (8 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound z 256 ltac:(lia)) as M1.
    pose proof (Z.mod_pos_bound (z ≫ 8) (2 ^ (8 * Z.of_nat n)) P) as M2.
    rewrite lor_shiftl8_add by lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    replace (8 * Z.of_nat (S n)) with (8 + 8 * Z.of_nat n) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
    rewrite Z.rem_mul_r by lia. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/A_stageO.v l.77: a word cell determines its value *)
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
  apply (f_equal bytes_le_to_Z) in E. unfold le8, word_to_le_bytes in E. rewrite !bytes_le_to_Z_of_le in E.
  rewrite !unsigned_lit in E by lia. change (8 * Z.of_nat 8) with 64 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** two members of the two halves of a NoDup id list have different ids *)
Lemma nodup_app_disj : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1 l2 x y. induction l1 as [|z l1 IH]; intros ND Hx Hy E; [destruct Hx|].
  cbn [app map] in ND. apply NoDup_cons_iff in ND as [NI ND'].
  destruct Hx as [<-|Hx].
  - apply NI. rewrite map_app. apply in_or_app. right. rewrite E. apply in_map. exact Hy.
  - exact (IH ND' Hx Hy E).
Qed.

(** an 8-byte word cell is an 8-byte band *)
Lemma spill_band : forall m A (w : word), rw_cells psegs m A [C8 w] -> exists hn, rw_cells psegs m A [CB 8 hn].
Proof.
  intros m A w K.
  assert (X : rw_cells psegs m A ([] ++ [C8 w] ++ [])) by exact K.
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** 11-15 D17b/DP/Sp/P_infO_lib.v l.111 *)
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DP/Sp/PA_model.v l.67-79: the renderers' lengths *)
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

(** 11-15 D17b/DP/Sp/P_syncO.v l.273 *)
Lemma mod64_mod32_sO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** the r2 format of arm 22's note: dsl.c fa6ddf48 l.1413 "inf_sync in=%lu rc=%d left=%lu tin=%lu\n" (11-15: Printf_zfmts
    ZF_inf_sync_in with " syncpt=%d"), and its line (11-15 DU/Sp/B3_zsync.v l.15 zline_inf_sync, the r2 conversions) *)
Definition ZF_inf_sync_r2 : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu" ++ [10] ++ [0].
Lemma zline_inf_sync_r2 : forall n rc left tin,
  0 <= n < 2^64 -> -2^31 <= rc < 2^31 -> 0 <= left < 2^64 -> 0 <= tin < 2^64 ->
  renders ZF_inf_sync_r2 [PA_lu n; PA_i rc; PA_lu left; PA_lu tin]
          (s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ [10]).
Proof. intros. pp_zline. Qed.

(** the note's line (11-15 P_syncO.v l.134 sync_lineO without the syncpt field) and its bounds (l.137, l.146) *)
Definition sync_line_r2 (n rc left tin : Z) : list Z :=
  s"inf_sync in=" ++ udecZ n ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ s" tin=" ++ udecZ tin ++ nl.
Lemma sync_line_r2_len : forall a b c d, 1 <= zlength (sync_line_r2 a b c d) <= 239.
Proof.
  intros a b c d. unfold sync_line_r2, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length a) as L1. pose proof (sdecZ_length b) as L2. pose proof (udecZ_length c) as L3. pose proof (udecZ_length d) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ a). generalize dependent (sdecZ b). generalize dependent (udecZ c). generalize dependent (udecZ d). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma sync_line_r2_bytes : forall a b c d, Forall (fun ch => 0 <= ch < 256) (sync_line_r2 a b c d).
Proof.
  intros. unfold sync_line_r2, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
(** 11-15 P_syncO.v l.151 nm_lineO_len, over note_msg_siteO_r2's nm_lineP_r2 *)
Lemma nm_lineO_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.

(** 11-15 P_syncO.v l.196-215: the D-state after a hooked call that frees at most the window *)
Lemma forall_blk_remove_R0 : forall (P : N * (bptr * Z) -> Prop) b (bl : list (N * (bptr * Z))), Forall P bl -> Forall P (blk_remove b bl).
Proof.
  intros P b bl. induction bl as [|[i pq] bl IH]; intros H; cbn; [constructor|].
  inversion H as [|x l Hx H']; subst. destruct (i =? b)%N; [exact H'| constructor; [exact Hx| apply IH; exact H']].
Qed.
Lemma ids_ok_blk_remove_R0 : forall b (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (blk_remove b bl) n.
Proof.
  intros b bl n [FA ND]. split; [apply forall_blk_remove_R0; exact FA|]. rewrite <- LibRepP.brem_remove. apply LibRepP.NoDup_brem. exact ND.
Qed.
Lemma ids_ok_fold_R0 : forall fr (bl : list (N * (bptr * Z))) n, ids_ok bl n -> ids_ok (fold_right blk_remove bl fr) n.
Proof. induction fr as [|b fr IH]; intros bl n H; cbn [fold_right]; [exact H| apply ids_ok_blk_remove_R0; apply IH; exact H]. Qed.
Lemma dinv_hook_R0 : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hook_R0 : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** 11-15 D17b/DslSpec/ArmGrowP.v l.38, l.48: the re-file of a slot *)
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

(** 11-15                       l.172, l.183, over note_siteG_r2's vnote_d_r2 (      's word-for-word copy of PA_model.vnote_d) *)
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
(** what a note changes of the D-state: neither the slots, nor the cursor, nor the end; the output count grows by the line *)
Lemma vnote_d_h : forall fold l (d : DS), d_h (vnote_d_r2 fold l d) = d_h d.
Proof. intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [reflexivity|]. destruct (262144 <? d_out_written d + zlength l); reflexivity. Qed.
Lemma vnote_d_ob : forall fold l (d : DS), d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l.
Proof. intros fold l d. unfold vnote_d_r2. destruct (d_terse d); [reflexivity|]. destruct (262144 <? d_out_written d + zlength l); reflexivity. Qed.

(** the slot read back after its own re-file *)
Lemma nthN_set_nthN_eq {A} : forall (i : N) (l : list A) (v d : A), (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d = v.
Proof.
  intros i l v d. rewrite nthN_nth, set_nthN_set_nth. generalize (N.to_nat i) as k. clear i.
  induction l as [|x l IH]; intros [|k] H; cbn in *; try lia; [reflexivity| apply IH; lia].
Qed.

(** the arena list of [scratch_ok]: the library part is all but the three scratch buffers *)
Lemma lib_arena_split : forall (LA0 : list block) b4 b3 b2 b1, lib_arena (LA0 ++ [b4; b3; b2; b1]) = LA0 ++ [b4].
Proof.
  intros. unfold lib_arena. rewrite length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app. rewrite firstn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

Section Win.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.67: cells at/above SPF outside the window ride across a [presP] *)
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

  (** 11-15 D17b/DP/Sp/PA_hnO.v l.50 (pactx_ok with the r2 7th conjunct,                    C1) *)
  Lemma presP_storeO : forall F st (L : list block) m m' (W : Z -> Prop) l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> ac_sp F <= l ->
    munch [(l, h)] m m' -> wmono psegs m m' -> (forall a, l <= a < h -> W a) -> presP F W m m'.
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

  (** a store inside a heap block of [L] (not the caller's) keeps [presP] for any window: the caller's blocks are other
      blocks, the stack lies above ATOP, the image data outside the heap (11-15: the cursor stores' rpres, P_syncO.v l.632-635) *)
  Lemma presP_heapO : forall F st (L : list block) m m' (W : Z -> Prop) b l h,
    RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> In b L -> blk_addr b <= l -> h <= blk_addr b + blk_size b ->
    munch [(l, h)] m m' -> wmono psegs m m' -> presP F W m m'.
  Proof.
    intros F st L m m' W b l h HP AOK Hb Lb Hb2 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_P in ALO.
    assert (HbL : In b (ac_lb F ++ L)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
    unfold pclient, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - lia.
    - destruct HC as (b' & Hb' & Hr).
      assert (Hb'L : In b' (ac_lb F ++ L)) by (apply in_or_app; left; exact Hb').
      assert (NE : blk_id b' <> blk_id b) by (eapply nodup_app_disj; [exact ND| exact Hb'| exact Hb]).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb'L HbL NE); lia.
    - lia.
  Qed.

  (** the arm's own window: V and the op spill word (11-15 P_infO_lib.v l.145 W17 = V and the hn + S band) *)
  Definition W22 (F : actxP) (a : Z) : Prop := winVP F a \/ (ac_sp F + 264 <= a < ac_sp F + 272).
  Lemma W22_arm : forall F a, W22 F a -> winArmP F a.
  Proof. intros F a [H|H]; unfold winVP, winArmP, P_V_OFF, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.

  (** 11-15 P_infO_lib.v l.288 pscratch_W17, on the r2 bands: the four pscratch bands ride across a [presP F (W22 F)] *)
  Lemma pscratch_W22 : forall F m m' scr hl loc (w : word),
    pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 280) [CB 240 hl] ->
    rw_cells psegs m (ac_sp F + 1168) [CB 56 loc] -> presP F (W22 F) m m' -> rw_cells psegs m' (ac_sp F + 264) [C8 w] -> pscratch F m'.
  Proof.
    intros F m m' scr hl loc w AOK S0 S1 S2 PR SW. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME in *.
    unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split]].
    - exists scr. eapply (rw_cells_presP_keepO F (W22 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold W22, winVP, P_V_OFF in X. cbn in Ha. lia.
    - exact (spill_band m' _ w SW).
    - exists hl. eapply (rw_cells_presP_keepO F (W22 F) m m'); [exact S1| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold W22, winVP, P_V_OFF in X. cbn in Ha. lia.
    - exists loc. eapply (rw_cells_presP_keepO F (W22 F) m m'); [exact S2| exact PR| lia| cbn; lia|].
      intros a Ha X. unfold W22, winVP, P_V_OFF in X. cbn in Ha. lia.
  Qed.
End Win.

Section Arm22R2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> dstate bptr DslZlib.zt DslZlib.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis TW : towrite_stmt.
  Hypothesis WI : want_inf_site_stmtO_r2_stmt librep hp.
  Hypothesis STAGE : stage_siteP_stmt librep hp.
  Hypothesis ZSYNC : inflateSync_site_r2_stmt librep hp.
  Hypothesis LibRepCur_inf_cells_r2 : LibRepCur_inf_cells_r2_stmt librep hp.
  Hypothesis LibRepCur_inf_frame_r2 : LibRepCur_inf_frame_r2_stmt librep hp.
  Hypothesis LR_INF_MSG : LR_INF_MSG_stmt librep.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis og_t26c0_r2 : og_t26c0_r2_stmt.
  Hypothesis tail_rc2_r2 : tail_rc2_r2_stmt.
  Hypothesis og_t3788c_r2 : og_t3788c_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis Z22 : zstepD 22%N = op_inf_sync_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK22 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.
  Hypothesis BKK22 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 22%N.

  Theorem sync_core : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 22%N.
  Proof.
    unfold arm_stmtPx.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s11 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM EXK.
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (hn0 & SBH) & (hl & SBL) & (loc & SBC)).
    unfold P_HN_OFF, P_S_OFF, P_LOCALS_OFF in SBH, SBL, SBC.
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 22%N d) with (zstepD 22%N d).
    rewrite Z22. unfold op_inf_sync_r2.
    change (ZArmsGen.want_inf raw_malloc raw_free ps_so set_so_ps) with want_inf_mP.
    unfold arm_regsP. rewrite <- P_SY_ENTRY_arm. unfold wz in *.
    (* the op spill word at SPF + 264 as one C8 cell *)
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 hn0 [] SBH) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw.
    set (w264 := zjunk _) in SBw.
    (* ==== +0xfbc: the op word saved ; want_inf(V, NULL) ==== *)
    apply implM_prefix'. eapply (os22_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| exact MEMI| exact SBw|].
    intros m1 OPC1 MU1 WM1 MI1. apply evt_done.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_any_transport; [exact BAND| exact MU1| exact WM1| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]. }
    assert (MP1 : MemInvP librep hp F d st m1).
    { eapply (minv_reframe librep hp LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1
                  | exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (SBL1 : rw_cells psegs m1 (ac_sp F + 280) [CB 240 hl]) by (eapply rw_cells_transport; [exact SBL| exact MU1| exact WM1| cbn; lia]).
    clear V REL WF CH SCR LR AEF SO PAY CFG ERR UP UR MEMI ST AUX BAND V1 ST1 BAND1 SBH.
    rename HP into HP0.
    destruct MP1 as [c1 MC1].
    pose proof MC1 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1' & IB2' & IB3' & ERR & UP & UR & MEMI & ST & AUX).
    (* ==== w <- want_inf (hn = NULL) ==== *)
    eapply implMD_bind.
    { eapply (WI F d st m1 c1 LA1 LBL1 errv1 0);
        first [ exact AOK| exact V| exact REL| exact WF1| exact BAND| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
              | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact DI| exact RM1
              | (unfold ZI_TICKS_P; lia)| lia| (left; reflexivity)| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even P_SY_RET_WI) by (unfold P_SY_RET_WI; cbn; lia).
    unfold wz in *.
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    (* ==== t <- zget ==== *)
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    (* the window from the entry: W22 (V and the op spill word) *)
    assert (PR01 : presP F (W22 F) m m1).
    { eapply (presP_storeO F st (LA ++ LBL) m m1 _ (ac_sp F + 264) (ac_sp F + 272)); [exact HP0| exact AOK| lia| exact MU1| exact WM1|].
      intros a Ha. right. lia. }
    assert (PR02 : presP F (W22 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_mono; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    assert (OPC2 : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 22))]).
    { eapply (rw_cells_presP_keepO F (hnWinO F 0) m1 m2); [exact OPC1| exact PR2| lia| cbn; lia|].
      intros a Ha [X|[X _]]; [unfold winVP, P_V_OFF in X; cbn in Ha; lia| apply X; reflexivity]. }
    (* the band and the sc_in cell at m2 *)
    pose proof BAND2 as (af2 & rp2 & PC2').
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [SI8 _].
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== +0xfcc: the NULL tests ; stage_bytes(V, sc_in, 8192, K_ZBUF) ==== *)
    apply implM_prefix'.
    eapply (os22_s1 _ (ac_sp F) pv (A1 + 16) (ac_k F) af2 rp2 m2 FR2 fc2); [lia| lia| exact PVR| clear - Y1 Y4 AH; lia| exact MEMI2| exact PC2'| exact SI8| | |].
    - (* ===== want_inf gave NULL: SKIP (target_run+0x2470, then the rc-2 tail) ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      pose proof (pscratch_W22 F m m2 scr hl loc _ AOK SB0 SBL SBC PR02 OPC2) as PSCR2.
      assert (PRA2 : presP F (winArmP F) m m2) by (eapply presP_mono; [exact (W22_arm F)| exact PR02]).
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 22%N d d2 m m2 st2 c2 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC2 PSCR2 PRA2 DI2 AF2)
        as (WFC2 & V2'' & MEMI2' & SP0 & SPB & PRM2 & TK).
      change (Z_to_bv 64 P_SY_SKIP) with (Z_to_bv 64 P_T26C0).
      eapply (og_t26c0_r2 _ (ac_sp F) c2 22 m2 FR2 fc2); [lia| unfold P_TR_FRAME; lia| lia| exact MEMI2'| exact WFC2| exact V2''| exact OPC2|].
      eapply (tail_rc2_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c2 FR2 fc2 WFC2 m2 22 (ac_k F) af2 rp2); [lia| exact V2''| exact PC2'| exact MEMI2'|].
      eapply TK. exact FRM2.
    - (* sc_in = NULL: impossible (it points into the arena) *)
      intros _ SZ. exfalso. clear - SZ Y1. lia.
    - (* ===== the stream at pv ===== *)
      intros PNZ _.
      destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      rewrite T1. cbn [negb].
      (* ==== inb <- stage SC_IN K_ZBUF (the stage site at sp = SPF) ==== *)
      eapply implMD_bind.
      { eapply (STAGE F d2 st2 m2 c2 (ac_sp F) (A1 + 16) 0%nat K_ZBUF FR2 fc2);
          [ exact AOK | exact MC2 | exact DI2 | lia
          | replace (PDSL_STATICS + 8 + 8 * Z.of_nat 0) with (PDSL_STATICS + 8) by lia; exact SI8
          | clear - Y1 Y4 AH; lia | right; reflexivity | unfold STAGE_DEPTHP; lia | lia | clear - A16; Z.div_mod_to_equations; lia ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m3 & c3 & -> & -> & MC3 & EH3 & EA3 & K23 & MF23 & DI3
                       & ILEN & IBY & DICTB3 & MU3 & WM3 & PR23).
      rewrite (ret_pc_even P_SY_RET_STAGE) by (unfold P_SY_RET_STAGE; cbn; lia).
      unfold wz in *.
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU3.
      assert (PWS3 : pws c3 = pws c2) by (unfold pws; rewrite EH3; reflexivity).
      pose proof K23 as (J3P & J3C & J3F & J3H & J3T & J3A & J3B & J3S & J3N & J3OB & J3OW & J3DG & J3TE).
      set (nst := zlength inb) in *.
      assert (NR : 0 <= nst <= 8192) by (subst nst; pose proof (zlength_nonneg' inb); lia).
      assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |}) by (rewrite J3H; exact NTH).
      assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF23); pose proof (mf_fe _ _ _ MF23); lia).
      (* ---- re-open at m3: the sc_in block, the stream's block ---- *)
      pose proof MC3 as (LA3 & LBL3 & errv3 & V3 & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
      pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3' & ELA3 & SCC3 & J13 & J23 & J33).
      pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC3) as [SI8' _].
      assert (IN1L' : In (p1', A1', 8208) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; right; right; right; left; reflexivity).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 IN1L') as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
      assert (SIm3 : rw_cells psegs m3 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SI8| exact MU3| exact WM3|]. unfold P_V_OFF, STAGE_DEPTHP, PDSL_STATICS. cbn. clear - Y1 Y2 Y3 Y4 Y5 CE ALO AL AH. lia. }
      assert (A1E : A1' = A1).
      { pose proof (rw_cells_C8_lit_eq _ _ _ _ SIm3 SI8' ltac:(clear - Y1 Y4 AH; lia) ltac:(clear - Z1 Z4 AH; lia)) as EA. lia. }
      subst A1'. clear SI8'.
      destruct (LR_ZSTRM m3 d3 (pws c3) LA3 LBL3 slot (ZO_inf z ist) LR3 SLT ltac:(rewrite NTH3; reflexivity) eq_refl) as (sp_ & sA & st_ & INs & SA1 & SA2).
      rewrite PWSL3 in SA1, SA2.
      rewrite ELA3, lib_arena_split in INs.
      assert (INsLA : In (sp_, sA, st_) LA3).
      { rewrite ELA3. apply in_app_or in INs. apply in_or_app.
        destruct INs as [X|X]; [left; exact X| right; destruct X as [<-|[]]; left; reflexivity]. }
      assert (INsL : In (sp_, sA, st_) (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; left; exact INsLA).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 INsL) as (S1 & S2 & S3 & S4 & S5). cbn in S1, S2, S3, S4, S5.
      assert (NDs : blk_id (sp_, sA, st_) <> blk_id (p1', A1, 8208)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND.
        assert (E : ac_lb F ++ LA3 ++ LBL3 = (ac_lb F ++ LA0' ++ [(p4', A4', 32784)]) ++ ([(p3', A3', 32784); (p2', A2', 16400); (p1', A1, 8208)] ++ LBL3))
          by (rewrite ELA3; rewrite <- !app_assoc; reflexivity).
        rewrite E in ND. eapply nodup_app_disj; [exact ND| apply in_or_app; right; exact INs| apply in_or_app; left; right; right; left; reflexivity]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3 INsL IN1L' NDs) as SAP. cbn in SAP.
      (* ---- the stream's cursor cells at m3 ---- *)
      destruct (LibRepCur_inf_cells_r2 F d3 st2 m3 c3 slot z ist AOK MC3 SLT ltac:(rewrite NTH3; reflexivity)) as (PV0' & PVA & ni & ai & CNI & CAI).
      rewrite PWSL3 in PV0', PVA, CNI, CAI. rewrite Z.add_0_r in CNI.
      (* ==== +0xff8: s1 := n ; s8 := statics ; next_in := sc_in, avail_in := n ; jal inflateSync ==== *)
      apply implM_prefix'.
      pose proof BAND3 as (af3 & rp3 & PC3').
      eapply (os22_s2 _ (ac_sp F) pv (A1 + 16) nst (ac_k F) af3 rp3 ni ai m3 FR2 fc2);
        [lia| lia| lia| lia| lia| lia| exact MEMI3| exact PC3'| exact SIm3| exact CNI| exact CAI|].
      intros m4 CNI4 CAI4 MU34 WM34 MEMI4.
      assert (MU34' : munch [(pv, pv + 12)] m3 m4).
      { eapply munch_weaken; [| exact MU34]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| split; [lia| exact I]]. }
      assert (MC4 : MemInvPc librep hp F d3 st2 m4 c3).
      { eapply (LibRepCur_inf_frame_r2 F d3 st2 m3 m4 c3 slot z ist (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 nst) AOK MC3 SLT);
          [rewrite NTH3; reflexivity| rewrite PWSL3; exact MU34'| exact WM34| exact MEMI4| rewrite PWSL3, Z.add_0_r; exact CNI4| rewrite PWSL3; exact CAI4]. }
      assert (PR34 : presP F (fun _ => False) m3 m4).
      { eapply (presP_heapO F st2 (LA3 ++ LBL3) m3 m4 _ (sp_, sA, st_) pv (pv + 12)); [exact HP3| exact AOK| | cbn; lia| cbn; lia| exact MU34'| exact WM34].
        apply in_or_app; left; exact INsLA. }
      assert (SIm4 : rw_cells psegs m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [exact SIm3| exact MU34'| exact WM34|]. unfold PDSL_STATICS. cbn. clear - SA1 SA2 S1 S4 S5 AL AH. lia. }
      assert (LN : Z.of_nat (length (to_bytes inb)) = nst) by (subst nst; cbv beta delta [ZIface.zlength Prelim.zlength]; unfold to_bytes; rewrite length_map; reflexivity).
      assert (INBA4 : bytes_at psegs m4 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact DICTB3| exact MU34'|]. rewrite LN. cbn. clear - SAP SA1 SA2 NR. lia. }
      (* ==== inflateSync (the shared call site: the hooked model call and the slot re-filed), at sp = SPF ==== *)
      apply evt_done.
      eapply implMD_bind.
      { pose proof (ZSYNC F d3 st2 m4 c3 slot hnv z ist (A1 + 16) inb) as ZS. rewrite PWSL3 in ZS.
        eapply ZS; clear ZS;
          [ exact AOK| exact MC4| exact DI3| exact SLT| exact NTH3| exact SIm4| exact INBA4| exact IBY| change (zlength inb) with nst; lia
          | rewrite Z.add_0_r; exact CNI4| exact CAI4
          | unfold ZIS_TICKS_r2; rewrite J3N; pose proof (mf_alloc_n _ _ _ MF2); lia
          | unfold P_SY_RET_SYNC; vm_compute; reflexivity
          | exact FRM2 ]. }
      cbv beta. intros [ist' zr] d' st' ms5 PO5. cbv beta iota in PO5.
      destruct PO5 as (u0 & u1 & u2 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & u3 & u4 & u5 & u6 & FR5 & fc5 & m5 & fr & -> & FRM5 & RCR & ED' & AN5 & LFR
                       & MC5 & PR45 & CONS & AI5 & TI5 & TINR).
      fold nst in CONS, AI5.
      remember (d_alloc_n d') as n5 eqn:EN5 in AN5, ED'.
      subst d'.
      rewrite (ret_pc_even P_SY_RET_SYNC) by (unfold P_SY_RET_SYNC; cbn; lia).
      unfold wz in *.
      cbv beta iota zeta.
      set (bl5 := fold_right blk_remove (d_blocks d3) fr) in *.
      set (d5h := sd_alloc_n (sd_blocks d3 bl5) n5) in *.
      unfold ZIS_TICKS_r2 in AN5.
      assert (DI5h : dinv d5h).
      { subst d5h bl5. apply dinv_hook_R0; [exact DI3| | pose proof (mf_alloc_n _ _ _ MF2); lia].
        apply ids_ok_fold_R0. eapply ids_ok_mono; [exact (di_ids _ DI3)| lia]. }
      assert (MF35h : mf 2 d3 d5h) by (subst d5h; apply mf_hook_R0; [lia| exact PC3| lia]).
      (* ==== the model re-files the slot at n = hnv ==== *)
      unfold hstore. apply implMD_modify_bind. cbv beta.
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
      set (d5a := sd_h d5h (set_nthN slot (d_h d5h) e1)) in *.
      assert (DI5a : dinv d5a) by (subst d5a e1; apply hstore_dinv; [exact DI5h| reflexivity| unfold K_INF; lia| exact HNR]).
      assert (MF05 : mf 3 d d5a).
      { eapply mf_mono; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF35h| lia| lia]
                                         | subst d5a; eapply hstore_mf0; exact MF35h| lia| lia]| lia]. }
      assert (PC5a : d_pc d5a <= d_fe d5a) by (pose proof (mf_pc _ _ _ MF05); pose proof (mf_fe _ _ _ MF05); lia).
      (* ==== +0x1014: avail_in and total_in read back ; s2 := rc ; dsl_note(V, fmt, n, rc, left, tin) ==== *)
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5 & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      apply implM_prefix'.
      eapply (os22_s34 _ (ac_sp F) pv (nst - zr_consumed zr) (zs_total_in (zr_strm zr)) (Z_to_bv 64 nst) (Z_to_bv 64 (zr_rc zr)) m5 FR5 fc5);
        [lia| lia| lia| lia| lia| exact TINR| exact MEMI5| exact AI5| exact TI5|].
      apply evt_done.
      assert (OB5 : d_out_bytes d5a + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF05) as OBX; clear - OBX RM3; lia).
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d5a st' m5 c3 ZF_inf_sync_r2 _
                  [PA_lu nst; PA_i (zr_rc zr); PA_lu (nst - zr_consumed zr); PA_lu (zs_total_in (zr_strm zr))] P_SY_FMT [] []);
          [ exact AOK | exact MC5 | apply rw_cells_nil17; lia | cbn; lia | exact A16 | unfold P_VNOTE_DEPTH_r2; lia
          | cbn [u64s map app]; apply bytes_at_nil; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app]
          | unfold nl; apply zline_inf_sync_r2; lia
          | vm_compute; reflexivity
          | exact (sync_line_r2_len nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr)))
          | exact (sync_line_r2_bytes nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr)))
          | unfold zlength; cbn [length Z.of_nat]; lia
          | lia
          | exact FRM5 ].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_sO]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]| exact I]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0' & o1' & o2' & q0' & q1' & q2' & q3' & q4' & q5' & q6' & q7' & o3' & o4' & o5' & o6' & FR6 & fc6 & m6 & -> & FRM6 & Ed6 & MC6 & FRc6 & PR56 & MU56 & WM56).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      remember (s "inf_sync in=" ++ udecZ nst ++ s " rc=" ++ sdecZ (zr_rc zr) ++ s " left=" ++ udecZ (nst - zr_consumed zr)
                ++ s " tin=" ++ udecZ (zs_total_in (zr_strm zr)) ++ nl) as l1 eqn:El1.
      assert (LL1 : zlength l1 <= 239) by (rewrite El1; exact (proj2 (sync_line_r2_len nst (zr_rc zr) (nst - zr_consumed zr) (zs_total_in (zr_strm zr))))).
      set (d6 := vnote_d_r2 true l1 d5a) in *.
      set (c6 := vnote_vmc_f_r2 true l1 c3 (zlength l1) (vnote_emitted_r2 c3 (zlength l1))) in *.
      rewrite (ret_pc_even P_SY_RET_NOTE) by (unfold P_SY_RET_NOTE; cbn; lia).
      unfold wz in *.
      assert (DI6 : dinv d6) by (apply vnote_d_dinv; [exact LL1| lia| exact DI5a]).
      assert (MF06 : mf (3 + 1) d d6) by (eapply mf_trans; [exact MF05| apply vnote_d_mf; [exact LL1| exact PC5a]| lia| lia]).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (subst d6; rewrite vnote_d_ob; clear - OB5 LL1; lia).
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF06); pose proof (mf_fe _ _ _ MF06); lia).
      assert (PWS6 : pws c6 = pws c3) by reflexivity.
      assert (NTH6 : nthN slot (d_h d6) h_empty = e1).
      { subst d6. rewrite vnote_d_h. subst d5a. cbn [d_h sd_h]. apply nthN_set_nthN_eq.
        rewrite (vw_h_len _ (di_wf _ DI5h)). lia. }
      pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
      destruct (LR_INF_MSG m6 d6 (pws c6) LA6 LBL6 slot (zr_strm zr) ist' hnv st6 (ac_lb F) LR6 HP6 SLT NTH6) as (ma & ZM & MSG6 & PV8).
      rewrite PWS6, PWSL3 in MSG6, PV8.
      (* ==== +0x1038: note_msg(V, s) ==== *)
      apply implM_prefix'.
      eapply (os22_s5 _ (ac_sp F) pv m6 FR6 fc6); [lia| lia|]. apply evt_done.
      eapply implMD_bind.
      { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F d6 st6 m6 c6 (zr_strm zr) pv ma);
          [ exact AOK | exact MC6 | exact ZM | exact MSG6 | exact PV8 | lia | clear - PVA CE; lia | exact OB6 | exact FRM6 ]. }
      cbv beta. intros [] d7 st7 ms7 PO7.
      destruct PO7 as (o0'' & o1'' & o2'' & q0'' & q1'' & q2'' & q3'' & q4'' & q5'' & q6'' & q7'' & o3'' & o4'' & o5'' & o6'' & FR7 & fc7 & m7 & -> & FRM7 & Ed7 & MC7 & FRc7 & PR67 & MU67 & WM67).
      cbn [snd] in Ed7. subst d7. cbn [snd] in MC7.
      set (l2 := nm_lineP_r2 (zr_strm zr)) in *.
      pose proof (nm_lineO_len (zr_strm zr)) as LL2. fold l2 in LL2.
      set (d7 := vnote_d_r2 true l2 d6) in *.
      set (c7 := vnote_vmc_f_r2 true l2 c6 (zlength l2) (vnote_emitted_r2 c6 (zlength l2))) in *.
      rewrite (ret_pc_even P_SY_RET_MSG) by (unfold P_SY_RET_MSG; cbn; lia).
      unfold wz in *.
      assert (DI7 : dinv d7) by (apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
      assert (MF07 : mf (3 + 1 + 1) d d7) by (eapply mf_trans; [exact MF06| apply vnote_d_mf; [exact LL2| exact PC6]| lia| lia]).
      assert (PWS7 : pws c7 = pws c3) by reflexivity.
      assert (NTH7 : nthN slot (d_h d7) h_empty = e1) by (subst d7; rewrite vnote_d_h; exact NTH6).
      (* ==== ret (rc_okZ rc): the cursor clears (+0x1044), then the accounting and the shared tail ==== *)
      apply implMD_ret.
      pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
      destruct (LibRepCur_inf_cells_r2 F d7 st7 m7 c7 slot (zr_strm zr) ist' AOK MC7 SLT ltac:(rewrite NTH7; reflexivity)) as (_ & _ & ni7 & ai7 & CNI7 & CAI7).
      rewrite PWS7, PWSL3, Z.add_0_r in CNI7. rewrite PWS7, PWSL3 in CAI7.
      eapply (os22_s6 _ pv (zr_rc zr) ni7 ai7 m7 FR7 fc7); [lia| lia| exact RCR| exact MEMI7| exact CNI7| exact CAI7|].
      intros m8 CNI8 CAI8 MU78 WM78 MEMI8.
      assert (MU78' : munch [(pv, pv + 12)] m7 m8).
      { eapply munch_weaken; [| exact MU78]. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| split; [lia| exact I]]. }
      assert (MC8 : MemInvPc librep hp F d7 st7 m8 c7).
      { eapply (LibRepCur_inf_frame_r2 F d7 st7 m7 m8 c7 slot (zr_strm zr) ist' (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MC7 SLT);
          [rewrite NTH7; reflexivity| rewrite PWS7, PWSL3; exact MU78'| exact WM78| exact MEMI8| rewrite PWS7, PWSL3, Z.add_0_r; exact CNI8
          | rewrite PWS7, PWSL3; exact CAI8]. }
      (* the stream's block at m7, for the window of the clears *)
      destruct (LR_ZSTRM m7 d7 (pws c7) LA7 LBL7 slot (ZO_inf (zr_strm zr) ist') LR7 SLT ltac:(rewrite NTH7; reflexivity) eq_refl) as (sp7 & sA7 & st7_ & INs7 & SB71 & SB72).
      rewrite PWS7, PWSL3 in SB71, SB72.
      assert (PR78 : presP F (fun _ => False) m7 m8).
      { eapply (presP_heapO F st7 (LA7 ++ LBL7) m7 m8 _ (sp7, sA7, st7_) pv (pv + 12)); [exact HP7| exact AOK| | cbn; lia| cbn; lia| exact MU78'| exact WM78].
        apply in_or_app; left. exact (in_lib_arena _ _ INs7). }
      (* the window from the entry, the op word, the pscratch bands at m8 *)
      assert (PR28 : presP F (winVP F) m2 m8).
      { eapply presP_trans; [exact PR23|]. eapply presP_trans; [eapply presP_mono; [| exact PR34]; intros a []|].
        eapply presP_trans; [exact PR45|]. eapply presP_trans; [exact PR56|]. eapply presP_trans; [exact PR67|].
        eapply presP_mono; [| exact PR78]; intros a []. }
      assert (PR08 : presP F (W22 F) m m8) by (eapply presP_trans; [exact PR02| eapply presP_mono; [| exact PR28]; intros a X; left; exact X]).
      assert (OPC8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 (Z.of_N 22))]).
      { eapply (rw_cells_presP_keepO F (winVP F) m2 m8); [exact OPC2| exact PR28| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      pose proof (pscratch_W22 F m m8 scr hl loc _ AOK SB0 SBL SBC PR08 OPC8) as PSCR8.
      assert (PRA8 : presP F (winArmP F) m m8) by (eapply presP_mono; [exact (W22_arm F)| exact PR08]).
      assert (AF7 : arm_frame d d7) by (eapply mf_arm_frame; [exact MF07| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      assert (RCB : 0 <= rc_okZ (zr_rc zr) <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); lia).
      replace (if zr_rc zr =? 0 then 0 else 1) with (rc_okZ (zr_rc zr)) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); reflexivity).
      apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 22%N d d7 m m8 st7 c7 (rc_okZ (zr_rc zr)) AOK NOK NLE NSK RCB MC8 PSCR8 PRA8 DI7 AF7)
        as (WFC8 & V8' & MEMI8' & SP0 & SPB & PRM8 & TK).
      change (Z_to_bv 64 P_SY_ACCT) with (Z_to_bv 64 P_T3788C).
      eapply (og_t3788c_r2 _ (ac_sp F) 22 m8 FR7 fc7); [lia| unfold P_TR_FRAME; lia| lia| exact MEMI8'| exact OPC8|].
      eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c7 FR7 fc7 WFC8 m8 22 (rc_okZ (zr_rc zr))); [lia| exact RCB| exact V8'| exact PRM8| exact MEMI8'|].
      eapply TK. exact FRM7.
  Qed.

  (** THE ROW: the fixed statement                 (arm_stmtPxB 22), by the shared budget lift ArmBud_r2 (   ) *)
  Theorem P_A22_proof : P_A22_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold P_A22_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 22%N sync_core BK22 BKK22).
  Qed.
End Arm22R2.
