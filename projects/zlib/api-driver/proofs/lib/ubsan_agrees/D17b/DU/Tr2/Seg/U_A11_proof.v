(*                      (api r2         , UBSAN pin                     , lps         ): THE PROOF of segment U_A11, one file in
   three parts: (1) the machine pieces du_s0 .. du_s6 (          src/U_A11_walk.v), (2) the local pure lemmas (   , sources named
   at each; src/U_A11_lib.v), (3) THE CORE and the top theorem (src/U_A11_core.v). Part 3's header follows.
   THE CORE of segment U_A11 = ARM 11
   (def_query) of the r2 UBSan target_run: arm_stmtP 11 over D17b/DU/Tr2/ArmStmtP, and the fixed statement U_A11_stmt
   (               , arm_stmtPxB 11) by the shared lift                              (   ).
                   11-15 text w2                       (Section Arm11O, dquery_O, l.228-697), the route of the r2 plain twin
             (final/P_A11_proof.v 1fe8fc99), with the r2 UBSan offsets (U_A11_walk.du_s0 .. du_s6), the r2 UBSan frame (V at
   SPF+504, hn at SPF+264, the locals band at SPF+1152 with deflatePending's cells at +1152 / +1204, the five pscratch bands,
   the three PCONSTS pieces) and register roles (s3 = FNV basis, reloaded from band B at SPF+224; op index in s5; rc in s10).
   The u32 of the UBSan pin is OUT OF LINE: dsl_u32_spec (built       D17b/DU/Sp/U_u32,    ) and U_A11_lib.u32_simU.
   Section hypotheses (        R1,    , R3, R7,    ,    ,    ,    ,    ;                ), each with its 11-15 source:
     LR_FRAME, LR_VM             arm_machP fields lr_frame / lr_vm (   ); 11-15 srep_def_frame l.239, srep_inf_frame l.241,
                                 trep_frame l.243, trep_fp l.245 (the laws of the concrete librepP the re-frames used)
     TW                          towrite_stmt (DU F_printf_iface), 11-15 TW l.249 (   )
     want_def_site_stmtO_r2      11-15 WD l.253 (A_wantdefO_stmt.want_def_site_stmtO), sites/du/want_def_site_stmtO_r2.v
     deflatePending_siteO_r2     11-15 ZD l.251 (ZdStmtDP.deflatePending_stmtP) at a K_DEF slot (R7), sites/du/
     deflateBound_siteO_r2       11-15 ZD l.251 (ZdStmtDP.deflateBound_stmtP) at a K_DEF slot (R7), sites/du/
     LR_GZNUL_r2                 11-15 GZNUL l.255 (   ), sites/LibRepGz_r2.v (image free)
     compressBound_seg_r2        11-15 U_zmisc.compressBound_seg l.134 (used P_dquery.v l.580), sites/du/compressBound_seg_r2.v
     note_siteG_r2               11-15 A_noteGO.note_siteG l.74 (used l.623), sites/du/note_siteG_r2.v
     tail_generic_r2, acct_from_tailK_r2   11-15 P_tails.tail_generic (l.695) and P_infO_lib.acct_from_tailK (l.263-281),
                                 sites/du/acct_tailK_r2.v (row P_H1_ACCT, R3.5)
     Z11                         11-15 Z11 l.257 (R4: op_def_query = dsl.c fa6ddf48 l.1141-1154, kept)
     BK11, BKK11                     (BudLift.bud_keep / BlkLift.blk_keep at op 11, fun _ => True) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import want_def_site_stmtO_r2 deflatePending_siteO_r2 deflateBound_siteO_r2
     note_siteG_r2 acct_tailK_r2 compressBound_seg_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepGz_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A11.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.   (* LAST *)
Import U_A11.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ======== part 1: the machine pieces of UBSan arm 11 (src/U_A11_walk.v; its header comment) ======== *)
(*                      (api r2         , UBSAN pin            , lps         ): the machine pieces of ARM 11 (def_query) of the
   r2 UBSan target_run,                 11-15 plain text w2                            (       , dq_s0 .. dq_s6;          's
   r2 plain port src/P_A11_walk.v) with the r2 UBSan offsets, the r2 UBSan frame (D17b/DU/Tr2/PSpFrame: V = SPF + 504, the
   line band at SPF + 264 holds hn, the locals at SPF + 1152 / SPF + 1204 take deflatePending's two outputs, the note's 9th
   argument at 0(sp), band A's first word         at SPF + 96, band B's FNV basis at SPF + 224) and the r2 UBSan register
   roles (s3 = FNV basis: the arm uses s3 for wb and reloads it from SPF + 224 before the note's jal; the op index in s5;
   s10 = the rc for the accounting tail). The u32 is OUT OF LINE in the UBSan pin (jal dsl_u32: w2 D17b/DU/Sp/U_u32.dsl_u32_spec,
   built). Read off the r2 UBSan listing (                                  , symbol + offset):
     target_run+0x6e0  sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def                          (du_s0)
     target_run+0x6f0  mv s0,a0 ; add a0,sp,504 ; jal dsl_u32                                                    (du_s1)
     target_run+0x6fc  sw zero,1152(sp) ; sw zero,1204(sp) ; bnez s0 -> +0x70c | j +0x2178 (li s10,2 ; j +0x2944)
                       | +0x70c ld s1,96(sp) ; and s1,a0,s1 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ;
                       jal deflatePending                                                                        (du_s2)
     target_run+0x724  mv s2,a0 ; lbu a0,264(sp) ; add s3,a0,-64 ; mv a0,s0 ; mv a1,s1 ; jal deflateBound          (du_s3)
     target_run+0x73c  mv s0,a0 ; mv a0,s1 ; jal compressBound                                                    (du_s4)
     target_run+0x748  lw a6,1152(sp) ; lw a7,1204(sp) ; mv a5,a0 ; auipc/add a1 = fmt ; add a0,sp,504 ; sd s2,0(sp) ;
                       mv a2,s3 ; ld s3,224(sp) ; mv a3,s1 ; mv a4,s0 ; jal dsl_note                               (du_s5)
     target_run+0x778  snez s10,s2 ; j +0x2944 (the accounting tail P_ACCT, rc in s10)                            (du_s6) *)

Definition U_DQ_ENTRY : Z := (addr! (AddrU.f_target_run + 0x6e0)).      (** = P_ARM_ENTRY 11 *)
Definition U_DQ_RET_WD : Z := (addr! (AddrU.f_target_run + 0x6f0)).     (** ra of the jal want_def *)
Definition U_DQ_RET_U32 : Z := (addr! (AddrU.f_target_run + 0x6fc)).    (** ra of the jal dsl_u32 *)
Definition U_DQ_RET_PEND : Z := (addr! (AddrU.f_target_run + 0x724)).   (** ra of the jal deflatePending *)
Definition U_DQ_RET_BOUND : Z := (addr! (AddrU.f_target_run + 0x73c)).  (** ra of the jal deflateBound *)
Definition U_DQ_RET_CB : Z := (addr! (AddrU.f_target_run + 0x748)).     (** ra of the jal compressBound *)
Definition U_DQ_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x778)).   (** ra of the jal dsl_note *)
Definition U_DQ_WANT_DEF : Z := AddrU.f_want_def.
Definition U_DQ_U32 : Z := AddrU.f_dsl_u32.
Definition U_DQ_PENDING : Z := AddrU.f_deflatePending.
Definition U_DQ_BOUND : Z := AddrU.f_deflateBound.
Definition U_DQ_CBOUND : Z := AddrU.f_compressBound.
Definition U_DQ_NOTE : Z := AddrU.f_dsl_note.
Definition U_FMT_DEF_QUERY : Z := AddrU.a_target_run_18.   (** .rodata "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d\n" *)

Lemma U_DQ_ENTRY_arm : U_DQ_ENTRY = P_ARM_ENTRY 11.
Proof. vm_compute. reflexivity. Qed.

(** a nonzero rc read as a u64 is nonzero (         's land64_nzQ) *)
Lemma land64_nzU : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.land r 18446744073709551615 <> 0.
Proof.
  intros r Hr NZ. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.lt_ge_cases r 0).
  - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** target_run+0x6e0: hn := 0 (the line band's first word at SP + 264) ; want_def(V, &hn) *)
Lemma du_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall m', munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_DQ_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DQ_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold U_DQ_ENTRY, U_DQ_WANT_DEF, U_DQ_RET_WD in *.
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

(** target_run+0x6f0: back from want_def (a0 = the stream word): s0 := it ; dsl_u32(V) *)
Lemma du_s1 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U_DQ_RET_U32) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_U32) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U_DQ_RET_WD, U_DQ_RET_U32, U_DQ_U32 in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u32 *)
  zstep. zstep. zstep. exact K.
Qed.

(** target_run+0x6fc: back from dsl_u32 (a0 = u): pend := 0 ; bits := 0 (the locals at SP + 1152 / SP + 1204) ; s == NULL ->
    +0x2178 s10 := 2, the accounting tail | slen := u &         (band A's first word at SP + 96) in s1 ;
    deflatePending(s, &pend, &bits) *)
Lemma du_s2 : forall (Q : machine_state -> Prop) (SP pv u : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 -> 0 <= u < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C4 j1] -> rw_cells psegs m (SP + 1204) [C4 j2] ->
  rw_cells psegs m (SP + 96) [C8 (Z_to_bv 64 0xfffff)] ->
  (forall m', pv = 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 u) x11 x12 x13
                      x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (forall m', pv <> 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_DQ_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (Z.land u 1048575))
                      (Z_to_bv 64 pv) (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 (SP + 1204)) x13
                      x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DQ_PENDING) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 u) x11 x12 x13
                   x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_RET_U32) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR UR MI F1 F2 FM KS KC. unfold U_DQ_RET_U32, U_DQ_RET_PEND, U_DQ_PENDING, P_ACCT in *.
  pose proof (munch_refl [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,1152(sp) ; sw zero,1204(sp) ; bnez s0 *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* +0x708 j +0x2178 ; li s10,2 ; j +0x2944 *) zstep. zstep. zstep.
    eapply (KS _); [reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
    (* ld s1,96(sp) ; and s1,a0,s1 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ; jal deflatePending *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (KC _); [exact PNZ| exact MU| exact WM| | |]; assumption.
Qed.

(** target_run+0x724: back from deflatePending (a0 = rc): s2 := rc ; a0 := (u8) hn ; s3 := a0 - 64 ; a0 := s ; a1 := slen ;
    jal deflateBound *)
Lemma du_s3 : forall (Q : machine_state -> Prop) (SP pv slen hnv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= hnv < 2^64 ->
  rw_cells psegs m (SP + 264) [CB 8 (le8 (Z_to_bv 64 hnv))] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U_DQ_RET_BOUND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 slen)
                   (Z_to_bv 64 pv) (Z_to_bv 64 slen) x12 x13 x14 x15 x16 x17
                   rcw (Z_to_bv 64 (hnv mod 256 - 64)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_BOUND) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 slen) rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_RET_PEND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB HR HC K. unfold U_DQ_RET_PEND, U_DQ_RET_BOUND, U_DQ_BOUND in *.
  (* mv s2,a0 ; lbu a0,264(sp) ; add s3,a0,-64 ; mv a0,s0 ; mv a1,s1 ; jal deflateBound *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  (* the lbu of hn's low byte arrives as hnv mod 256 *)
  replace (hnv mod 256 + -64) with (hnv mod 256 - 64) by lia.
  exact K.
Qed.

(** target_run+0x73c: back from deflateBound (a0 = bound): s0 := bound ; a0 := slen ; jal compressBound *)
Lemma du_s4 : forall (Q : machine_state -> Prop) (SP slen : Z) (bw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 U_DQ_RET_CB) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 bw (Z_to_bv 64 slen) (Z_to_bv 64 slen) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_CBOUND) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 slen) bw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_RET_BOUND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U_DQ_RET_BOUND, U_DQ_RET_CB, U_DQ_CBOUND in *.
  (* mv s0,a0 ; mv a0,s1 ; jal compressBound *)
  zstep. zstep. zstep. exact K.
Qed.

(** target_run+0x748: back from compressBound (a0 = cbound): the note's arguments (pend, bits as sign-extended u32 from the
    locals; rc stored at 0(sp) as the 9th argument; s3 reloaded from SP + 224, band B's FNV basis word) ; jal dsl_note *)
Lemma du_s5 : forall (Q : machine_state -> Prop) (SP slen bound cb pend bits wbz : Z) (rcw s0w bw224 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m (SP + 1204) [C4 (Z_to_bv 64 bits)] ->
  rw_cells psegs m SP [C8 s0w] -> rw_cells psegs m (SP + 224) [C8 bw224] ->
  (forall m', munch [(SP, SP + 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' SP [C8 rcw] ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 bits)] ->
     rw_cells psegs m' (SP + 224) [C8 bw224] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U_DQ_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 bound) (Z_to_bv 64 slen)
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 U_FMT_DEF_QUERY) (Z_to_bv 64 wbz) (Z_to_bv 64 slen) (Z_to_bv 64 bound) (Z_to_bv 64 cb)
                      (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits))
                      rcw bw224 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U_DQ_NOTE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 bound) (Z_to_bv 64 slen) (Z_to_bv 64 cb) x11 x12 x13 x14 x15 x16 x17
                   rcw (Z_to_bv 64 wbz) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_RET_CB) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PR BR MI FP FB F0 FS K. unfold U_DQ_RET_CB, U_DQ_RET_NOTE, U_DQ_NOTE, U_FMT_DEF_QUERY in *.
  pose proof (munch_refl [(SP, SP + 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* lw a6,1152(sp) ; lw a7,1204(sp) ; mv a5,a0 ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; sd s2,0(sp) ; mv a2,s3 ;
     ld s3,224(sp) ; mv a3,s1 ; mv a4,s0 ; jal dsl_note *)
  do 12 zstep.
  eapply (K _); [exact MU| exact WM| | | | |]; assumption.
Qed.

(** target_run+0x778: back from dsl_note: snez s10,s2 ; j +0x2944 (the accounting tail, rc != 0 in s10) *)
Lemma du_s6 : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 rcz) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DQ_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_ACCT, U_DQ_RET_NOTE in *.
  (* sltu x26,x0,x18 ; j +0x2944 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    pose proof (land64_nzU rcz ltac:(lia) NE). pose proof (Z.land_nonneg rcz 18446744073709551615).
    destruct (Z.ltb_spec 0 (Z.land rcz 18446744073709551615)); [reflexivity| lia].
Qed.

(* ======== part 2: local pure lemmas (src/U_A11_lib.v; its header comment) ======== *)
(*                      (api r2         , UBSAN pin            , lps         ): the LOCAL pure lemmas of the UBSan arm-11 proof
   (            small pure lemmas with no built r2 UBSan twin, proved here under their 11-15 names, each with its 11-15 source),
   and the DU model step of the OUT-OF-LINE dsl_u32 (the plain 11-15 arm read the u32 inline: D17b/DP/Sp/P_dquery_lib.v).
   No site, no hypothesis: every lemma is closed. *)

(* ===================================================================== *)
(** ** the D-fields an operand read keeps (11-15 D17b/DU/Sp/A26_sim.v l.50-56) *)
(* ===================================================================== *)
Definition dkeep (d d' : DS) : Prop :=
  d_prog d' = d_prog d /\ d_cfg d' = d_cfg d /\ d_fe d' = d_fe d /\ d_h d' = d_h d /\ d_t d' = d_t d /\ d_arena d' = d_arena d
  /\ d_blocks d' = d_blocks d /\ d_sched32 d' = d_sched32 d /\ d_alloc_n d' = d_alloc_n d /\ d_out_bytes d' = d_out_bytes d
  /\ d_out_written d' = d_out_written d /\ d_digest d' = d_digest d /\ d_terse d' = d_terse d.
Lemma dkeep_refl : forall d, dkeep d d. Proof. intros d. repeat split; reflexivity. Qed.
Lemma dkeep_trans : forall d1 d2 d3, dkeep d1 d2 -> dkeep d2 d3 -> dkeep d1 d3.
Proof. intros d1 d2 d3 A B. unfold dkeep in *. intuition congruence. Qed.

(** 11-15 D17b/DU/Sp/A26_sim.v l.76: one model u8 step against the machine's u8 (U_u8.u8_val / u8_pc) *)
Section Sim.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  #[local] Notation REL := (vm_rel hp PAY CFG).

  Lemma u8_sim : forall (d : DS) c, REL d c -> vm_wf d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d)) /\ REL (snd (u8D d)) (set_pc c (u8_pc c)) /\ vm_wf (snd (u8D d)) /\ dkeep d (snd (u8D d)).
  Proof.
    intros d c R WF. pose proof R as (E1 & E2 & E3 & E4 & E5 & Erest). pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    unfold u8D, u8_val, u8_pc. rewrite E3, E5.
    destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      split; [reflexivity|]. split; [vm_rel_from R| split; [exact WF| apply dkeep_refl]].
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|].
      split; [vm_rel_from R|]. split; [| repeat split; reflexivity].
      destruct WF; constructor; dvcbn; try assumption. lia.
  Qed.
End Sim.

(* ===================================================================== *)
(** ** cursor steps (11-15 D17b/DU/Sp/A26_model.v l.50-127)             *)
(* ===================================================================== *)
Definition upd_pr (d : DS) (pc rng : Z) : DS := sd_rng (sd_pc d pc) rng.
Lemma upd_pr_id : forall d, upd_pr d (d_pc d) (d_rng d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Definition prstep (d d' : DS) : Prop :=
  exists pc rng, d' = upd_pr d pc rng /\ d_pc d <= pc <= Z.max (d_pc d) (d_fe d) /\ (0 <= d_rng d < 2^64 -> 0 <= rng < 2^64).
Lemma prstep_refl : forall d, prstep d d.
Proof. intros d. exists (d_pc d), (d_rng d). split; [symmetry; apply upd_pr_id|]. split; [lia| tauto]. Qed.
Lemma u8D_prstep : forall d, prstep d (snd (u8D d)).
Proof.
  intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [snd]; [apply prstep_refl|].
  exists (d_pc d + 1), (d_rng d). split; [destruct d; reflexivity|]. split; [lia| tauto].
Qed.
Lemma prstep_mf : forall d d', prstep d d' -> d_pc d <= d_fe d -> mf 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma prstep_dinv : forall d d', prstep d d' -> d_pc d <= d_fe d -> dinv d -> dinv d'.
Proof.
  intros d d' (p & r & -> & B & R) LE [W L A H00 HB HI]. pose proof (vw_rng _ W) as RR. specialize (R RR).
  destruct W. destruct d; cbn in *. constructor; [constructor| | | | |]; cbn in *; try assumption; lia.
Qed.
(** 11-15 D17b/DP/Sp/P_dquery_lib.v l.107 *)
Lemma prstep_trans : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p & r & -> & B1 & R1) (q & s & -> & B2 & R2).
  exists q, s. split; [destruct d1; reflexivity|]. destruct d1; cbn in *.
  pose proof (Z.max_spec d_pc d_fe). pose proof (Z.max_spec p d_fe). split; [lia| tauto].
Qed.

(* ===================================================================== *)
(** ** dsl_u32 in the model (11-15 D17b/DP/Sp/P_dquery_lib.v l.34-45, l.114-122) and against the machine's OUT-OF-LINE
       dsl_u32 (U_u32.u32_val / u32_pc: four u8 reads; the UBSan twin of P_dquery_lib.u32_simQ, which read the plain
       pin's inline three bytes and a step) *)
(* ===================================================================== *)
Definition u32D (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_run : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlib.zt DslZlib.zobj Z) d st = mret (u32D d) st.
Proof.
  intros d st. unfold DslPrimD.dsl_u32, u32D.
  unfold bindD, mbind. rewrite A26D.dsl_u16_run. unfold mret. cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [ITree.ebind ITree.bind fst snd].
  rewrite A26D.dsl_u16_run. unfold mret, DslPrimD.ret, retD. cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.

Lemma u32D_prstep : forall d, prstep d (snd (u32D d)).
Proof.
  intros d. unfold u32D, A26D.u16D.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1. pose proof (u8D_prstep d) as P1. rewrite E1 in P1. cbn [snd] in P1.
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2. pose proof (u8D_prstep d1) as P2. rewrite E2 in P2. cbn [snd] in P2.
  destruct (A26D.u8D d2) as [a2 d3] eqn:E3. pose proof (u8D_prstep d2) as P3. rewrite E3 in P3. cbn [snd] in P3.
  destruct (A26D.u8D d3) as [a3 d4] eqn:E4. pose proof (u8D_prstep d3) as P4. rewrite E4 in P4. cbn [snd] in P4 |- *.
  eapply prstep_trans; [exact P1| eapply prstep_trans; [exact P2| eapply prstep_trans; [exact P3| exact P4]]].
Qed.

(** one machine operand byte, as the u8 reads say it *)
Lemma obyte_u8U : forall (v : vmc) P, obyte (mv_frame_end v) P (mv_pc v) = (u8_val v P, u8_pc v).
Proof. intros v P. rewrite (u8_val_obyte v P), (u8_pc_obyte v P). destruct (obyte (mv_frame_end v) P (mv_pc v)); reflexivity. Qed.

Lemma set_pc_set_pcU : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

(** the machine's u32 is four u8 steps *)
Lemma u32_fun_u8 : forall (c : vmc) P,
  let c1 := set_pc c (u8_pc c) in let c2 := set_pc c1 (u8_pc c1) in let c3 := set_pc c2 (u8_pc c2) in
  u32_fun (mv_frame_end c) P (mv_pc c)
  = (u8_val c P + 256 * u8_val c1 P + 65536 * u8_val c2 P + 16777216 * u8_val c3 P, u8_pc c3).
Proof.
  intros c P c1 c2 c3. unfold u32_fun. rewrite obyte_u8U.
  change (obyte (mv_frame_end c) P (u8_pc c)) with (obyte (mv_frame_end c1) P (mv_pc c1)). rewrite obyte_u8U.
  change (obyte (mv_frame_end c) P (u8_pc c1)) with (obyte (mv_frame_end c2) P (mv_pc c2)). rewrite obyte_u8U.
  change (obyte (mv_frame_end c) P (u8_pc c2)) with (obyte (mv_frame_end c3) P (mv_pc c3)). rewrite obyte_u8U.
  reflexivity.
Qed.

Lemma u32_simU : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u32D d) = u32_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (u32D d)) (set_pc c (u32_pc c (to_bytes (d_prog d)))) /\ vm_wf (snd (u32D d)) /\ dkeep d (snd (u32D d)).
Proof.
  intros hp PAY CFG d c R WF. unfold u32_val, u32_pc. pose proof (u32_fun_u8 c (to_bytes (d_prog d))) as EU. cbv zeta in EU. rewrite EU.
  cbn [fst snd]. unfold u32D, A26D.u16D.
  destruct (A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  destruct (A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (u8_sim hp PAY CFG d1 _ R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  destruct (A26D.u8D d2) as [a2 d3] eqn:E3.
  pose proof (u8_sim hp PAY CFG d2 _ R2 W2) as S3. rewrite E3 in S3. cbn [fst snd] in S3. destruct S3 as (A3 & R3 & W3 & K3).
  destruct (A26D.u8D d3) as [a3 d4] eqn:E4.
  pose proof (u8_sim hp PAY CFG d3 _ R3 W3) as S4. rewrite E4 in S4. cbn [fst snd] in S4. destruct S4 as (A4 & R4 & W4 & K4).
  cbn [fst snd].
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  assert (P2 : d_prog d2 = d_prog d) by (destruct K2 as (X & _); congruence).
  assert (P3 : d_prog d3 = d_prog d) by (destruct K3 as (X & _); congruence).
  rewrite P1 in A2. rewrite P2 in A3. rewrite P3 in A4.
  rewrite <- A1, <- A2, <- A3, <- A4.
  split; [lia|].
  split; [rewrite !set_pc_set_pcU in R4 |- *; exact R4|].
  split; [exact W4|].
  eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| exact K4]]].
Qed.

(* ===================================================================== *)
(** ** monad stepping (11-15 D17b/DU/Sp/A_lib.v l.39 implMD_run_bind; D17b/DU/Sp/A_sites.v l.771 implMD_bind_cps) *)
(* ===================================================================== *)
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

  Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
  Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.
End Run.

(* ===================================================================== *)
(** ** the operand-read precondition from the opened invariant (11-15 D17b/DU/Sp/A_lib.v l.72, u8_pre_ofA; the r2 UBSan
       vocabulary: V at SPF + P_V_OFF, the DU pactx_ok of six conjuncts) *)
(* ===================================================================== *)
Section Pre.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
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
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.
End Pre.

(* ===================================================================== *)
(** ** presP helpers (11-15 D17b/DP/Sp/PA_hnO.v l.42 presP_weakenO, l.67 rw_cells_presP_keepO; frame-free) *)
(* ===================================================================== *)
Section HnO.
  Context {rc : runConstT}.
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
End HnO.

(* ===================================================================== *)
(** ** cell helpers (11-15 D17b/DP/Sp/P_infO_lib.v l.54-114) *)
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
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

(** 11-15 D17b/DU/Sp/U_zmisc.v l.125 *)
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold Deflate.compressBound_m, ZIface.wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

(* ===================================================================== *)
(** ** renderer lengths (11-15 D17b/DU/Sp/U_fr_note.v; the r2 plain copy D17b/DP/Tr2/Sp/PA_model.v l.67-82) *)
(* ===================================================================== *)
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

(* ======== part 3: the core (src/U_A11_core.v) ======== *)

(* ===================================================================== *)
(** ** the note's D-state (the DU note_siteG_r2.vnote_d_r2): 11-15 D17b/DU/Sp/A26_model.v l.168-190 (   ) *)
(* ===================================================================== *)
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
(** ** the line of arm 11 (11-15 P_dquery.v l.59-125)                   *)
(* ===================================================================== *)
Definition query_line11 (wb slen bound cb pend bits rc : Z) : list Z :=
  s"def_query wb=" ++ sdecZ wb ++ s" len=" ++ udecZ slen ++ s" bound=" ++ udecZ bound ++ s" cbound=" ++ udecZ cb
  ++ s" pend=" ++ udecZ pend ++ s" bits=" ++ sdecZ bits ++ s" rc=" ++ sdecZ rc ++ nl.

(** dsl.c  "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d\n" *)
Lemma zline_def_query11 : forall wb slen bound cb pend bits rc,
  -2^31 <= wb < 2^31 -> 0 <= slen < 2^64 -> 0 <= bound < 2^64 -> 0 <= cb < 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_def_query_wb [PA_i wb; PA_lu slen; PA_lu bound; PA_lu cb; PA_u pend; PA_i bits; PA_i rc] (query_line11 wb slen bound cb pend bits rc).
Proof. intros. unfold query_line11, nl. pp_zline. Qed.

Lemma query_line11_len : forall wb slen bound cb pend bits rc, 1 <= zlength (query_line11 wb slen bound cb pend bits rc) <= 239.
Proof.
  intros. unfold query_line11, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length slen) as L2. pose proof (udecZ_length bound) as L3.
  pose proof (udecZ_length cb) as L4. pose proof (udecZ_length pend) as L5. pose proof (sdecZ_length bits) as L6.
  pose proof (sdecZ_length rc) as L7. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ slen). generalize dependent (udecZ bound).
  generalize dependent (udecZ cb). generalize dependent (udecZ pend). generalize dependent (sdecZ bits). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_line11_bytes : forall wb slen bound cb pend bits rc, Forall (fun ch => 0 <= ch < 256) (query_line11 wb slen bound cb pend bits rc).
Proof.
  intros. unfold query_line11, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** %u reads the low 32 bits of the sign-extended u32 *)
Lemma sx32_u32_low11 : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

(** %d of the sign-extended i32: the low 32 bits are the value's *)
Lemma sx32_i32_low11 : forall b, -2^31 <= b < 2^31 -> bv_unsigned (sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

(** deflatePending's two cells hold the model's values on every path *)
Lemma pend_cells11 : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

(** the tail's s10 = (rc != 0) is the model's rc_okZ *)
Lemma rc_ok11 : forall r, (if r =? 0 then 0 else 1) = rc_okZ r.
Proof. intros r. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR. reflexivity. Qed.

Lemma wb_of_mod11 : forall n, 0 <= n -> WB_OF n = n mod 256 - 64.
Proof. intros n Hn. unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the UBSan slen: dsl_u32 &         lies below 2^20 *)
Lemma land20_range : forall x, 0 <= Z.land x 1048575 < 2^20.
Proof. intros x. change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

(* ===================================================================== *)
(** ** small frame facts (   )                                          *)
(* ===================================================================== *)
Section FrU11.
Context {rc : runConstT}.

(** 11-15 P_dquery.v l.127-134: [hd_get] reads the driver's header table, no machine step *)
Lemma implMD_hd_get11 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.

(** 11-15 P_dquery.v l.136-152 *)
Lemma rw_cells_C8_CB11 : forall m A w, rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegs m A [] [C8 w] [] H) as X. cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.
Lemma rw_cat11 : forall m A A2 cs1 cs2, rw_cells psegs m A cs1 -> rw_cells psegs m A2 cs2 -> A2 = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof. intros m A A2 cs1 cs2 R1 R2 E. subst A2. apply (proj2 (rw_cells_app psegs m A cs1 cs2)). split; assumption. Qed.
Lemma rw_band11 : forall m A cs N, rw_cells psegs m A cs -> cells_size cs = N -> exists bs, rw_cells psegs m A [CB N bs].
Proof.
  intros m A cs N R E.
  assert (R' : rw_cells psegs m A ([] ++ cs ++ [])) by (cbn [app]; rewrite app_nil_r; exact R).
  pose proof (rw_cells_merge psegs m A [] cs [] R') as Y. cbn [app] in Y. rewrite E in Y. eexists. exact Y.
Qed.

(** the two constant cells the UBSan arm reads: band A's first word (       , the slen mask) and band B's FNV basis word *)
Lemma bandA_mask : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 96) [C8 (Z_to_bv 64 0xfffff)].
Proof.
  intros F m (af & rp & PC & PA & PB). unfold const_cells, P_BAND_OFF in PA.
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) PA) as [H _]. exact H.
Qed.
Lemma bandB_basis : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & PC & PA & PB). unfold const_cellsB, P_BANDB_OFF in PB.
  pose proof (proj1 (rw_cells_app psegs m _ [_; _; _; _; _; _; _; _; _] _) PB) as [_ H].
  pose proof (proj1 (rw_cells_app psegs m _ [_] _) H) as [H2 _].
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  replace (ac_sp F + 224) with (ac_sp F + 152 + 72) by lia. exact H2.
Qed.

(** P_dquery.v l.285-309 [presP_armA], the scratch-interval list S dropped (arm 11 stores into no scratch payload), over the r2
    UBSan window winArmP: stores below SPF, in [SPF, SPF + 48) or in [SPF + 264, SPF + 1208) *)
Lemma presP_armA : forall F st LA LBL m m' W,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= ac_sp F) \/ (ac_sp F <= fst iv /\ snd iv <= ac_sp F + 48)
                            \/ (ac_sp F + 264 <= fst iv /\ snd iv <= ac_sp F + 1208)) W ->
  presP F (winArmP F) m m'.
Proof.
  intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F <= x < ac_sp F + 48) /\ ~ (ac_sp F + 264 <= x < ac_sp F + 1208)))
                          -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|F1]]; lia. }
  unfold pclient, winArmP, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_SAVES_OFF, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. split; [lia|]. split; intros X; apply H2; [left| right; right; right]; exact X.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply OUT. lia.
  - apply OUT. lia.
Qed.

(** the windows: want_def's (V and the hn word at SPF + 264), the note's (V), deflatePending's two cells, all lie in winArmP *)
Lemma hn264_arm11 : forall F a, hnWinO_r2 F (ac_sp F + 264) a -> winArmP F a.
Proof. intros F a [H|[_ H]]; unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.
Lemma winVP_arm11 : forall F a, winVP F a -> winArmP F a.
Proof. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.
Lemma pend_arm11 : forall F a, (ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4 \/ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4) ->
  winArmP F a.
Proof. intros F a H. unfold winArmP, P_PEND_OFF_r2, P_BITS_OFF_r2, P_S_OFF, P_SAVES_OFF in *. lia. Qed.
Lemma none_arm11 : forall F a, False -> winArmP F a.
Proof. intros F a []. Qed.
End FrU11.

(** the note's two closed side conditions, computed once (so that the note step stays a short sentence) *)
Lemma fmt_static_dq : fmt_static_r2 U_FMT_DEF_QUERY ZF_def_query_wb = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fp_calls_dq : forall a b c e f g h,
  fp_calls (length ZF_def_query_wb) ZF_def_query_wb [PA_i a; PA_lu b; PA_lu c; PA_lu e; PA_u f; PA_i g; PA_i h] = [].
Proof. intros. vm_compute. reflexivity. Qed.

(** transports along a store list or an arm window, as one-liners (P_dquery.v l.222-226, r2 UBSan windows) *)
Ltac tr11 X MU WM := eapply rw_cells_transport; [exact X| exact MU| exact WM| cbn; lia].
Ltac kp11 X PR :=
  eapply rw_cells_presP_keepO; [exact X| exact PR| lia| cbn; lia|
    let a := fresh "a" in let Ha := fresh "Ha" in let Y := fresh "Y" in
    intros a Ha Y; cbn in Ha;
    first [ unfold hnWinO_r2 in Y; destruct Y as [Y|[_ Y]]; try (unfold winVP, P_V_OFF in Y); lia
          | unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in Y; lia
          | exact Y ]].
Ltac band3 X MU WM := eapply pconsts_transport; [exact X| exact MU| exact WM| unfold P_BANDC_OFF; cbn; lia| unfold P_BAND_OFF; cbn; lia| unfold P_BANDB_OFF; cbn; lia].

Section ArmU11.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the arm_machP fields lr_frame, lr_vm (D17b/DU/Tr2/ArmStmtP) over the free librep *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.
  Hypothesis deflateBound_siteO_r2 : deflateBound_siteO_r2_stmt librep hp.
  Hypothesis LR_GZNUL_r2 : LR_GZNUL_r2_stmt librep.
  Hypothesis compressBound_seg_r2 : compressBound_seg_r2_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z11 : zstepD 11%N = ZArmsGen.op_def_query raw_malloc raw_free ps_so set_so_ps.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the relation over stores inside [lo, SPF + 1208) (the locals band included): D17b/DU/Tr2/Sp/PA_fr_lib.minvc_reframe's proof
      with that bound and the cell record kept (11-15 P_dquery.v l.164-219 minvc_step1240, the same change) *)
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

  (** THE CORE: arm 11 in the arm_stmtP form (11-15 P_dquery.v l.335-697, dquery_O) *)
  Theorem dquery_U : arm_stmtP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 11%N.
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
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 11%N d) with (zstepD 11%N d).
    rewrite Z11. unfold ZArmsGen.op_def_query.
    unfold arm_regsP. rewrite <- U_DQ_ENTRY_arm. unfold wz in *.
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
    (* ==== target_run+0x6e0: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (du_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1) by band3 BAND MU1 WM1.
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_stepA F d d st m m1 _ c c); try first [exact AOK| exact MI| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF| reflexivity].
      unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia. }
    assert (PR01 : presP F (winArmP F) m m1).
    { eapply (presP_armA F st LA LBL m m1 _); [exact HP| exact AOK| exact MU1| exact WM1|].
      constructor; [cbn; right; right; lia| constructor]. }
    (* the scratch bands' pieces at m1 *)
    assert (S0_1 : rw_cells psegs m1 (ac_sp F) [CB 48 scr]) by tr11 SB0 MU1 WM1.
    assert (SC2_1 : rw_cells psegs m1 (ac_sp F + 64) [CB 32 sc2]) by tr11 SBc2 MU1 WM1.
    assert (SC3_1 : rw_cells psegs m1 (ac_sp F + 144) [CB 8 sc3]) by tr11 SBc3 MU1 WM1.
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by tr11 SH2 MU1 WM1.
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + 1152) [CB 56 loc]) by tr11 SB2 MU1 WM1.
    (* ==== want_def(V, &hn = SPF + 264) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LRX1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, want_def_mP_r2, P_WANT_DEF_r2, P_V_OFF in WDs.
      unfold U_DQ_WANT_DEF.
      eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LRX1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR2 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even U_DQ_RET_WD) by (unfold U_DQ_RET_WD; cbn; lia).
    unfold wz in *.
    assert (PR12 : presP F (winArmP F) m1 m2) by (eapply presP_weakenO; [exact (hn264_arm11 F)| exact PR2]).
    assert (S0_2 : rw_cells psegs m2 (ac_sp F) [CB 48 scr]) by kp11 S0_1 PR2.
    assert (SC2_2 : rw_cells psegs m2 (ac_sp F + 64) [CB 32 sc2]) by kp11 SC2_1 PR2.
    assert (SC3_2 : rw_cells psegs m2 (ac_sp F + 144) [CB 8 sc3]) by kp11 SC3_1 PR2.
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]) by kp11 SH2_1 PR2.
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]) by kp11 SB2_1 PR2.
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    (* ==== the model's u32 (four u8 steps) ==== *)
    eapply (implMD_run_bind _ u32D); [intros st0; apply dsl_u32_run|].
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof PRE2 as (_ & _ & _ & _ & PL2 & PCFE2 & FEPL2 & _ & _).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    pose proof (u32_simU hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as US.
    pose proof (u32D_prstep d2) as PS3.
    destruct (u32D d2) as [sl d3] eqn:EU. cbn [fst snd] in US, PS3 |- *.
    destruct US as (SLV & REL3 & WF3 & K23). subst sl.
    set (P2 := to_bytes (d_prog d2)) in *.
    pose proof (u32_bounds (mv_frame_end c2) P2 (mv_pc c2) PCFE2) as [UR32 _].
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    (* ==== target_run+0x6f0: s0 := s ; dsl_u32(V) (out of line) ==== *)
    apply implM_prefix'.
    eapply (du_s1 _ (ac_sp F) pv m2 FR2 fc2).
    eapply evt_cut.
    { eapply (dsl_u32_spec (ac_sp F) (ac_sp F + 504) c2 P2 (ac_lo F) m2 FR2 fc2);
        [ exact V2 | rewrite F1; unfold u8ro; exact PAY2 | exact MEMI2 | exact PRE2 | exact ST2 | lia | lia
        | rewrite F1, F2; unfold zlength in PTOP2 |- *; clear - PTOP2 CE ALO AL; lia ]. }
    intros ms3 PO3. destruct PO3 as (y1 & y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & ST3).
    rewrite (ret_pc_even U_DQ_RET_U32) by (unfold U_DQ_RET_U32; cbn; lia).
    (* ---- the model past the u32: slen, the frame facts of d3 ---- *)
    set (u := u32_val c2 P2) in *.
    assert (URu : 0 <= u < 2^64) by (subst u; unfold u32_val; lia).
    set (slen := Z.land u 1048575) in *.
    assert (SLR : 0 <= slen < 2^20) by (subst slen; apply land20_range).
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (MF3 : mf 6 d d3).
    { replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF2| apply prstep_mf; [exact PS3| exact PC2]| lia| lia]. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); lia).
    assert (OB3 : d_out_bytes d3 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF3) as OBX; clear - OBX RM3; lia).
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    set (c3 := set_pc c2 (u32_pc c2 P2)) in *.
    assert (BAND3 : PCONSTS_any F m3) by band3 BAND2 MU3 WM3.
    assert (MC3 : MINVC F d3 st2 m3 c3).
    { eapply (minvc_stepA F d2 d3 st2 m2 m3 _ c2 c3);
        first [ exact AOK| exact MC2| exact BAND3| exact MU3| exact WM3| exact MI3| exact ST3| exact REL3| exact WF3| exact V3| reflexivity
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia)| assumption]. }
    assert (PR23 : presP F (winArmP F) m2 m3).
    { eapply (presP_armA F st2 LA2 LBL2 m2 m3 _); [exact HP2| exact AOK| exact MU3| exact WM3|].
      constructor; [cbn; right; right; lia|]. constructor; [cbn; left; lia| constructor]. }
    assert (S0_3 : rw_cells psegs m3 (ac_sp F) [CB 48 scr]) by tr11 S0_2 MU3 WM3.
    assert (SC2_3 : rw_cells psegs m3 (ac_sp F + 64) [CB 32 sc2]) by tr11 SC2_2 MU3 WM3.
    assert (SC3_3 : rw_cells psegs m3 (ac_sp F + 144) [CB 8 sc3]) by tr11 SC3_2 MU3 WM3.
    assert (SH2_3 : rw_cells psegs m3 (ac_sp F + 272) [CB 232 h2]) by tr11 SH2_2 MU3 WM3.
    assert (SB2_3 : rw_cells psegs m3 (ac_sp F + 1152) [CB 56 loc]) by tr11 SB2_2 MU3 WM3.
    assert (HN3 : rw_cells psegs m3 (ac_sp F + 264) [C8 hw]) by tr11 HN2 MU3 WM3.
    assert (MSK3 : rw_cells psegs m3 (ac_sp F + 96) [C8 (Z_to_bv 64 0xfffff)]) by (apply bandA_mask; exact BAND3).
    (* the locals band at m3 as [C4 j0 | C4 j1; CB 40; C4 j2 | C4 j3] (deflatePending's outputs at +1152 and +1204) *)
    pose proof (rw_cells_split_CB psegs m3 (ac_sp F + 1152) [] 56 loc [] [8; 40; 8]%nat SB2_3 ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 8 ?a :: CB 40 ?b :: CB 8 ?cc :: _) => set (lo0 := a) in LS; set (lo1 := b) in LS; set (lo2 := cc) in LS end.
    pose proof (rw_cells_cb_words m3 (ac_sp F + 1152) [] 1 lo0 [CB 40 lo1; CB 8 lo2] LS) as LS1.
    cbn [zcells zjunks app map firstn skipn] in LS1. clear LS.
    pose proof (rw_cells_cb_words m3 (ac_sp F + 1152) [C8 _; CB 40 lo1] 1 lo2 [] LS1) as LS2.
    cbn [zcells zjunks app map firstn skipn] in LS2. clear LS1.
    pose proof (rw_cells_c8_c4O m3 (ac_sp F + 1152) [] _ _ LS2) as LS3. cbn [app] in LS3. clear LS2.
    pose proof (rw_cells_c8_c4O m3 (ac_sp F + 1152) [_; _; CB 40 lo1] _ [] LS3) as LS4. cbn [app] in LS4. clear LS3.
    lazymatch type of LS4 with rw_cells _ _ _ [C4 ?a; C4 ?b; CB 40 _; C4 ?cc; C4 ?dd] =>
      set (j0 := a) in LS4; set (j1 := b) in LS4; set (j2 := cc) in LS4; set (j3 := dd) in LS4 end.
    pose proof (proj1 (rw_cells_app psegs m3 _ [C4 j0] _) LS4) as [L0 Lr]. cbn [cells_size csize Nat.add] in Lr. change (Z.of_nat 4) with 4 in Lr.
    pose proof (proj1 (rw_cells_app psegs m3 _ [C4 j1; CB 40 lo1; C4 j2] [C4 j3]) Lr) as [LM L3]. cbn [cells_size csize Nat.add] in L3. change (Z.of_nat 48) with 48 in L3.
    replace (ac_sp F + 1152 + 4) with (ac_sp F + 1156) in LM, L3 by lia.
    replace (ac_sp F + 1156 + 48) with (ac_sp F + 1204) in L3 by lia.
    clear LS4 Lr.
    pose proof MC3 as (LA3 & LBL3 & errv3 & V3' & REL3' & WF3' & BAND3' & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3' & AUX3).
    assert (PR03 : presP F (winArmP F) m m3) by (eapply presP_trans; [exact PR01| eapply presP_trans; [exact PR12| exact PR23]]).
    destruct w as [[[[slot hnv] z] ds]|].
    2:{ (* ===== want_def gave NULL: DSL_SKIP ===== *)
        assert (PV0 : pv = 0) by exact WRES.
        cbv beta iota.
        eapply (du_s2 _ (ac_sp F) pv u j0 j3 m3 FR2 fc2);
          [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PVR| exact URu| exact MI3| exact L0| exact L3| exact MSK3| |
           intros m4 PNZ; exfalso; exact (PNZ PV0)].
        intros m4 _ MU4 WM4 MI4 L0' L3'. apply evt_done.
        apply implMD_ret. apply evt_done. cbn [fst snd].
        assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
        assert (MC4 : MINVC F d3 st2 m4 c3).
        { eapply (minvc_stepA F d3 d3 st2 m3 m4 _ c3 c3);
            first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact V4| exact REL3| exact WF3| reflexivity
                  | band3 BAND3 MU4 WM4
                  | (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia])
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia)]. }
        assert (PR34 : presP F (winArmP F) m3 m4).
        { eapply (presP_armA F st2 LA3 LBL3 m3 m4 _); [exact HP3| exact AOK| exact MU4| exact WM4|].
          constructor; [cbn; right; right; lia|]. constructor; [cbn; right; right; lia| constructor]. }
        assert (PRA4 : presP F (winArmP F) m m4) by (eapply presP_trans; [exact PR03| exact PR34]).
        assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]) by tr11 S0_3 MU4 WM4.
        assert (SC2_4 : rw_cells psegs m4 (ac_sp F + 64) [CB 32 sc2]) by tr11 SC2_3 MU4 WM4.
        assert (SC3_4 : rw_cells psegs m4 (ac_sp F + 144) [CB 8 sc3]) by tr11 SC3_3 MU4 WM4.
        assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by tr11 SH2_3 MU4 WM4.
        assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 hw]) by tr11 HN3 MU4 WM4.
        assert (LM4 : rw_cells psegs m4 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by tr11 LM MU4 WM4.
        assert (PSCR4 : pscratch F m4).
        { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0_4|]. split; [exists sc2; exact SC2_4|].
          split; [exists sc3; exact SC3_4|]. split.
          - eapply rw_band11; [eapply rw_cat11; [exact HN4| exact SH2_4| cbn; lia]| reflexivity].
          - eapply rw_band11; [eapply rw_cat11; [exact L0'| eapply rw_cat11; [exact LM4| exact L3'| cbn; lia]| cbn; lia]| reflexivity]. }
        assert (AF3 : arm_frame d d3) by (eapply mf_arm_frame; [exact MF3| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
        rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
        destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 11%N d d3 m m4 st2 c3 DSL_SKIP AOK NOK NLE NSK ltac:(unfold DSL_SKIP; lia) MC4 PSCR4 PRA4 DI3 AF3)
          as (WFC4 & V4' & MEMI4' & SP0 & SPB & PRIME4 & TK).
        eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c3 FR2 fc2 WFC4 m4 (Z.of_N 11) DSL_SKIP);
          [lia| unfold DSL_SKIP; lia| exact V4'| exact PRIME4| exact MEMI4'|].
        eapply TK. exact FRM2. }
    (* ===== want_def gave the stream at pv: deflatePending, deflateBound, compressBound, the note ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2).
    subst hw.
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pending] pbits] eqn:EPD.
    cbv beta iota zeta.
    (* ==== target_run+0x6fc: pend := 0 ; bits := 0 ; s != NULL ; slen ; deflatePending(s, SPF + 1152, SPF + 1204) ==== *)
    eapply (du_s2 _ (ac_sp F) pv u j0 j3 m3 FR2 fc2);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PVR| exact URu| exact MI3| exact L0| exact L3| exact MSK3|
       intros m4 PZ; exfalso; lia| ].
    intros m4 _ MU4 WM4 MI4 L0' L3'.
    assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (BAND4 : PCONSTS_any F m4) by band3 BAND3 MU4 WM4.
    assert (ST4 : stk psegs m4 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]).
    assert (MC4 : MINVC F d3 st2 m4 c3).
    { eapply (minvc_stepA F d3 d3 st2 m3 m4 _ c3 c3);
        first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact V4| exact REL3| exact WF3| exact BAND4| exact ST4| reflexivity
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia)]. }
    assert (PR34 : presP F (winArmP F) m3 m4).
    { eapply (presP_armA F st2 LA3 LBL3 m3 m4 _); [exact HP3| exact AOK| exact MU4| exact WM4|].
      constructor; [cbn; right; right; lia|]. constructor; [cbn; right; right; lia| constructor]. }
    assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite E3H; exact NTH2).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by exact PWS2.
    assert (S0_4 : rw_cells psegs m4 (ac_sp F) [CB 48 scr]) by tr11 S0_3 MU4 WM4.
    assert (SC2_4 : rw_cells psegs m4 (ac_sp F + 64) [CB 32 sc2]) by tr11 SC2_3 MU4 WM4.
    assert (SC3_4 : rw_cells psegs m4 (ac_sp F + 144) [CB 8 sc3]) by tr11 SC3_3 MU4 WM4.
    assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by tr11 SH2_3 MU4 WM4.
    assert (HN4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by tr11 HN3 MU4 WM4.
    assert (LM4 : rw_cells psegs m4 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by tr11 LM MU4 WM4.
    eapply evt_cut.
    { rewrite <- PWS3.
      eapply (deflatePending_siteO_r2 F d3 st2 m4 c3 slot z ds hnv (Z_to_bv 64 0) (Z_to_bv 64 0));
        [ exact AOK | exact MC4 | exact SLT | exact NTH3 | exact L0' | exact L3' | rewrite unsigned_lit by (unfold U_DQ_RET_PEND; cbn; lia); unfold U_DQ_RET_PEND; cbn; reflexivity | exact FRM2 ]. }
    intros ms6 PO6. unfold dpd_postO in PO6. rewrite EPD in PO6. cbv beta iota in PO6.
    (*                                     (republished        after the plain twin): the post's last conjuncts are now
       presP, munch [pend; bits; (lo, SPF)] and wmono *)
    destruct PO6 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & fc6 & m6 & -> & FRM6 & RCR & PDR & PBR & MC6 & PC6 & BC6 & PR46 & MU46 & WM46).
    rewrite PWS3.
    pose proof (pend_cells11 ds rcv pending pbits EPD) as [PCe BCe]. rewrite PCe in PC6. rewrite BCe in BC6.
    rewrite (ret_pc_even U_DQ_RET_PEND) by (unfold U_DQ_RET_PEND; cbn; lia).
    assert (PR46' : presP F (winArmP F) m4 m6) by (eapply presP_weakenO; [exact (pend_arm11 F)| exact PR46]).
    assert (S0_6 : rw_cells psegs m6 (ac_sp F) [CB 48 scr]) by kp11 S0_4 PR46.
    assert (SC2_6 : rw_cells psegs m6 (ac_sp F + 64) [CB 32 sc2]) by kp11 SC2_4 PR46.
    assert (SC3_6 : rw_cells psegs m6 (ac_sp F + 144) [CB 8 sc3]) by kp11 SC3_4 PR46.
    assert (SH2_6 : rw_cells psegs m6 (ac_sp F + 272) [CB 232 h2]) by kp11 SH2_4 PR46.
    assert (HN6 : rw_cells psegs m6 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by kp11 HN4 PR46.
    assert (LM6 : rw_cells psegs m6 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by kp11 LM4 PR46.
    (* ==== target_run+0x724: s2 := rc ; s3 := (u8) hn - 64 ; deflateBound(s, slen) ==== *)
    eapply (du_s3 _ (ac_sp F) pv slen hnv (Z_to_bv 64 rcv) m6 FR2 fc6); [lia| lia| exact HNR| apply rw_cells_C8_CB11; exact HN6|].
    pose proof MC6 as (LA6 & LBL6 & errv6 & V6 & REL6 & WF6 & BAND6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6 & AUX6).
    eapply evt_cut.
    { rewrite <- PWS3.
      eapply (deflateBound_siteO_r2 F d3 st2 m6 c3 slot z ds hnv slen);
        [ exact AOK | exact MC6 | exact SLT | exact NTH3
        | intros NZ; destruct (LR_GZNUL_r2 m6 d3 (pws c3) LA6 LBL6 LR6 (nth (N.to_nat slot) (d_h d3) h_empty) z ds
                                 ltac:(apply nth_In; rewrite (vw_h_len _ WF3); lia) ltac:(rewrite <- nthN_nth, NTH3; reflexivity)) as [G0|[_ HN]];
          [contradiction| exact HN]
        | lia
        | rewrite unsigned_lit by (unfold U_DQ_RET_BOUND; cbn; lia); unfold U_DQ_RET_BOUND; cbn; reflexivity
        | exact FRM6 ]. }
    intros ms7 PO7. unfold dbd_postO in PO7.
    destruct PO7 as (f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & f12 & f13 & fc7 & m7 & -> & FRM7 & BNDR & MC7 & PR67).
    rewrite PWS3.
    rewrite (ret_pc_even U_DQ_RET_BOUND) by (unfold U_DQ_RET_BOUND; cbn; lia).
    assert (PR67' : presP F (winArmP F) m6 m7) by (eapply presP_weakenO; [exact (none_arm11 F)| exact PR67]).
    (* ==== target_run+0x73c: s0 := bound ; compressBound(slen) ==== *)
    eapply (du_s4 _ (ac_sp F) slen _ m7 FR2 fc7).
    pose proof (compressBound_small slen SLR) as [_ CBR].
    eapply (compressBound_seg_r2 _ slen m7 FR2 fc7); [exact SLR|]. intros y11' y12' y13'.
    rewrite (ret_pc_even U_DQ_RET_CB) by (unfold U_DQ_RET_CB; cbn; lia).
    (* ==== target_run+0x748: the note's arguments, rc at 0(SPF), s3 from band B ; dsl_note ==== *)
    assert (S0_7 : rw_cells psegs m7 (ac_sp F) [CB 48 scr]) by kp11 S0_6 PR67.
    pose proof (rw_cells_split_CB psegs m7 (ac_sp F) [] 48 scr [] [8; 40]%nat S0_7 ltac:(reflexivity)) as SS. cbn [mk_CB_cells app] in SS.
    lazymatch type of SS with rw_cells _ _ _ (CB 8 ?a :: CB 40 ?b :: _) => set (sc0 := a) in SS; set (sc1 := b) in SS end.
    pose proof (rw_cells_cb_words m7 (ac_sp F) [] 1 sc0 [CB 40 sc1] SS) as SS1. cbn [zcells zjunks app map firstn skipn] in SS1. clear SS.
    pose proof (proj1 (rw_cells_app psegs m7 (ac_sp F) [_] [CB 40 sc1]) SS1) as [SC0 SC1]. cbn [cells_size csize Nat.add] in SC1. change (Z.of_nat 8) with 8 in SC1.
    clear SS1.
    assert (PC7 : rw_cells psegs m7 (ac_sp F + 1152) [C4 (Z_to_bv 64 pending)]) by kp11 PC6 PR67.
    assert (BC7 : rw_cells psegs m7 (ac_sp F + 1204) [C4 (Z_to_bv 64 pbits)]) by kp11 BC6 PR67.
    pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7 & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
    assert (BS7 : rw_cells psegs m7 (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)]) by (apply bandB_basis; exact BAND7).
    eapply (du_s5 _ (ac_sp F) slen (dbd_val d3 ds slen) (Deflate.compressBound_m slen) pending pbits (hnv mod 256 - 64) (Z_to_bv 64 rcv) _ _ m7 FR2 fc7);
      [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact PDR| exact PBR| exact MEMI7| exact PC7| exact BC7| exact SC0| exact BS7|].
    intros m8 MU78 WM78 MI8 RC8 PC8 BC8 BS8.
    apply evt_done.
    (* ---- the invariant at m8 ---- *)
    assert (V8 : VAT psegs m8 (ac_sp F + P_V_OFF) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V7| exact MU78| exact WM78| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (BAND8 : PCONSTS_any F m8) by band3 BAND7 MU78 WM78.
    assert (ST8 : stk psegs m8 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST7| exact MU78| exact WM78| cbn; lia]).
    assert (MC8 : MINVC F d3 st2 m8 c3).
    { eapply (minvc_stepA F d3 d3 st2 m7 m8 _ c3 c3);
        first [ exact AOK| exact MC7| exact MU78| exact WM78| exact MI8| exact V8| exact REL3| exact WF3| exact BAND8| exact ST8| reflexivity
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia)]. }
    assert (PR78 : presP F (winArmP F) m7 m8).
    { eapply (presP_armA F st2 LA7 LBL7 m7 m8 _); [exact HP7| exact AOK| exact MU78| exact WM78|].
      constructor; [cbn; right; left; lia| constructor]. }
    (* ==== the model: gzh <- hd_get ; the note ==== *)
    apply implMD_hd_get11. cbv beta.
    rewrite (wb_of_mod11 hnv) by lia.
    change (DeflateApi2.deflateBound_gm (hd_lookup (zt_heads (d_t d3)) (ds_gzhead ds)) ds slen) with (dbd_val d3 ds slen).
    change (s"def_query wb=" ++ sdecZ (hnv mod 256 - 64) ++ s" len=" ++ udecZ slen ++ s" bound=" ++ udecZ (dbd_val d3 ds slen)
            ++ s" cbound=" ++ udecZ (Deflate.compressBound_m slen) ++ s" pend=" ++ udecZ pending ++ s" bits=" ++ sdecZ pbits ++ s" rc=" ++ sdecZ rcv ++ nl)
      with (query_line11 (hnv mod 256 - 64) slen (dbd_val d3 ds slen) (Deflate.compressBound_m slen) pending pbits rcv).
    eapply implMD_bind.
    { (*     size gate: the call and its sixteen side conditions as separate sentences (one sentence was 3.0 s) *)
      eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d3 st2 m8 c3 ZF_def_query_wb _
                [PA_i (hnv mod 256 - 64); PA_lu slen; PA_lu (dbd_val d3 ds slen); PA_lu (Deflate.compressBound_m slen);
                 PA_u pending; PA_i pbits; PA_i rcv] U_FMT_DEF_QUERY [Z_to_bv 64 rcv] []).
      - exact AOK.
      - exact MC8.
      - apply rw_cells_nil17; lia.
      - cbn; lia.
      - exact A16.
      - unfold P_VNOTE_DEPTH_r2; lia.
      - pose proof (rw_cells_bytes_at _ _ _ _ RC8) as B; cbn [cells_bytes cbytes u64s] in B |- *; exact B.
      - exact fmt_static_dq.
      - cbn [args_static_r2 arg_static_r2 app].
        repeat split; try lia.
        all: first [ rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO
                   | apply unsigned_lit; lia
                   | apply sx32_u32_low11; lia
                   | apply sx32_i32_low11; lia ].
      - apply zline_def_query11; lia.
      - apply fp_calls_dq.
      - apply query_line11_len.
      - apply query_line11_bytes.
      - unfold zlength; cbn [length Z.of_nat]; lia.
      - clear - OB3; lia.
      - exact FRM7. }
    cbv beta. intros [] d9 st9 ms9 PO9.
    destruct PO9 as (g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & FR9 & fc9 & m9 & -> & FRM9 & Ed9 & MC9 & FRc9 & PR9 & MU9 & WM9).
    cbn [snd] in Ed9. subst d9. cbn [snd] in MC9.
    set (l9 := query_line11 _ _ _ _ _ _ _) in *.
    assert (LL9 : 1 <= zlength l9 <= 239) by (subst l9; apply query_line11_len).
    assert (DI9 : dinv (vnote_d_r2 true l9 d3)) by (apply vnote_d_dinv; [clear - LL9; lia| clear - OB3; lia| exact DI3]).
    assert (MF9 : mf 7 d (vnote_d_r2 true l9 d3)).
    { replace 7 with (6 + 1) by reflexivity. eapply mf_trans; [exact MF3| apply vnote_d_mf; [clear - LL9; lia| exact PC3]| lia| lia]. }
    set (d9 := vnote_d_r2 true l9 d3) in *.
    set (c9 := vnote_vmc_f_r2 true l9 c3 (zlength l9) (vnote_emitted_r2 c3 (zlength l9))) in *.
    rewrite (ret_pc_even U_DQ_RET_NOTE) by (unfold U_DQ_RET_NOTE; cbn; lia).
    (* ---- the five scratch bands at m9 (the note writes below SPF, in V's out words and in stdout) ---- *)
    assert (SC1_8 : rw_cells psegs m8 (ac_sp F + 8) [CB 40 sc1]) by tr11 SC1 MU78 WM78.
    assert (SC2_8 : rw_cells psegs m8 (ac_sp F + 64) [CB 32 sc2]).
    { assert (X7 : rw_cells psegs m7 (ac_sp F + 64) [CB 32 sc2]) by kp11 SC2_6 PR67. tr11 X7 MU78 WM78. }
    assert (SC3_8 : rw_cells psegs m8 (ac_sp F + 144) [CB 8 sc3]).
    { assert (X7 : rw_cells psegs m7 (ac_sp F + 144) [CB 8 sc3]) by kp11 SC3_6 PR67. tr11 X7 MU78 WM78. }
    assert (HN8 : rw_cells psegs m8 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { assert (X7 : rw_cells psegs m7 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]) by kp11 HN6 PR67. tr11 X7 MU78 WM78. }
    assert (SH2_8 : rw_cells psegs m8 (ac_sp F + 272) [CB 232 h2]).
    { assert (X7 : rw_cells psegs m7 (ac_sp F + 272) [CB 232 h2]) by kp11 SH2_6 PR67. tr11 X7 MU78 WM78. }
    assert (LM8 : rw_cells psegs m8 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]).
    { assert (X7 : rw_cells psegs m7 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by kp11 LM6 PR67. tr11 X7 MU78 WM78. }
    assert (RC9 : rw_cells psegs m9 (ac_sp F) [C8 (Z_to_bv 64 rcv)]).
    { eapply rw_cells_transport; [exact RC8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (SC1_9 : rw_cells psegs m9 (ac_sp F + 8) [CB 40 sc1]).
    { eapply rw_cells_transport; [exact SC1_8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (SC2_9 : rw_cells psegs m9 (ac_sp F + 64) [CB 32 sc2]).
    { eapply rw_cells_transport; [exact SC2_8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (SC3_9 : rw_cells psegs m9 (ac_sp F + 144) [CB 8 sc3]).
    { eapply rw_cells_transport; [exact SC3_8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (HN9 : rw_cells psegs m9 (ac_sp F + 264) [C8 (Z_to_bv 64 hnv)]).
    { eapply rw_cells_transport; [exact HN8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (SH2_9 : rw_cells psegs m9 (ac_sp F + 272) [CB 232 h2]).
    { eapply rw_cells_transport; [exact SH2_8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (PC9 : rw_cells psegs m9 (ac_sp F + 1152) [C4 (Z_to_bv 64 pending)]).
    { eapply rw_cells_transport; [exact PC8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (LM9 : rw_cells psegs m9 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]).
    { eapply rw_cells_transport; [exact LM8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (BC9 : rw_cells psegs m9 (ac_sp F + 1204) [C4 (Z_to_bv 64 pbits)]).
    { eapply rw_cells_transport; [exact BC8| exact MU9| exact WM9| unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - CE AL ALO; lia]. }
    assert (PSCR9 : pscratch F m9).
    { unfold pscratch, P_S_OFF, P_LOCALS_OFF. split; [| split; [exists sc2; exact SC2_9| split; [exists sc3; exact SC3_9| split]]].
      - eapply rw_band11; [eapply rw_cat11; [exact RC9| exact SC1_9| cbn; lia]| reflexivity].
      - eapply rw_band11; [eapply rw_cat11; [exact HN9| exact SH2_9| cbn; lia]| reflexivity].
      - eapply rw_band11; [eapply rw_cat11; [exact PC9| eapply rw_cat11; [exact LM9| exact BC9| cbn; lia]| cbn; lia]| reflexivity]. }
    assert (PR89 : presP F (winArmP F) m8 m9) by (eapply presP_weakenO; [exact (winVP_arm11 F)| exact PR9]).
    assert (PRA9 : presP F (winArmP F) m m9).
    { eapply presP_trans; [exact PR03|]. eapply presP_trans; [exact PR34|]. eapply presP_trans; [exact PR46'|].
      eapply presP_trans; [exact PR67'|]. eapply presP_trans; [exact PR78| exact PR89]. }
    assert (AF9 : arm_frame d d9) by (eapply mf_arm_frame; [exact MF9| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
    assert (RCB : 0 <= rc_okZ rcv <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
    (* ==== ret (rc_okZ rc): the accounting; target_run+0x778: s10 := (rc != 0), the accounting tail ==== *)
    apply implMD_ret. apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    destruct (acct_from_tailK_r2 LR_FRAME LR_VM F 11%N d d9 m m9 st9 c9 (rc_okZ rcv) AOK NOK NLE NSK RCB MC9 PSCR9 PRA9 DI9 AF9)
      as (WFC9 & V9' & MEMI9' & SP0 & SPB & PRIME9 & TK).
    eapply (du_s6 _ rcv m9 FR9 fc9); [exact RCR|].
    rewrite (rc_ok11 rcv).
    eapply (tail_generic_r2 _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) c9 FR9 fc9 WFC9 m9 (Z.of_N 11) (rc_okZ rcv));
      [lia| exact RCB| exact V9'| exact PRIME9| exact MEMI9'|].
    eapply TK. exact FRM9.
  Qed.

  (** the x form (D17b/DU/Tr2/ArmStmtP.arm_stmtPx_of) *)
  Theorem dquery_Ux : arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp 11%N.
  Proof. apply arm_stmtPx_of. exact dquery_U. Qed.

  (** RULING      the budget lift's two model facts of op 11 (BudLift.bud_keep / BlkLift.blk_keep at PS = fun _ => True) *)
  Hypothesis BK11 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 11%N.
  Hypothesis BKK11 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 11%N.

  (** THE SEGMENT:                's fixed statement, by the shared lift                              (arm_stmtPxB_of0) *)
  Theorem U_A11_proof : U_A11_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A11_stmt.
    exact (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 11%N dquery_Ux BK11 BKK11).
  Qed.
End ArmU11.
