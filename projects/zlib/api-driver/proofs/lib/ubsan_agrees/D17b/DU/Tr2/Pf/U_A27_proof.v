(*                       THE U_A27 SEGMENT PROOF (row U_A27,             ): UBSan arm 27 (mutate) of the r2 target_run
   (api r2         , pin                     , lps         ), the fixed statement D17b/DU/Tr2/Seg/U_A27.U_A27_stmt
   (ArmStmtP.arm_stmtPxB 27). Proof: du/ArmBud_r2.arm_stmtPxB_of0 (   ) from ArmStmtP.arm_stmtPx_of and U27_G2.mut_topU, whose op
   walk is the chain U27_GA.mut_phA (segment A,          ) -> U27_PB.mut_phB (segment B,         ) -> U27_PC.mut_phC (segment C,
              ) -> U27_PDE.mut_DEU (segments D+E,          ), over the machine walk U27_WA..WD and glue U27_G1 / G2 (         ).
   Section hypotheses (R1,    , R3,    ): the 11-15 UBSan proof's (pkg D17b/DU/Sp/U_mut.v l.59-87: LR_FRAME LR_VM LR_CLEAR LR_ARENA
   LR_FILE LR_BYTES LR_KINDS LR_ZSTRM LR_HP_NONE LR_HP_SOME LR_HP_NZ AM_KILL_DEF AM_KILL_INF MALLOC TW) as the DU Tr2/ArmStmtP field
   shapes over the free librep / hp; the shared sites dsl_flag_spec_r2, zalloc_siteA_r2, note_siteG_r2, report_siteGP_r2,
   acct_post_t3788_r2 (                ); BK27, BKK27 (   ). The hypothesis texts are                 segment files so they match. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_fr_lib P_fr_core P_fr_note P_fr_mut2 P_fr_mut4 PA_fr_lib PA_model P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 u8_pre_ofA_r2
  note_siteG_r2 report_siteGP_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_WA U27_WB U27_WC U27_G2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_ML.   (* qualified only: DU PA_mut also has a mut_line *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_PCS.   (* the statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_PDE.   (*          's mut_DEU, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require PSpMD.   (* implM_prefix / implMD_ret_bind / implMD_pure_bind, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_hnO.   (* rw_cells_presP_keepO, used qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require u8_pre_ofA_r2_proof.   (* the PROVED u8_pre site *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2 dsl_flag_spec_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require Import U27_GA U27_PB U27_PBS.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U27_PC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import SpinePure ArmKitP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Top.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the laws (D17b/DU/Tr2/ArmStmtP.arm_machP fields,    ):          's U27_PDE Section texts (mut_DEU's 14 hypotheses, same
      names and order) with LR_ARENA (field lr_arena) after LR_VM and LR_BYTES (field lr_bytes) after LR_FILE. The lemma
      [mut_phC] is closed by [Proof using] over exactly these 16, in this order. *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_CLEAR : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
    librep m (hclr i d) (set_nthN i ps 0) LA LBL.
  Hypothesis LR_FILE : lr_file_stmt librep.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
    lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis AM_KILL_DEF : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtP librep hp P_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INF : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtP librep hp P_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis TW : towrite_stmt.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.
  Hypothesis acct_post_t3788_r2 : acct_post_t3788_r2_stmt librep hp.
  Hypothesis LR_HP_NZ : forall o pv, hp (Some o) pv -> 0 < pv.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt librep hp.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
  Hypothesis BK27 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 27%N.
  Hypothesis BKK27 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 27%N.

  Theorem U_A27_proof : U_A27_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A27_stmt.
    apply (arm_stmtPxB_of0 zstepD zkill_def zkill_inf zser_def zser_inf librep hp 27%N); [| exact BK27| exact BKK27].
    apply arm_stmtPx_of.
    apply (mut_topU zstepD zkill_def zkill_inf zser_def zser_inf librep hp).
    exact (mut_phA zkill_def zkill_inf librep hp LR_FRAME LR_VM dsl_flag_spec_r2 acct_post_t3788_r2 LR_HP_NZ LR_HP_NONE LR_KINDS LR_BYTES
             (mut_phB zkill_def zkill_inf librep hp LR_FRAME LR_VM LR_ARENA MALLOC TW zalloc_siteA_r2 acct_post_t3788_r2
                (U27_PC.mut_phC zkill_def zkill_inf librep hp LR_FRAME LR_VM LR_ARENA LR_CLEAR LR_FILE LR_BYTES LR_KINDS LR_ZSTRM
                   LR_HP_SOME LR_HP_NONE AM_KILL_DEF AM_KILL_INF TW note_siteG_r2 report_siteGP_r2 acct_post_t3788_r2))).
  Qed.
End Top.
