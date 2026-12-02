(*                       ROW U_A08 of the api driver's ubsan_agrees target_run (r2 UBSan build         , pin         ,
   lps         ): arm 8 [def_header], target_run+0x164c .. +0x1808, tail +0x2944 .. +0x299c.
     U_A08_proof : U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp   (D17b.DU.Tr2.Seg.U_A08, arm_stmtPxB 8)
                   11-15 graded proof                   *.v (dhdr_O and its stages) by symbol plus offset.
   The row's parts (one tree root, D17b/DU/Tr2/Seg):
     U_A08_tail, U_A08_seg (machine segments us0 .. us23), U_A08_core, U_A08_model, U_A08_head (head + want_def + NULL exit),
     U_A08_reset, U_A08_hset, U_A08_hset2 (dsl_hset step), U_A08_top (ArmBud_r2 lift), U_A08_stages (a8K, stage statements,
     transports), U_A08_grant (stage G), U_A08_R / U_A08_R2 (stage R), U_A08_E (stage E, by          ), U_A08_cseg /
     U_A08_cstr / U_A08_NC / U_A08_N / U_A08_C (stages N and C, by            ), U_A08_T (stage T, by          ),
     U_A08_top2 (assembly).
   SECTION HYPOTHESES (each with its 11-15 source;     /     /     forms):
     LR_FRAME, LR_VM, LR_ARENA, LR_KINDS, LR_HP_SOME : arm_machP field shapes (   ; 11-15 P_dhdrO.v l.86-104 laws ->
       LibRepP lr_frame_ok / lr_vm_ok / arena / kinds; P_dhdrO_e.v Section Arm8E l.90-100)
     LR_DEF_HN_CLEAR, LR_WORDS_APART : sites/LibRepDef_r2 (   ; 11-15 P_dhdrO_r.v / P_dprimeO_r.v l.162-166)
     MALLOC : rmalloc_stmt (P_dhdrO_e.v l.104)          TW : towrite_stmt (P_dhdrO_e.v l.101;    )
     want_def_site_stmtO_r2 (du; P_dhdrO.v l.104, A_wantdefO_stmt.v l.142)
     deflateReset_siteO_r2 (du; ZD2.zd2_reset + PA_refileOG.refile_def_out0G, P_dhdrO_r.v l.290-330)
     hset_siteA_r2 (du; DU/Sp/A_hset.v l.53)          zalloc_siteA_r2 (du; P_dhdrO_f.v grant)
     dsethdr_siteO_r2 (du; 11-15 hd_new + deflateSetHeader + re-file, P_dhdrO_site.v / _pin)
     note_siteG_r2 (du; A_noteGO.v l.74)
     tail_generic_r2, acct_from_tailK_r2 (du acct_tailK_r2; P_tails.v, P_infO_lib.v l.185-261)
     Z8 (P_dhdrO.v l.110; R4 op 8 unchanged)          BK8, BKK8 (   , du/ArmBud_r2)
   Proved       modules used directly (no hypothesis): du dsl_flag_spec_r2_proof, dsl_take_spec_r2_proof,
   zalloc_siteA_r2_proof (in E), u8_pre_ofA_r2_proof, D17b/DU/Sp U_u8 / U_u32, DU/F_memcpy. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslMonad DslZlibD BudDef BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require want_def_site_stmtO_r2 acct_tailK_r2 deflateReset_siteO_r2 hset_siteA_r2
     ArmBud_r2 zalloc_siteA_r2 dsethdr_siteO_r2 note_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_stages U_A08_top2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_A08_E.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section U8Proof.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  Hypothesis LR_DEF_HN_CLEAR : LR_DEF_HN_CLEAR_stmt librep.
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2.want_def_site_stmtO_r2_stmt librep hp.
  Hypothesis deflateReset_siteO_r2 : deflateReset_siteO_r2.deflateReset_siteO_r2_stmt librep hp.
  Hypothesis hset_siteA_r2 : hset_siteA_r2.hset_siteA_r2_stmt hp.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2.zalloc_siteA_r2_stmt librep hp.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2.dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2.note_siteG_r2_stmt.
  Hypothesis tail_generic_r2 : acct_tailK_r2.tail_generic_r2_stmt.
  Hypothesis acct_from_tailK_r2 : acct_tailK_r2.acct_from_tailK_r2_stmt librep hp.
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK8 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.
  Hypothesis BKK8 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 8%N.

  Theorem U_A08_proof : U_A08_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    exact (U_A08_of_E zstepD zkill_def zkill_inf zser_def zser_inf librep hp LR_FRAME LR_VM LR_ARENA LR_KINDS LR_HP_SOME
             LR_DEF_HN_CLEAR LR_WORDS_APART MALLOC TW want_def_site_stmtO_r2 deflateReset_siteO_r2 hset_siteA_r2 zalloc_siteA_r2
             dsethdr_siteO_r2 note_siteG_r2 tail_generic_r2 acct_from_tailK_r2 Z8 BK8 BKK8
             (U_A08_E.u8_extra_of_name librep hp LR_FRAME MALLOC TW)).
  Qed.
End U8Proof.
