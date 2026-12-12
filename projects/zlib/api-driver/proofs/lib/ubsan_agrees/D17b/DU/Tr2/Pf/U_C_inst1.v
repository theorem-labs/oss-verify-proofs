(*                       (api r2          UBSAN, lps         ): U_C_COMPOSE layer I, STAGE 1 (UBSan).
   Layer I stage 0 (U_C_inst.target_run_instU,            8073ee5e) at THE concrete instance:
     zstepD := z_stepD_allP, zkill_def := zkillD_defP, zkill_inf := zkillD_infP, zser_def := ZArmsModel.ZSD,
     zser_inf := ZArmsModel.ZSI, librep := DU LibRepP.librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp, hp := hpP
   (                                    ). Discharged here from published proofs:
     - DU librepP's ten Section laws: ZdLawsU / ZiLawsU / ZtRepLawsU (     ), so LAWS_U : lib_lawsP at the instance;
     - arms 0 and 25 by       's closed ArmI leaves (edition 2; ARM00_U         , ARM25_U         );
     - AMP by DU LibRepP.arm_machP_of: kills KILL_DEF_r2 / KILL_INF_r2 (DU sites,          ), byte serializers U_serrawT,
       nowin13 DU LibRepNoWin13; the arms k <> 27 from the arm lemmas or the open arm leaves;
     - HCHK (rows U_V2 .. U_V6), HSNAP (row U_V1), FRR (row U_S02_R).
   Leaves still open (Section hypotheses): ARM<k>_I for every arm row not discharged here. Target path      
   AgentSubmission/D17b/DU/Tr2/Pf/U_C_inst1.v; AgentSubmission roots only.
              edition 3 (          , SUPERSEDES         ): SER_INF_I and SER_DEF_I are gone.
     - K_INF: SER_INF_ok =          's U_serinfT.ser_inf_U (        , over U_serinfW         ) : SerKindsU.ser_inf_U_stmt
       (        ) at the instance; its inflate record ZI from G11's placed texts ZiInit2U.init2_U_ok, ZiApiU.prime_U,
       ZiGetDictU.getdict_U, ZiMarkU.mark_U.
     - K_DEF: SER_DEF_ok =              's U_serdef.ser_def_U (        , over          's U_serdefW         ) :
       SerKindsU.ser_def_U_stmt at the instance; its zlib deflate records stay open as the NEW leaves ZD_I : zd_libDU and
       ZD2_I : zd_lib2DU (= ZContractsU r3's open fields zd_libDU_ok_h / zd_lib3DU_ok_h; G09 ZdLibDU / ZdLib3DUok: texts in
            , not built).
     ZSD / ZSI are the serializers' streams by delta (ZArmsModel l.42-43).
              edition 4 (          , SUPERSEDES         ): ZD_I / ZD2_I are gone. ZD_ok = G09 ZdLibDU.zd_libDU_ok and ZD2_ok =
     G09 ZdLib3DUok.zd_lib3DU_ok with its nine rows, both built in       round l0bj; the proof lines are          's ZContractsU
     r6 (ea23cdeb, l.242-258) ZD_U / ZD2_U, with every module named by its full path (a later-loaded library can take over a
     short name). Module aliases below pin the short names this file used in edition 3.
              edition 5 (          ; edition 4 was never published): arms 5, 6, 7 (ArmI ARM05_U         , ARM06_U         ,
     ARM07_U 7a22ea2d, over ArmI/SitesU 4a7d2dda), 11, 12, 13 (         ARM11_U 7d576644, ARM12_U 9bd5e4b7, ARM13_U dba994d0),
     26 (ARM26_U 3b0daf1f) and 27 (          ARM27_U d21d2af3) are closed by their leaves.
              edition 6 (          , SUPERSEDES         ): + arms 3, 9 (         ARM03_U         , ARM09_U         ) and 8, 10
     (          ARM08_U 3749280a, ARM10_U 25ee57fb, over ArmI/SitesU2 28884275). The leaves take the contract fields (ZD, ZD2,
     ZD_INIT2, ZD_COPY) as Section hypotheses: ctr gives them from ZD_ok / ZD2_ok.
              edition 7 (          , SUPERSEDES         ): + arms 18, 20, 24 (          ARM18_U         , ARM20_U         ,
     ARM24_U         , over ArmI/SitesU3         ). Their contracts: ZI_INIT2 (from ZI_ok), the inflateBack record (site proof
     du/zib_libDP_r2_proof with G11 ZiBackInitU / ZiBackEndU), and three NEW open leaves at the zlib contract level:
     ZI_GH_I (inflateGetHeader), ZI_INFL_I (inflate), ZIB_BACK_I (inflateBack).
              edition 8 (          , SUPERSEDES         ): + arms 1, 2, 4 (         ARM01_U         , ARM02_U         ,
     ARM04_U         ). Arms 1 and 2 take the compress / uncompress record: NEW open leaf ZC_I (zc_libDU).
              edition 9 (          , SUPERSEDES         ): ZIB_BACK_I is CLOSED (ZIB_BACK_ok) by G06's D17b/J6B/IbFinal6.inf_back_U
     (built in      ). Open contract leaves left: ZI_GH_I, ZI_INFL_I (G11 ZiLib2U, not built), ZC_I (G11 ZcLibDU, not built).
              edition 10 (          , SUPERSEDES         ): + arms 14, 15, 16, 17, 19, 21, 22, 23 (          ARM14_U         ,
     ARM15_U 6be3560e, ARM16_U ccb36353, ARM17_U 04aa6b68, ARM19_U 9b35a286, ARM21_U a5b7beef, ARM22_U 6e1adb8d, ARM23_U 4e4906fe,
     over its ArmI site texts). NO ARM LEAF IS LEFT. ZI_GH_I / ZI_INFL_I are folded into ONE leaf ZI2_I : zi_lib2DU (the whole
     second inflate record; arms 14-16, 18, 20, 22, 23 take its fields). The only open leaves: ZI2_I and ZC_I, exactly
     ZContractsU r6's open zi_lib2DU_of_h and zc_libDU_ok_h (G11 ZiLib2U / ZcLibDU).
              edition 11 (          , SUPERSEDES edition 10): ZI2_I and ZC_I are CLOSED (ZI2_ok, ZC_ok): G11 ZiLib2U + ZiSyncU
     (      l0bn) and G11 ZcLibDU (                  ,      overlay copy) over ZdC1U.c1_ok. THE UBSAN TOP HAS NO LEAF LEFT. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_ifaceX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRep DriverD DriverDFacts ArmSpec ProgD DslPrimDFacts DslRunDFacts SpinePure SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_S02_R.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A00 U_A01 U_A02 U_A03 U_A04 U_A05 U_A06 U_A07 U_A08 U_A09 U_A10 U_A11 U_A12 U_A13 U_A14 U_A15 U_A16 U_A17 U_A18 U_A19 U_A20 U_A21 U_A22 U_A23 U_A24 U_A25 U_A26 U_A27.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_C_inst.
(* the instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZArmsModel BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU ZiLawsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU ZtRepLawsU LibRepNoWin13 U_serrawT.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RF_malloc_spec RF_free_spec.
(* edition 3: the K_DEF / K_INF serializers and the contract records they take *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU ZdStmt2DU ZiStmtDU SerKindsU U_serinfT U_serdef ZContractsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInit2U ZiApiU ZiGetDictU ZiMarkU.
(* edition 4: the deflate records ZD / ZD2 (G09,       l0bj) and ZD2's nine rows *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLibDU ZdLib3DUok ZdPblSmallU ZdParamsU ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiPostU ZdRdiSdU ZdDeqCopy14U ZdRdiCopy14U ZdHzPswU.
(* edition 7: the inflate contract statements arms 18 / 20 / 24 take, and the inflateBack record's site proof *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmt2DU ZtHrepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiBackStmtDU ZiBackRepU ZiBackInitU ZiBackEndU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zib_libDP_r2 zib_libDP_r2_proof.
(* edition 8: the compress / uncompress record arms 1 / 2 take *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zc_libDP_r2.
(* edition 9: inflateBack() (G06) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require IbFinal6.
(* edition 11: the second inflate record (G11 ZiLib2U, ZiSyncU) and the compress record (G11 ZcLibDU + the DU zc deflate rows) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiLib2U ZiSyncU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdC1U ZdPblSmallU ZdRdiProjU ZdRdiBsU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcLibDU ZcRep0U.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZcStmtDU.
(* site statements (for the head dispatch) and their proofs *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2
  strlen_spec_r2 acct_tailK_r2 note_siteG_r2 report_siteGP_r2 minv_reframe_r2 u8_pre_ofA_r2 note_siteP_r2 ser_siteP_r2
  dsl_flag_spec_r2 P_dsl_hclear_seg_r2 anote_siteL_r2 acct_post_r2 KILL_DEF_r2 KILL_INF_r2 dsl_zalloc_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zlibVersion_seg_r2_proof zlibCompileFlags_seg_r2_proof
  compressBound_seg_r2_proof strlen_spec_r2_proof acct_tailK_r2_proof note_siteG_r2_proof report_siteGP_r2_proof
  minv_reframe_r2_proof u8_pre_ofA_r2_proof note_siteP_r2_proof ser_siteP_r2_proof dsl_flag_spec_r2_proof
  P_dsl_hclear_seg_r2_proof anote_siteL_r2_proof acct_post_r2_proof KILL_DEF_r2_proof KILL_INF_r2_proof
  dsl_zalloc_spec_r2_proof towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op0_r2_keep Op0_r2 Op10_r2 Op13_r2 Op15_r2 Op21_r2 Op22_r2 Op_bridge_r2.
(* the rows *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf.ArmI Require ARM00_U ARM25_U ARM05_U ARM06_U ARM07_U ARM11_U ARM12_U ARM13_U ARM26_U ARM27_U ARM03_U ARM08_U ARM09_U ARM10_U ARM18_U ARM20_U ARM24_U ARM01_U ARM02_U ARM04_U ARM14_U ARM15_U ARM16_U ARM17_U ARM19_U ARM21_U ARM22_U ARM23_U.   (* the ArmI leaves (editions 2 and 5) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_S02_R_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Pf Require U_V1_HEAD_proof U_V2_SUB0_proof U_V4_SUB14_proof U_V5_SUB5_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require U_V3_SUB23_proof U_V6_SUB6_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_C_inst1 () := KReplay.lz_vm "##VzK=9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU3Tr22Pf9U_C_inst18ZiStmtDU8zi_libDU01C!t/o6ZiRepU8srep_infC;!t']2Zi8ZiInit2U:init2_U_ok!t~p>RF_malloc_spec<r!s3-!t7p<RF_free!t$$@r!s1+_proo!vEc6ZiApiU7prime_U!stb:ZiGetDictU9getdict!szd7ZiMarkU6mark_UC<!vyd8!vy'@target_run!s6$UC:!t'Z7DslSpec:ZArmsModel3ZSD!svrI!}#rd!}#,def!t'rtRepU4trep!t#w3tf!s~rInstU16AMP!#30r!t%&8ARM00!t'~01!t'~02!t'~03!t'~04!t'~05!t'~06!t'~07!t'~08!t'~09!t'~1!}X~M1!}X~M1!}X~M1!}X~M1!}X~M1!}X~M1!}X~M1!}X~M1!}X~M1!}X~M2!}X~M2!}X~M2!}X~M2!}X~M2!}X~M2!}X~M2!}X~M2!}X{6FRR!t%z7HCHK!v2{HSNAP_ok".
(* edition 4: pin the short module names of edition 3 to the libraries edition 3 used (round c6) *)
Module ZdRepU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRepU.
Module ZdLawsU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLawsU.
Module ZiRepU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiRepU.
Module ZiLawsU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLawsU.
Module ZtRepU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepU.
Module ZtRepLawsU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtRepLawsU.
Module LibRepNoWin13 := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.LibRepNoWin13.
Module RF_malloc_spec := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_malloc_spec.
Module RF_free_spec := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RF_free_spec.
Module ZdStmtDU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmtDU.
Module ZdStmt2DU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.
Module ZiStmtDU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmtDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section InstU1.
  Context {rc : runConstT}.
  #[local] Abbreviation ZSD := ZArmsModel.ZSD.
  #[local] Abbreviation ZSI := ZArmsModel.ZSI.
  #[local] Abbreviation LRI := (librepP ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp).
  #[local] Abbreviation AST := (@arm_stmtPxB rc z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP).

  Ltac ghead t := lazymatch t with ?f _ => ghead f | _ => t end.
  (** DU librepP's Section laws at the instance (                    rows 27-32) *)
  Ltac lawtac :=
    first [ exact ZdLawsU.srep_def_frame_ok | exact ZdLawsU.srep_def_map_ok
          | exact ZiLawsU.srep_inf_frame_ok | exact ZiLawsU.srep_inf_map_ok
          | exact ZtRepLawsU.trep_frame_ok | exact ZtRepLawsU.trep_fp_ok | exact ZtRepLawsU.trep_arena_ok
          | exact ZtRepLawsU.trep_cells_ok | exact ZtRepLawsU.trep_begin_ok | exact ZtRepLawsU.trep_t_ok ].

  Lemma LAWS_U : lib_lawsP LRI hpP.
  Proof. eapply lib_lawsP_ok; lawtac. Qed.

  Ltac lawtacF :=
    first [ lawtac
          | exact (ll_frame _ _ LAWS_U) | exact (ll_frame_s _ _ LAWS_U) | exact (ll_vm _ _ LAWS_U) | exact (ll_clear _ _ LAWS_U)
          | exact (ll_arena _ _ LAWS_U) | exact (ll_begin _ _ LAWS_U) | exact (ll_empty _ _ LAWS_U) | exact (ll_statics _ _ LAWS_U)
          | exact (ll_fa_ready _ _ LAWS_U) | exact (ll_bytes _ _ LAWS_U) | exact (ll_kinds _ _ LAWS_U)
          | exact (ll_hp_none _ _ LAWS_U) | exact (ll_hp_some _ _ LAWS_U) | exact (ll_hp_nz _ _ LAWS_U)
          | exact (ll_zstrm _ _ LAWS_U) ].

  (** Z<k> : zstepD k = <op>, as in P_C_inst1 (the r2 op copies of DP Sites/Ops through Op_bridge_r2;    ) *)
  Ltac zeq :=
    lazymatch goal with
    | |- _ = @Op0_r2.op_info_r2 _ _ _ _ => exact Op_bridge_r2.Z0_inst_r2
    | |- _ = Op10_r2.op_def_push_r2 _ _ _ _ => exact Op_bridge_r2.Z10_inst_r2
    | |- _ = Op13_r2.op_def_reset_r2 _ _ _ _ => exact Op_bridge_r2.Z13_inst_r2
    | |- _ = Op15_r2.op_inf_reset_r2 _ _ _ _ => exact Op_bridge_r2.Z15_inst_r2
    | |- _ = Op21_r2.op_inf_query_r2 _ _ _ _ => exact Op_bridge_r2.Z21_inst_r2
    | |- _ = Op22_r2.op_inf_sync_r2 _ _ _ _ => exact Op_bridge_r2.Z22_inst_r2
    | _ => reflexivity
    end.

  Ltac leafU :=
    lazymatch goal with
    | |- ?G =>
      let h := ghead G in
      lazymatch h with
      | @towrite_stmt => exact towrite_proof_r2_proof.towrite_proof_r2
      | @eq => zeq
      | @BudLift.bud_keep => first [ eapply Op0_r2_keep.bud_keep_0_r2; zeq
                                   | apply BudConc.bud_keep_nd; reflexivity | apply BudConc.bud_keep_df; reflexivity ]
      | @BlkLift.blk_keep => first [ eapply Op0_r2_keep.blk_keep_0_r2; zeq
                                   | apply BlkConc.blk_keep_nd; reflexivity | apply BlkConc.blk_keep_df; reflexivity ]
      | @zlibVersion_seg_r2.zlibVersion_seg_r2_stmt => exact zlibVersion_seg_r2_proof.zlibVersion_seg_r2
      | @zlibCompileFlags_seg_r2.zlibCompileFlags_seg_r2_stmt => exact zlibCompileFlags_seg_r2_proof.zlibCompileFlags_seg_r2
      | @compressBound_seg_r2.compressBound_seg_r2_stmt => exact compressBound_seg_r2_proof.compressBound_seg_r2
      | @strlen_spec_r2.strlen_spec_r2_stmt => exact strlen_spec_r2_proof.strlen_spec_r2
      | @acct_tailK_r2.tail_generic_r2_stmt => exact acct_tailK_r2_proof.tail_generic_r2
      | @acct_tailK_r2.acct_from_tailK_r2_stmt => exact (acct_tailK_r2_proof.acct_from_tailK_r2 _ _)
      | @note_siteG_r2.note_siteG_r2_stmt => exact note_siteG_r2_proof.note_siteG_r2_proof
      | @report_siteGP_r2.report_siteGP_r2_stmt => exact report_siteGP_r2_proof.report_siteGP_r2_proof
      | @minv_reframe_r2.minv_reframe_r2_stmt => exact (minv_reframe_r2_proof.minv_reframe_r2 _ _)
      | @u8_pre_ofA_r2.u8_pre_ofA_r2_stmt => exact (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof _)
      | @note_siteP_r2.note_siteP_r2_stmt => exact note_siteP_r2_proof.note_siteP_r2_proof
      | @ser_siteP_r2.ser_siteP_r2_stmt => exact ser_siteP_r2_proof.ser_siteP_r2_proof
      | @dsl_flag_spec_r2.dsl_flag_spec_stmt_r2 => exact dsl_flag_spec_r2_proof.dsl_flag_spec_r2
      | @P_dsl_hclear_seg_r2.P_dsl_hclear_seg_r2_stmt => exact P_dsl_hclear_seg_r2_proof.P_dsl_hclear_seg_r2_proof
      | @anote_siteL_r2.anote_siteL_r2_stmt => exact anote_siteL_r2_proof.anote_siteL_r2_proof
      | @acct_post_r2.acct_post_generic_r2_stmt => exact (acct_post_r2_proof.acct_post_generic_r2 _ _)
      | @dsl_zalloc_spec_r2.dsl_zalloc_spec_stmt_r2 => exact dsl_zalloc_spec_r2_proof.dsl_zalloc_spec_r2_proof
      | @KILL_DEF_r2.KILL_DEF_r2_stmt => eapply KILL_DEF_r2_proof.KILL_DEF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]
      | @KILL_INF_r2.KILL_INF_r2_stmt => eapply KILL_INF_r2_proof.KILL_INF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]
      | @rfree_stmt => exact RF_free_spec.rfree_spec_proof
      | @rmalloc_stmt => exact RF_malloc_spec.rmalloc_spec
      | _ => lawtacF
      end
    end.

  (** rows U_A00, U_A25:       's closed leaves (ArmI,                 ; edition 2 takes them by md5) *)
  Lemma ARM00_ok : U_A00_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. exact (ARM00_U.ARM00_U ZSD ZSI). Qed.
  Lemma ARM25_ok : U_A25_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. exact (ARM25_U.ARM25_U ZSD ZSI). Qed.

  (** the destructors and the byte serializers at the instance *)
  Lemma KILLD_ok : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP LRI hpP P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Proof. eapply KILL_DEF_r2_proof.KILL_DEF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]. Qed.
  Lemma KILLI_ok : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP LRI hpP P_INFLATE_END (zkillD_infP z st) pv F i d.
  Proof. eapply KILL_INF_r2_proof.KILL_INF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]. Qed.
  Lemma SER_RAW_ok : @ser_stmtP rc LRI hpP K_RAW ser_bytes_streamf.
  Proof. eapply U_serrawT.ser_raw_U; lawtacF. Qed.
  Lemma SER_ZBUF_ok : @ser_stmtP rc LRI hpP K_ZBUF ser_bytes_streamf.
  Proof. eapply U_serrawT.ser_zbuf_U; lawtacF. Qed.
  Lemma NOWIN13_ok : forall m d ps LA LBL i z ds, LRI m d ps LA LBL -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      dslp_win13 ds = false.
  Proof. exact (LibRepNoWin13.lr_ser_nowin13_Uc _ _ _). Qed.

  (** the zlib deflate records at the concrete representations (edition 4; ZContractsU r6          l.242-258) *)
  Lemma ZD_ok : ZdStmtDU.zd_libDU ZdRepU.srep_def ZtRepU.trep.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLibDU.zd_libDU_ok rc). Qed.
  Lemma ZD2_ok : ZdStmt2DU.zd_lib2DU ZdRepU.srep_def ZtRepU.trep.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdLib3DUok.zd_lib3DU_ok;
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdPblSmallU.pbl_small0_U
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdPblSmallU.pbl_smallG_U
            | exact (conj OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
                     (conj OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiPostU.rdi_sethdr
                     (conj OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
                     (conj OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                           OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdHzPswU.rdi_params_switch14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdParamsU.gsn_okU
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiSdU.rdi_setdict
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip ].
  Qed.

  (** SerKindsU's srep_laws at the instance *)
  Lemma SREP_LAWS_ok : SerKindsU.srep_laws ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp.
  Proof.
    exact (conj ZdLawsU.srep_def_frame_ok (conj ZiLawsU.srep_inf_frame_ok (conj ZdLawsU.srep_def_map_ok
          (conj ZiLawsU.srep_inf_map_ok (conj ZtRepLawsU.trep_frame_ok ZtRepLawsU.trep_fp_ok))))).
  Qed.

  (** the K_INF serializer (edition 3):          's U_serinfT at the instance *)
  Lemma ZI_ok : ZiStmtDU.zi_libDU ZiRepU.srep_inf.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U_C_inst1 ()) [] "##$%g0000p,2rcg001Qg002n!s5'4A!s0$O1g005j!s2&O3g007U!s@,8c!s2,:7!sL'6o").
Qed.
  Lemma SER_INF_ok : @ser_stmtP rc LRI hpP K_INF (ser_inf_streamf ZSI).
  Proof. exact (U_serinfT.ser_inf_U ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp SREP_LAWS_ok ZiLawsU.srep_inf_zs_ok ZI_ok). Qed.

  (** the K_DEF serializer (edition 3):              's U_serdef at the instance, over ZD_I / ZD2_I *)
  Lemma SER_DEF_ok : @ser_stmtP rc LRI hpP K_DEF (ser_def_streamf ZSD).
  Proof.
    exact (U_serdef.ser_def_U ZdRepU.srep_def ZiRepU.srep_inf ZtRepU.trep ZtRepU.tfp SREP_LAWS_ok ZContractsU.SREP_DEF_ZS
             LibRepNoWin13.srep_def_rdi_U ZD_ok ZD2_ok).
  Qed.

  (** edition 5: the contract fields the ArmI leaves take as Section hypotheses (from ZD_ok / ZD2_ok; ZContractsP's form) *)
  Lemma ZD_INIT2_ok : ZdStmtDU.deflateInit2_stmtU ZdRepU.srep_def.
  Proof. destruct ZD_ok as [I2 _ _]. exact I2. Qed.
  Lemma ZD_COPY_ok : ZdStmt2DU.deflateCopy_stmtU ZdRepU.srep_def.
  Proof. destruct ZD2_ok as [_ _ _ _ _ _ _ _ _ C]. exact C. Qed.
  (** edition 7: the inflate contract fields arms 18 / 20 / 24 take. ZI_INIT2 from ZI_ok; inflateBackInit / inflateBackEnd from
      G11's ZiBackInitU / ZiBackEndU (     ). The getheader, inflate() and inflateBack() contracts stay OPEN as the leaves
      ZI_GH_I / ZI_INFL_I / ZIB_BACK_I (ZContractsU r6: zi_lib2DU_of_h, zib_libDU_h; groups G11 / G03 / G06). *)
  Lemma ZI_INIT2_ok : ZiStmtDU.inflateInit2_stmtU ZiRepU.srep_inf.
  Proof. destruct ZI_ok as [I2 _ _ _]. exact I2. Qed.
  (* edition 10: ONE open leaf for the whole second inflate record (its 8 fields: inflate, reset2, setdict, getheader, sync,
     copy, init_, reset) = ZContractsU r6's open zi_lib2DU_of_h (G11 ZiLib2U.zi_lib2DU_of, not built in      ). It replaces
     edition 9's ZI_GH_I / ZI_INFL_I; ctr projects the field an arm leaf takes. *)
  (* edition 11: the second inflate record, CLOSED by G11's ZiLib2U.zi_lib2DU_of (      l0bn) at MALLOC / FREE and
     ZiSyncU.zi_sync_U_ok (ZContractsU r6's published form of ZI2_U) *)
  Lemma ZI2_ok : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZiStmt2DU.zi_lib2DU rc ZiRepU.srep_inf
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtHrepU.hrep OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZtHrepU.hfp.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiLib2U.zi_lib2DU_of;
      first [ exact RF_malloc_spec.rmalloc_spec | exact RF_free_spec.rfree_spec_proof
            | (eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiSyncU.zi_sync_U_ok; exact RF_free_spec.rfree_spec_proof) ].
  Qed.
  (* edition 9: inflateBack() itself is CLOSED by G06's J6B/IbFinal6.inf_back_U (built in      ) *)
  Lemma ZIB_BACK_ok : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiBackStmtDU.inflateBack_stmtU
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiBackRepU.brep_infU.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B.IbFinal6.inf_back_U rc). Qed.
  Lemma ZIB_ok : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt.
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2_proof.zib_libDP_r2_proof.
    all: first [ exact ZIB_BACK_ok
               | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiBackInitU.inflateBackInit_ok; leafU
               | eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi.ZiBackEndU.inflateBackEnd_ok; leafU ].
  Qed.
  (** edition 8: the compress / uncompress record (arms 1, 2) stays OPEN as the leaf ZC_ok (ZContractsU r6: zc_libDU_ok_h, G11
      ZcLibDU; no DU zc_libDP_r2 proof in      ) *)
  (* edition 11: the compress / uncompress record, CLOSED: G11 ZcLibDU.zc_libDU_of (                  ,      copy until
            places it) at its one premise, deflate at the zc hooks = ZdC1U.c1_ok + its three rows (     ); the statement
     record ZcStmtDU.zc_libDU is carried into the site record zc_libDP_r2.zc_libDU field by field *)
  Lemma ZC_DEF_ok : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZdStmt2DU.deflate_stmtU OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc.ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).
  Proof.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdC1U.c1_ok;
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdPblSmallU.pbl_small0_Zc | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiProjU.mi0_zc
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd.ZdRdiBsU.bslibv0_zc ].
  Qed.
  Lemma ZC_ok : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zc_libDP_r2.zc_libDU rc.
  Proof.
    destruct (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc.ZcLibDU.zc_libDU_of rc ZC_DEF_ok) as [c2 u2 c u].
    constructor; assumption.
  Qed.
  Ltac ctr := first [ exact ZD_ok | exact ZD2_ok | exact ZD_INIT2_ok | exact ZD_COPY_ok | exact ZI_ok
                    | exact ZI_INIT2_ok | exact ZIB_ok | exact ZC_ok
                    | (destruct ZI2_ok as [Pinf Pre2 Psd Pgh Psy Pco Pin Pre];
                       first [ exact Pinf | exact Pre2 | exact Psd | exact Pgh | exact Psy | exact Pco | exact Pin | exact Pre ]) ].

  (** the leaves still open *)
  Lemma ARM01_ok : U_A01_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM01_U.ARM01_U; ctr. Qed.
  Lemma ARM02_ok : U_A02_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM02_U.ARM02_U; ctr. Qed.
  Lemma ARM03_ok : U_A03_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM03_U.ARM03_U; ctr. Qed.
  Lemma ARM04_ok : U_A04_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM04_U.ARM04_U; ctr. Qed.
  Lemma ARM05_ok : U_A05_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM05_U.ARM05_U; ctr. Qed.
  Lemma ARM06_ok : U_A06_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM06_U.ARM06_U; ctr. Qed.
  Lemma ARM07_ok : U_A07_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM07_U.ARM07_U; ctr. Qed.
  Lemma ARM08_ok : U_A08_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM08_U.ARM08_U; ctr. Qed.
  Lemma ARM09_ok : U_A09_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM09_U.ARM09_U; ctr. Qed.
  Lemma ARM10_ok : U_A10_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM10_U.ARM10_U; ctr. Qed.
  Lemma ARM11_ok : U_A11_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM11_U.ARM11_U; ctr. Qed.
  Lemma ARM12_ok : U_A12_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM12_U.ARM12_U; ctr. Qed.
  Lemma ARM13_ok : U_A13_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM13_U.ARM13_U; ctr. Qed.
  Lemma ARM14_ok : U_A14_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM14_U.ARM14_U; ctr. Qed.
  Lemma ARM15_ok : U_A15_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM15_U.ARM15_U; ctr. Qed.
  Lemma ARM16_ok : U_A16_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM16_U.ARM16_U; ctr. Qed.
  Lemma ARM17_ok : U_A17_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM17_U.ARM17_U; ctr. Qed.
  Lemma ARM18_ok : U_A18_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM18_U.ARM18_U; ctr. Qed.
  Lemma ARM19_ok : U_A19_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM19_U.ARM19_U; ctr. Qed.
  Lemma ARM20_ok : U_A20_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM20_U.ARM20_U; ctr. Qed.
  Lemma ARM21_ok : U_A21_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM21_U.ARM21_U; ctr. Qed.
  Lemma ARM22_ok : U_A22_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM22_U.ARM22_U; ctr. Qed.
  Lemma ARM23_ok : U_A23_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM23_U.ARM23_U; ctr. Qed.
  Lemma ARM24_ok : U_A24_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM24_U.ARM24_U; ctr. Qed.
  Lemma ARM26_ok : U_A26_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM26_U.ARM26_U; ctr. Qed.
  Lemma ARM27_ok : U_A27_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply ARM27_U.ARM27_U; ctr. Qed.

  Lemma ARMS_U : forall k, (k < 28)%N -> AST k.
  Proof.
    intros k Hk.
    destruct (N.eq_dec k 0%N) as [->|N00]; [exact ARM00_ok|].
    destruct (N.eq_dec k 1%N) as [->|N01]; [exact ARM01_ok|].
    destruct (N.eq_dec k 2%N) as [->|N02]; [exact ARM02_ok|].
    destruct (N.eq_dec k 3%N) as [->|N03]; [exact ARM03_ok|].
    destruct (N.eq_dec k 4%N) as [->|N04]; [exact ARM04_ok|].
    destruct (N.eq_dec k 5%N) as [->|N05]; [exact ARM05_ok|].
    destruct (N.eq_dec k 6%N) as [->|N06]; [exact ARM06_ok|].
    destruct (N.eq_dec k 7%N) as [->|N07]; [exact ARM07_ok|].
    destruct (N.eq_dec k 8%N) as [->|N08]; [exact ARM08_ok|].
    destruct (N.eq_dec k 9%N) as [->|N09]; [exact ARM09_ok|].
    destruct (N.eq_dec k 10%N) as [->|N10]; [exact ARM10_ok|].
    destruct (N.eq_dec k 11%N) as [->|N11]; [exact ARM11_ok|].
    destruct (N.eq_dec k 12%N) as [->|N12]; [exact ARM12_ok|].
    destruct (N.eq_dec k 13%N) as [->|N13]; [exact ARM13_ok|].
    destruct (N.eq_dec k 14%N) as [->|N14]; [exact ARM14_ok|].
    destruct (N.eq_dec k 15%N) as [->|N15]; [exact ARM15_ok|].
    destruct (N.eq_dec k 16%N) as [->|N16]; [exact ARM16_ok|].
    destruct (N.eq_dec k 17%N) as [->|N17]; [exact ARM17_ok|].
    destruct (N.eq_dec k 18%N) as [->|N18]; [exact ARM18_ok|].
    destruct (N.eq_dec k 19%N) as [->|N19]; [exact ARM19_ok|].
    destruct (N.eq_dec k 20%N) as [->|N20]; [exact ARM20_ok|].
    destruct (N.eq_dec k 21%N) as [->|N21]; [exact ARM21_ok|].
    destruct (N.eq_dec k 22%N) as [->|N22]; [exact ARM22_ok|].
    destruct (N.eq_dec k 23%N) as [->|N23]; [exact ARM23_ok|].
    destruct (N.eq_dec k 24%N) as [->|N24]; [exact ARM24_ok|].
    destruct (N.eq_dec k 25%N) as [->|N25]; [exact ARM25_ok|].
    destruct (N.eq_dec k 26%N) as [->|N26]; [exact ARM26_ok|].
    destruct (N.eq_dec k 27%N) as [->|N27]; [exact ARM27_ok|].
    exfalso; lia.
  Qed.

  (** AMP at the instance: DU LibRepP.arm_machP_of *)
  Lemma AMP_ok : arm_machP z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof.
    eapply arm_machP_of.
    all: first [ lawtac | exact (fun k Hk _ => ARMS_U k Hk) | exact KILLD_ok | exact KILLI_ok | exact SER_DEF_ok | exact SER_INF_ok
               | exact SER_RAW_ok | exact SER_ZBUF_ok | exact NOWIN13_ok ].
  Qed.

  (** the V rows and row U_S02_R at the instance *)
  Ltac leafV := lazymatch goal with |- @arm_machP _ _ _ _ _ _ _ _ => exact AMP_ok | _ => leafU end.
  Lemma HSNAP_ok : V_snap_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply U_V1_HEAD_proof.V_snap_proof. all: leafV. Qed.
  Lemma HCHK_ok : forall sub, 1 <= sub <= 7 -> V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP sub.
  Proof.
    intros sub Hs.
    assert (V1 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 1).
    { eapply U_V2_SUB0_proof.V_digest_proof. all: leafV. }
    assert (V25 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 2 /\
                  V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 5).
    { eapply U_V4_SUB14_proof.U_V4_SUB14_proof. all: leafV. }
    assert (V34 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 3 /\
                  V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 4).
    { eapply U_V3_SUB23_proof.U_V3_SUB23_proof. all: leafV. }
    assert (V6 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 6).
    { eapply U_V5_SUB5_proof.V_obj_proof. all: leafV. }
    assert (V7 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 7).
    { eapply U_V6_SUB6_proof.V_alloc_proof. all: leafV. }
    destruct V25 as [V2 V5]. destruct V34 as [V3 V4].
    destruct (Z.eq_dec sub 1) as [->|]; [exact V1|].
    destruct (Z.eq_dec sub 2) as [->|]; [exact V2|].
    destruct (Z.eq_dec sub 3) as [->|]; [exact V3|].
    destruct (Z.eq_dec sub 4) as [->|]; [exact V4|].
    destruct (Z.eq_dec sub 5) as [->|]; [exact V5|].
    destruct (Z.eq_dec sub 6) as [->|]; [exact V6|].
    destruct (Z.eq_dec sub 7) as [->|]; [exact V7|].
    exfalso; lia.
  Qed.
  Lemma FRR_ok : frag_R_stmtP z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI hpP.
  Proof. eapply U_S02_R_proof.frag_R_proof. all: first [ exact (ll_hp_none _ _ LAWS_U) | leafU ]. Qed.

  (** THE TOP of stage 1 (UBSan): target_run at the concrete instance; leaves = the open arm rows (edition 4) *)
  Theorem target_run_instU1 : ptarget_run_stmtx (runDP z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI).
  Proof.
    ltac2:(KReplay.run1z (kr_t_U_C_inst1 ()) [] "##%Bg00;Ep,2rcg00<bg00>2g00?Bg001Qg00@_g00B8g00CPg00Dkg00FHg00Geg00IBg00J_g00L<g00MYg00O6g00PSg00R0g00SMg00Tjg00VGg00Wdg00YAg00Z^g00\;g00]Xg00_5g00`Rg00aog00cLg00dig00fFg00gcg00i@g00j]g00l:g00mWg00o2g010NOWo").
Qed.
End InstU1.
