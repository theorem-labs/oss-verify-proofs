(*                       (api r2          PLAIN, lps         ): P_C_COMPOSE layer I, STAGE 1 (plain).
   Layer I stage 0 (P_C_inst.target_run_instP,            80344d10) at THE concrete instance:
     zstepD := z_stepD_allP, zkill_def := zkillD_defP, zkill_inf := zkillD_infP (ZArmsModel's ZSTEP / ZKD / ZKI),
     zser_def := ZArmsModel.ZSD, zser_inf := ZArmsModel.ZSI,
     librep := LibRepP.librepP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp, hp := LibRepP.hpP
   (                                    ). Discharged here from published proofs:
     - librepP's ten Section laws: ZdLawsP / ZiLawsP / ZtRepLawsP (     ), so LAWS_I : lib_lawsP at the instance;
     - arms 0, 25, 27 by       's closed ArmI leaves (edition 2; ARM00_P         , ARM25_P         , ARM27_P         ),
       arm 26 (row P_A26) here with every Section hypothesis of its own;
     - AMP by LibRepP.arm_machP_of: kills KILL_DEF_r2 / KILL_INF_r2 (sites,      ), byte serializers P_serrawT,
       nowin13 LibRepNoWin13; the arms k <> 27 from the arm lemmas or the open arm leaves;
     - HCHK (rows P_V2 .. P_V6) and HSNAP (row P_V1); MALLOC (RF_malloc_spec).
   Leaves still open (Section hypotheses): ARM<k>_I for every arm row not discharged here. Target path      
   AgentSubmission/D17b/DP/Tr2/Pf/P_C_inst1.v; AgentSubmission roots only.
              edition 3 (          , SUPERSEDES         ): SER_INF_I and SER_DEF_I are gone.
     - K_INF: SER_INF_ok =          's P_serinf.ser_inf_P (        ) at the instance; its inflate record ZI from G10's
       placed texts ZiInit2P.init2_P_ok (70267999), ZiApiP.prime_P, ZiGetDictP.getdict_P (        ), ZiMarkP.mark_P.
     - K_DEF: SER_DEF_ok =          's P_serdef.ser_def_P (        ) at the instance; its zlib deflate records stay open as
       the NEW leaves ZD_I : zd_libDP and ZD2_I : zd_lib2DP (= ZContractsP r3's open fields zd_libDP_ok_h / zd_lib3DP_ok_h;
       G08                ZdLibDP          published, not placed; ZdLib3DPok not published).
     ZSD / ZSI are the serializers' streams by delta (ZArmsModel l.42-43).
              edition 5 (          , SUPERSEDES         ): arms 5, 6, 7 (       ArmI ARM05_P         , ARM06_P         ,
     ARM07_P fa7d822e, over ArmI/SitesP d85c0397) and arms 11, 12, 13 (         ArmI ARM11_P d4f992e0, ARM12_P 25d6ef40,
     ARM13_P 353c2825) are closed by their leaves.
              edition 6 (          , SUPERSEDES         ): + arms 3, 9 (         ARM03_P         , ARM09_P         ) and 8, 10
     (       ARM08_P 6d2ce2ac, ARM10_P f0ae2edb, over ArmI/SitesP2 c4e290e5). The leaves take the contract fields (ZD, ZD2,
     ZD_INIT2, ZD_COPY) as Section hypotheses: ctr gives them from ZD_I / ZD2_I.
              edition 7 (          , SUPERSEDES         ): + arms 1, 2, 4 (         ARM01_P         , ARM02_P         ,
     ARM04_P         ). Arms 1 and 2 take the compress / uncompress record: NEW open leaf ZC_I (zc_libDP).
              edition 8 (          , SUPERSEDES         ): ZD_I / ZD2_I / ZC_I are CLOSED (renamed ZD_ok / ZD2_ok / ZC_ok) by the
     G08 / G10 texts       builds since round l0bm (ZdLibDP, ZdLib3DPok + rows, ZdC1P + rows, ZcLibDP), with the proof lines of
     ZContractsP r5a 5963a891 (l.250-262, l.352-364).
              edition 9 (          , SUPERSEDES         ): + arms 18, 20, 24 (           ARM18_P         , ARM20_P         ,
     ARM24_P 711c733b, over ArmI/SitesP3 b0d5871b). Their contracts: ZI_INIT2 (from ZI_ok), inflate() (G10 ZiInflCloseP), the
     inflateBack site record (ZContractsP r4 ZIB_site), and the NEW open leaf ZI_GH_I (inflateGetHeader, full form).
              edition 10 (          , SUPERSEDES         ): + arms 14, 15, 16, 17, 19, 21, 22, 23 (          ARM14_P         ,
     ARM15_P b09dc145, ARM16_P 912cae2e, ARM17_P f676e095, ARM19_P d8800983, ARM21_P 2170b780, ARM22_P dd398c86, ARM23_P ad57009a,
     over its ArmI site texts); arm 22's inflateSync from G10 ZiSyncP. NO ARM LEAF IS LEFT; the only open leaf is ZI_GH_I.
              edition 11 (          , SUPERSEDES         ): ZI_GH_I is CLOSED (ZI_GH_ok) by ZContractsP r5c         's ZI_GH_P
     (      l0bu). THE PLAIN TOP HAS NO LEAF LEFT. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_ifaceX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRep DriverD DriverDFacts ArmSpec ProgD DslPrimDFacts DslRunDFacts SpinePure SpineTall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_C_inst.
(* the instance *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel BudConc BlkConc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP ZtRepLawsP LibRepNoWin13 P_serrawT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_malloc_spec RF_free_spec.
(* edition 3: the K_DEF / K_INF serializers and the contract records they take *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP ZdStmt2DP ZiStmtDP P_serdef P_serinf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInit2P ZiApiP ZiGetDictP ZiMarkP.
(* edition 8: the deflate records ZD / ZD2 and the compress record ZC (G08 / G10 texts, built in       since l0bm) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLibDP ZdLib3DPok ZdPblSmallP ZdParamsP ZdC1P ZdRdiProjP ZdRdiBsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiPostU ZdRdiSdU ZdDeqCopy14U ZdRdiCopy14U ZdHzPswU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcLibDP ZcRep0P ZcStmtDP.
(* edition 9: the inflate contracts arms 18 / 20 / 24 take *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmt2DP ZtHrepP ZContractsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflCloseP.
(* edition 10: inflateSync (arm 22) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zib_libDP_r2.
(* edition 7: the compress / uncompress record arms 1 / 2 take *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zc_libDP_r2.
(* site statements (for the head dispatch) and their proofs *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zlibVersion_seg_r2 zlibCompileFlags_seg_r2 compressBound_seg_r2
  strlen_spec_r2 note_siteG_r2 report_siteGP_r2 acct_tailK_r2 note_siteP_r2 ser_siteP_r2 anote_siteL_r2 P_dsl_hclear_seg_r2
  KILL_DEF_r2 KILL_INF_r2 stage_siteP_stmt_r2 CkCallDP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zlibVersion_seg_r2_proof zlibCompileFlags_seg_r2_proof
  compressBound_seg_r2_proof strlen_spec_r2_proof note_siteG_r2_proof report_siteGP_r2_proof acct_tailK_r2_proof
  note_siteP_r2_proof ser_siteP_r2_proof anote_siteL_r2_proof P_dsl_hclear_seg_r2_proof KILL_DEF_r2_proof KILL_INF_r2_proof
  stage_siteP_stmt_r2_proof CkCallDP_r2_proof towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.Ops Require Op0_r2_keep Op0_r2 Op10_r2 Op13_r2 Op15_r2 Op21_r2 Op22_r2 Op_bridge_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkLibP.
(* the rows *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_A26_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.ArmI Require ARM00_P ARM25_P ARM27_P ARM05_P ARM06_P ARM07_P ARM11_P ARM12_P ARM13_P ARM03_P ARM08_P ARM09_P ARM10_P ARM01_P ARM02_P ARM04_P ARM18_P ARM20_P ARM24_P ARM14_P ARM15_P ARM16_P ARM17_P ARM19_P ARM21_P ARM22_P ARM23_P.   (* the ArmI leaves (editions 2 and 5) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require P_V1_HEAD_proof P_V3_SUB23_proof P_V6_SUB6_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require P_V2_SUB0_proof P_V4_SUB14_proof P_V5_SUB5_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P_C_inst1 () := KReplay.lz_vm "##WmK=9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP3Tr22Pf9P_C_inst18ZiStmtDP8zi_libDP01C;!t4b2Zi6ZiRepP8srep_inf!szg8ZiInit2P:init2_P_okC!v0t>RF_malloc_spec<r!s3-!t<u<RF_free!t,$@r!s1+_proof!wPjApiP7prime_P!syg:ZiGetDictP9getdict!t#i7ZiMarkP6mark_PC<!w5i8!w5'@target_run!s6$PC:!t0_7DslSpec:ZArmsModel3ZSD!s{wI!v}fd6Zd!}K,def!{5u6ZtRepP4trep!t+|3tf!t'v5I!t1$AM!#3]x!t,%8ARM00!t/~!t/$1!t/~!t/$2!t/~!t/$3!t/~!t/$4!t/~!t/$5!t/~!t/$6!t/~!t/$7!t/~!t/$8!t/~!t/$9!t/~8ARM1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$1!~$~!~$$2!~$~!~$$2!~$~!~$$2!~$~!~$$2!~$~!~$$2!~$~!~$$2!~$~!~$$2!~$~!~$$2!~$~17HCHK!u7~8HSNAP_ok".
(* edition 3: the serializer Requires load more libraries (ZiInit2P loads DU Zi texts), and a later-loaded library with the
   same short name takes over a partly qualified name. These aliases pin the short names this file uses to the r2 texts. *)
Module ZtRepP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.
Module ZtRepLawsP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.
Module LibRepNoWin13 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.LibRepNoWin13.
Module RF_malloc_spec := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.
Module RF_free_spec := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.
Module ZdStmtDP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.
Module ZdStmt2DP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.
Module ZiStmtDP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section Inst1.
  Context {rc : runConstT}.
  #[local] Abbreviation ZSD := ZArmsModel.ZSD.
  #[local] Abbreviation ZSI := ZArmsModel.ZSI.
  #[local] Abbreviation LRI := (librepP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp).
  #[local] Abbreviation AST := (@arm_stmtPxB rc z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP).

  Ltac ghead t := lazymatch t with ?f _ => ghead f | _ => t end.
  (** librepP's Section laws at the instance (                    rows 8-26) *)
  Ltac lawtac :=
    first [ exact ZdLawsP.srep_def_frame_ok | exact ZdLawsP.srep_def_map_ok
          | exact ZiLawsP.srep_inf_frame_ok | exact ZiLawsP.srep_inf_map_ok
          | exact ZtRepLawsP.trep_frame_ok | exact ZtRepLawsP.trep_fp_ok | exact ZtRepLawsP.trep_arena_ok
          | exact ZtRepLawsP.trep_cells_ok | exact ZtRepLawsP.trep_begin_ok | exact ZtRepLawsP.trep_t_ok ].

  Lemma LAWS_I : lib_lawsP LRI hpP.
  Proof. eapply lib_lawsP_ok; lawtac. Qed.

  (** a library law in its expanded (forall) form, or a Section law *)
  Ltac lawtacF :=
    first [ lawtac
          | exact (ll_frame _ _ LAWS_I) | exact (ll_frame_s _ _ LAWS_I) | exact (ll_vm _ _ LAWS_I) | exact (ll_clear _ _ LAWS_I)
          | exact (ll_arena _ _ LAWS_I) | exact (ll_begin _ _ LAWS_I) | exact (ll_empty _ _ LAWS_I) | exact (ll_statics _ _ LAWS_I)
          | exact (ll_fa_ready _ _ LAWS_I) | exact (ll_bytes _ _ LAWS_I) | exact (ll_kinds _ _ LAWS_I)
          | exact (ll_hp_none _ _ LAWS_I) | exact (ll_hp_some _ _ LAWS_I) | exact (ll_hp_nz _ _ LAWS_I)
          | exact (ll_zstrm _ _ LAWS_I) ].

  (** Z<k> : zstepD k = <op>. The r2 op copies of Sites/Ops (a second constant with the same body) go through
      Op_bridge_r2's Z<k>_inst_r2: a reflexivity across the two constants costs seconds (   ). ZArmsGen's ops by reflexivity. *)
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

  (** one hypothesis of a row or site proof at the instance, by the head of its statement *)
  Ltac leafI :=
    lazymatch goal with
    | |- ?G =>
      let h := ghead G in
      lazymatch h with
      | @note_siteG_r2.LR_FRAME_law => exact (ll_frame _ _ LAWS_I)
      | @note_siteG_r2.LR_VM_law => exact (ll_vm _ _ LAWS_I)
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
      | @note_siteG_r2.note_siteG_r2_stmt => exact note_siteG_r2_proof.note_siteG_r2_proof
      | @report_siteGP_r2.report_siteGP_r2_stmt => exact report_siteGP_r2_proof.report_siteGP_r2_proof
      | @acct_tailK_r2.tail_rc0_s3_r2_stmt => exact acct_tailK_r2_proof.tail_rc0_s3_r2
      | @acct_tailK_r2.tail_rc2_r2_stmt => exact acct_tailK_r2_proof.tail_rc2_r2
      | @acct_tailK_r2.og_t26c0_r2_stmt => exact acct_tailK_r2_proof.og_t26c0_r2
      | @acct_tailK_r2.acct_from_tailK_r2_stmt => exact (acct_tailK_r2_proof.acct_from_tailK_r2 _ _)
      | @note_siteP_r2.note_siteP_r2_stmt => exact note_siteP_r2_proof.note_siteP_r2_proof
      | @ser_siteP_r2.ser_siteP_r2_stmt => exact ser_siteP_r2_proof.ser_siteP_r2_proof
      | @anote_siteL_r2.anote_siteL_r2_stmt => exact anote_siteL_r2_proof.anote_siteL_r2_proof
      | @P_dsl_hclear_seg_r2.P_dsl_hclear_seg_r2_stmt => exact P_dsl_hclear_seg_r2_proof.P_dsl_hclear_seg_r2_proof
      | @KILL_DEF_r2.KILL_DEF_r2_stmt => eapply KILL_DEF_r2_proof.KILL_DEF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]
      | @KILL_INF_r2.KILL_INF_r2_stmt => eapply KILL_INF_r2_proof.KILL_INF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]
      | @stage_siteP_stmt_r2.stage_siteP_stmt => eapply stage_siteP_stmt_r2_proof.stage_siteP_stmt_r2_proof; lawtacF
      | @CkCallDP_r2.ck_callDP_r2 => eapply CkCallDP_r2_proof.CkCallDP_r2_proof; exact (fun fx => @CkLibP.ck_libP fx)
      | @rfree_stmt => exact RF_free_spec.rfree_spec_proof
      | @rmalloc_stmt => exact RF_malloc_spec.rmalloc_spec
      | _ => lawtacF
      end
    end.

  (** rows P_A00, P_A25, P_A27:       's closed leaves (ArmI,                 ; edition 2 takes them by md5);
      row P_A26: mine (closed here, reported in                  ) *)
  Lemma ARM00_ok : AST 0%N.
  Proof. exact (ARM00_P.ARM00_P ZSD ZSI). Qed.
  Lemma ARM25_ok : AST 25%N.
  Proof. exact (ARM25_P.ARM25_P ZSD ZSI). Qed.
  Lemma ARM27_ok : AST 27%N.
  Proof. exact (ARM27_P.ARM27_P ZSD ZSI). Qed.
  Lemma ARM26_ok : AST 26%N.
  Proof. eapply (P_A26_proof.P_A26_proof z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP). all: leafI. Qed.

  (** the destructors and the byte serializers at the instance *)
  Lemma KILLD_ok : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtP LRI hpP P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Proof. eapply KILL_DEF_r2_proof.KILL_DEF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]. Qed.
  Lemma KILLI_ok : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtP LRI hpP P_INFLATE_END (zkillD_infP z st) pv F i d.
  Proof. eapply KILL_INF_r2_proof.KILL_INF_r2_proof; first [ lawtac | exact RF_free_spec.rfree_spec_proof ]. Qed.
  Lemma SER_RAW_ok : @ser_stmtP rc LRI hpP K_RAW ser_bytes_streamf.
  Proof. eapply P_serrawT.ser_raw_P; lawtacF. Qed.
  Lemma SER_ZBUF_ok : @ser_stmtP rc LRI hpP K_ZBUF ser_bytes_streamf.
  Proof. eapply P_serrawT.ser_zbuf_P; lawtacF. Qed.
  Lemma NOWIN13_ok : forall m d ps LA LBL i z ds, LRI m d ps LA LBL -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      dslp_win13 ds = false.
  Proof. exact (LibRepNoWin13.lr_ser_nowin13_Pc _ _ _). Qed.

  (** edition 8: the zlib deflate records at the concrete representations, CLOSED by G08's texts (      l0bm); the proof
      lines are ZContractsP r5a          l.250-262 (ZD_P, and ZD2_P's published form) with full module paths *)
  Lemma ZD_ok : @ZdStmtDP.zd_libDP rc ZdRepP.srep_def ZtRepP.trep.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLibDP.zd_libDP_ok rc). Qed.
  Lemma ZD2_ok : @ZdStmt2DP.zd_lib2DP rc ZdRepP.srep_def ZtRepP.trep.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLib3DPok.zd_lib3DP_ok rc);
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdPblSmallP.pbl_small0_P
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdPblSmallP.pbl_smallG_P
            | exact (conj OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
                     (conj OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiPostU.rdi_sethdr
                     (conj OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
                     (conj OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdParamsP.gsn_okP
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiSdU.rdi_setdict
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdHzPswU.rdi_params_switch14 ].
  Qed.

  (** the K_INF serializer (edition 3):          's P_serinf at the instance *)
  Lemma ZI_ok : @ZiStmtDP.zi_libDP rc ZiRepP.srep_inf.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_C_inst1 ()) [] "##$%g0000p,2rcg001Vg002j!s5'4B!s0$O1g006!sK%O1O3g007`!s@,93!s2,:L!sL'6o").
Qed.
  Lemma SER_INF_ok : @ser_stmtP rc LRI hpP K_INF (ser_inf_streamf ZSI).
  Proof.
    eapply (P_serinf.ser_inf_P ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp).
    all: first [ lawtac | exact ZiLawsP.srep_inf_zs_ok | exact ZI_ok ].
  Qed.

  (** the K_DEF serializer (edition 3):          's P_serdef at the instance, over ZD_ok / ZD2_ok *)
  Lemma SREP_LAWS_ok : P_serdef.srep_lawsP ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp.
  Proof.
    exact (conj ZdLawsP.srep_def_frame_ok (conj ZiLawsP.srep_inf_frame_ok (conj ZdLawsP.srep_def_map_ok
          (conj ZiLawsP.srep_inf_map_ok (conj ZtRepLawsP.trep_frame_ok ZtRepLawsP.trep_fp_ok))))).
  Qed.
  Lemma SER_DEF_ok : @ser_stmtP rc LRI hpP K_DEF (ser_def_streamf ZSD).
  Proof.
    exact (P_serdef.ser_def_P ZdRepP.srep_def ZiRepP.srep_inf ZtRepP.trep ZtRepP.tfp SREP_LAWS_ok ZdLawsP.srep_def_zs_ok
             LibRepNoWin13.srep_def_rdi_P ZD_ok ZD2_ok).
  Qed.

  (** edition 5: the contract fields the ArmI leaves take as Section hypotheses (from ZD_ok / ZD2_ok; ZContractsP's form) *)
  Lemma ZD_INIT2_ok : ZdStmtDP.deflateInit2_stmtP ZdRepP.srep_def.
  Proof. destruct ZD_ok as [I2 _ _]. exact I2. Qed.
  Lemma ZD_COPY_ok : ZdStmt2DP.deflateCopy_stmtP ZdRepP.srep_def.
  Proof. destruct ZD2_ok as [_ _ _ _ _ _ _ _ _ C]. exact C. Qed.
  (** edition 8: the compress / uncompress record (arms 1, 2), CLOSED: G10's ZcLibDP.zc_libDP_of at its one premise, deflate
      at the zc hooks (G08 ZdC1P.c1p_ok + rows); the proof lines are ZContractsP r5a l.352-364 (ZC_DEF_P published form, ZC_P) *)
  Lemma ZC_DEF_ok : @ZdStmt2DP.deflate_stmtP rc
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).
  Proof.
    eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdC1P.c1p_ok rc);
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdPblSmallP.pbl_small0_ZcP
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRdiProjP.mi0_zcP
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRdiBsP.bslibv0_zcP ].
  Qed.
  Lemma ZC_ok : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zc_libDP_r2.zc_libDP rc.
  Proof.
    destruct (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcLibDP.zc_libDP_of rc ZC_DEF_ok) as [c2 u2 c u].
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zc_libDP_r2.mkZcLibDP rc c2 u2 c u).
  Qed.
  (** edition 9: the inflate contract fields arms 18 / 20 / 24 take. inflate() = G10 ZiInflCloseP (     ); the inflateBack
      site record = ZContractsP r4's ZIB_site (     , MALLOC / FREE only). inflateGetHeader in the full form is OPEN as the
      leaf ZI_GH_I (ZContractsP has only the weaker ZI_GH_P2;           bridges it next,              ) *)
  Lemma ZI_INIT2_ok : ZiStmtDP.inflateInit2_stmtP ZiRepP.srep_inf.
  Proof. destruct ZI_ok as [I2 _ _ _]. exact I2. Qed.
  Lemma ZI_INFL_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflate_stmtP ZiRepP.srep_inf
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hrep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hfp.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiInflCloseP.inflate_stmtP_ok rc). Qed.
  Lemma ZIB_site_ok : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt rc.
  Proof. eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.ZIB_site rc); leafI. Qed.
  (* edition 10: inflateSync = G10 ZiSyncP.zi_sync_P_ok at FREE (ZContractsP r4 ZI_SYNC_P's line) *)
  Lemma ZI_SYNC_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateSync_stmtP ZiRepP.srep_inf.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncP.zi_sync_P_ok rc RF_free_spec.rfree_spec_proof). Qed.
  (* edition 11: inflateGetHeader in the full form, CLOSED by ZContractsP r5c         's ZI_GH_P (      l0bu) *)
  Lemma ZI_GH_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateGetHeader_stmtP ZiRepP.srep_inf
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hrep OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hfp.
  Proof. eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZContractsP.ZI_GH_P rc); leafI. Qed.
  Ltac ctr := first [ exact ZD_ok | exact ZD2_ok | exact ZD_INIT2_ok | exact ZD_COPY_ok | exact ZI_ok | exact ZC_ok
                    | exact ZI_INIT2_ok | exact ZI_INFL_ok | exact ZIB_site_ok | exact ZI_GH_ok | exact ZI_SYNC_ok ].

  (** the leaves still open *)
  Lemma ARM01_ok : AST 1%N.
  Proof. eapply ARM01_P.ARM01_P; ctr. Qed.
  Lemma ARM02_ok : AST 2%N.
  Proof. eapply ARM02_P.ARM02_P; ctr. Qed.
  Lemma ARM03_ok : AST 3%N.
  Proof. eapply ARM03_P.ARM03_P; ctr. Qed.
  Lemma ARM04_ok : AST 4%N.
  Proof. eapply ARM04_P.ARM04_P; ctr. Qed.
  Lemma ARM05_ok : AST 5%N.
  Proof. eapply ARM05_P.ARM05_P; ctr. Qed.
  Lemma ARM06_ok : AST 6%N.
  Proof. eapply ARM06_P.ARM06_P; ctr. Qed.
  Lemma ARM07_ok : AST 7%N.
  Proof. eapply ARM07_P.ARM07_P; ctr. Qed.
  Lemma ARM08_ok : AST 8%N.
  Proof. eapply ARM08_P.ARM08_P; ctr. Qed.
  Lemma ARM09_ok : AST 9%N.
  Proof. eapply ARM09_P.ARM09_P; ctr. Qed.
  Lemma ARM10_ok : AST 10%N.
  Proof. eapply ARM10_P.ARM10_P; ctr. Qed.
  Lemma ARM11_ok : AST 11%N.
  Proof. eapply ARM11_P.ARM11_P; ctr. Qed.
  Lemma ARM12_ok : AST 12%N.
  Proof. eapply ARM12_P.ARM12_P; ctr. Qed.
  Lemma ARM13_ok : AST 13%N.
  Proof. eapply ARM13_P.ARM13_P; ctr. Qed.
  Lemma ARM14_ok : AST 14%N.
  Proof. eapply ARM14_P.ARM14_P; ctr. Qed.
  Lemma ARM15_ok : AST 15%N.
  Proof. eapply ARM15_P.ARM15_P; ctr. Qed.
  Lemma ARM16_ok : AST 16%N.
  Proof. eapply ARM16_P.ARM16_P; ctr. Qed.
  Lemma ARM17_ok : AST 17%N.
  Proof. eapply ARM17_P.ARM17_P; ctr. Qed.
  Lemma ARM18_ok : AST 18%N.
  Proof. eapply ARM18_P.ARM18_P; ctr. Qed.
  Lemma ARM19_ok : AST 19%N.
  Proof. eapply ARM19_P.ARM19_P; ctr. Qed.
  Lemma ARM20_ok : AST 20%N.
  Proof. eapply ARM20_P.ARM20_P; ctr. Qed.
  Lemma ARM21_ok : AST 21%N.
  Proof. eapply ARM21_P.ARM21_P; ctr. Qed.
  Lemma ARM22_ok : AST 22%N.
  Proof. eapply ARM22_P.ARM22_P; ctr. Qed.
  Lemma ARM23_ok : AST 23%N.
  Proof. eapply ARM23_P.ARM23_P; ctr. Qed.
  Lemma ARM24_ok : AST 24%N.
  Proof. eapply ARM24_P.ARM24_P; ctr. Qed.

  Lemma ARMS_I : forall k, (k < 28)%N -> AST k.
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

  (** AMP at the instance: LibRepP.arm_machP_of *)
  Lemma AMP_ok : arm_machP z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof.
    eapply arm_machP_of.
    all: first [ lawtac | exact (fun k Hk _ => ARMS_I k Hk) | exact KILLD_ok | exact KILLI_ok | exact SER_DEF_ok | exact SER_INF_ok
               | exact SER_RAW_ok | exact SER_ZBUF_ok | exact NOWIN13_ok ].
  Qed.

  (** the V rows at the instance *)
  Ltac leafV := lazymatch goal with |- @arm_machP _ _ _ _ _ _ _ _ => exact AMP_ok | _ => leafI end.
  Lemma HSNAP_ok : V_snap_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP.
  Proof. eapply P_V1_HEAD_proof.V_snap_proof. all: leafV. Qed.
  Lemma HCHK_ok : forall sub, 1 <= sub <= 7 -> V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP sub.
  Proof.
    intros sub Hs.
    assert (V1 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 1).
    { eapply P_V2_SUB0_proof.V_digest_proof. all: leafV. }
    assert (V25 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 2 /\
                  V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 5).
    { eapply P_V4_SUB14_proof.P_V4_SUB14_proof. all: leafV. }
    assert (V3 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 3).
    { eapply P_V3_SUB23_proof.V_last_proof. all: leafV. }
    assert (V4 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 4).
    { eapply P_V3_SUB23_proof.V_live_proof. all: leafV. }
    assert (V6 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 6).
    { eapply P_V5_SUB5_proof.V_obj_proof. all: leafV. }
    assert (V7 : V_check_stmt z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI LRI hpP 7).
    { eapply P_V6_SUB6_proof.V_alloc_proof. all: leafV. }
    destruct V25 as [V2 V5].
    destruct (Z.eq_dec sub 1) as [->|]; [exact V1|].
    destruct (Z.eq_dec sub 2) as [->|]; [exact V2|].
    destruct (Z.eq_dec sub 3) as [->|]; [exact V3|].
    destruct (Z.eq_dec sub 4) as [->|]; [exact V4|].
    destruct (Z.eq_dec sub 5) as [->|]; [exact V5|].
    destruct (Z.eq_dec sub 6) as [->|]; [exact V6|].
    destruct (Z.eq_dec sub 7) as [->|]; [exact V7|].
    exfalso; lia.
  Qed.

  (** THE TOP of stage 1: target_run at the concrete instance; leaves = the open arm rows and ZD_ok / ZD2_ok (edition 3) *)
  Theorem target_run_instP1 : ptarget_run_stmtx (runDP z_stepD_allP zkillD_defP zkillD_infP ZSD ZSI).
  Proof.
    ltac2:(KReplay.run1z (kr_t_P_C_inst1 ()) [] "##%Ig00;_p,2rcg00=Ag00>Vg00?kg001Vg00A?g00B]g00D:g00EYg00G:g00H[g00J<g00K]g00M>g00N_g00P@g00Qag00SBg00Tcg00VDg00Weg00YFg00Zgg00\Hg00]ig00_Jg00`kg00bLg00cmg00eNg00fog00hPg00j1g00kRg00m3g00nTg0105g011Ug004B!u9$O1OWo").
Qed.
End Inst1.
