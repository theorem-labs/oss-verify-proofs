(*                      (claim            ; I1 of the r2 A instance layer): EDITION 2 of D17b/DUA/Tr2/Sp/ASpMachTac.v,
   SUPERSEDES edition 1                                   PROVISIONAL (    , a library text). TACTICS ONLY: no statement, no fact.
   - Against edition 1: the rules whose inputs        round      PLACED are BACK, word for word as the r2 port draft has them
     (deflate_hkGA by Zd/ZdDeflW4TopGA, deflate_run6agF by D6A/DeflInstWA, av0_paI by Zd/ZdParamsAv0I), with their Requires.
   - Still CUT (inputs not placed): the Requires of              ,               ,            ,              and             
     (named only by the TAB_STMT rule, whose proof IbTabsA is not placed), and the 5 rules naming them (inflate_stmtA,
     inflateBack_stmtA, TAB_STMT, AMEMCPY_I, ITF_I). The arms that need them take premise stubs (ASpMachI4c).
   - Edition 1's r2 name fixes stand (ZiPureStmtA's four dropped statements and A_irwStmt.inflateResetKeep_stmtA: rules
     dropped; AsanW/AMallocTailI Required).      gszJ / inclJ / arithJ #[local]; no `::=`; discJ the one exported tactic.
   The draft's headers follow. *)
(*                      (claim            ; api r2         , ASan pin         , lps         ): DRAFT of
   D17b/DUA/Tr2/Sp/ASpMachTac.v = THE r2 PORT of         D17b/DUA/Sp/ASpMachTac.v (410 lines, replay count 0).
                  LIT x5, LAYOUT x2, UNMAPPED x1;               167 import lines, 113 qualified names. BY HAND (   ): the two
   aci-row pairs of the pv_bytes / pv_shad alternatives -> r2's drv_img_ranges rows by AddrA name (stack_chk_guard .. +8,
   img_lo .. seg1_lo + 0x1000, ofl_lock .. stdin buf + 0x38); the relabel's LIT names there (__abort_lock, ReInitialize+0x170)
   were 11-15 value coincidences, and the stdin buffer end was UNMAPPED. Paths repath misses: D17b.DslSpec BudConcA /
   BlkConcA -> D17b/DUA/Tr2 (               ). The cut instance theorems FrameShA.frame_hb_AI_of / frame_geo_AI_of and
   FrameFlagA.fake_flag_AI_of -> their     copies in AsanLawsAI (one home,    ). Waits on AInstanceF and discJ's inputs.
   DROPPED (                    ;                           row dsl_resetkeep_guarded,          ; R4: the r2 op):        
   l.234-235's dispatch line for A13_rkgS.rkg_stmtA (by A13_rkgA.rkg_stmtA_ok) and the Requires of A13_rkgS / A13_rkgA. r2's
   AddrA has no dsl_resetkeep_guarded and r2's arm 13 calls deflateReset directly, so neither text is ported (UnregA's Require
   stays). The older headers below describe the 11-15 text. *)
(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the 2 hunks of the staged form-A edition                              carried by tool onto the Orig text         ; names re-pathed in the new lines: 2 *)
(*                   (G2 ORIG_S, the ASan instance list at the no-patch image): AN EDITION s8-r0 OVER seat P's
   Orig twin                                                           (its stage r7; that text is the round's
            + one Require + one alternative, never compiled). ONE TEXT, NOT TWO (            's word): this is that
   text with what the no-patch image does not have CUT, so that it compiles there:
   - the Requires of the patched arms' tops (A_infoA, A_defnewA, A4A, A7_getdictA, A8A, A9_dprimeA, A11_queryA,
     A_defcopyA, A_infnewA, A_resetA, A_setdictA, A_hdrA, A19_iprimeA, A_ipushA, A21A, A22A, A_infcopyA, A24A, A_endA,
     A26A: no rule names them; the no-patch tops are cited by ASpMachI4a / b / c, not here) and of A27_mutA;
   - the call-form texts of arms 1 and 2, DEAD at the no-patch image (the arms are inlined: no dsl_step return):
     A1_callS, A1_callA, A2_callS, A2_callOkA, with their two rules;
   - arm 27's three rules over the old names lr_frame27 / lr_vm27 / mutate_A (my arm 27 top states its premises at
     a fixed header map; MutI r2 proves them; the spine takes MutI.MUT27_I);
   - the guards (ZdGuardStmtA and the four ZdGuard*PfA: the no-patch code has no such library), with their five
     rules; report_ihdr's site A_rihdrS / A_rihdrA (inlined at the no-patch image:       's A20_rihT / A20_rihA
     belong to arm 20's own cone), with its rule; ArmLawsHQA's NSITE_Q_I / NSITE_Qd_I / NOTE_G_I rules (my Orig
     edition of ArmLawsHQA keeps LVM_I, NSITE_H_I, NOTEO_HI, REPORTO_HI, NMSG_H_I);
   - (s8-r0 and s8-r1 had ZcC2MainA's Require and three rules out while that text was red at round o15.)
   REVISION s8-r1 (against s8-r0         ): THE WANT-DEF SITE's RULE IS BACK, word for word as seat P's text has
   it (the Require of A_wdsiteA and the rule `A_wdsiteS.want_def_siteA_stmt => A_wdsiteA.want_def_siteA`): its proof
   text stands again by       's rows A_wdsegA s7-r1 4e008659 and A_wdsiteA s7-r2 ea51c853. Nothing else changed.
   REVISION s8-r2 (against s8-r1         ): ZcC2MainA's RULES ARE BACK, word for word as seat P's text has them (the
   Require of ZcC2MainA; the second alternative of the compress2 and compress rules; the zc_libDA rule): that text
   stands again by       's row ZcC2MainA s6-r0 7886116e. Nothing else changed. So against seat P's c4908102 this
   edition lacks only what the no-patch image does not have (the first four items above).
   REVISION s8-r3 (against s8-r2         ): THE TWO Q-FORM NOTE-SITE RULES ARE BACK, word for word as seat P's text
   has them (`forall HA q ma, note_siteA_stmt ..` => ArmLawsHQA.NSITE_Qd_I; `forall HA q, note_siteA_stmt ..` =>
   ArmLawsHQA.NSITE_Q_I): the instance's first compile left exactly those two premises open (arm 3's and arm 14's
   tops ask them at A3_tlA.librepQdA / ATopKitA.librepQA), and my ArmLawsHQA s8-r1 states the two lemmas again at
   those no-patch homes. Nothing else changed.
   Everything else is seat P's text word for word. *)
(* reloc14 9b860521370913740aa7df817822f8e7 *)
(*              (arm_machA's instance,           ): the head-dispatch tactic that closes a laid ASan arm's Section
   laws at THE instance (AI_I, librepA, glob_shzTopA, ZSDA / ZSIA / EKA). [discJ] matches the goal's head and applies
   the ONE laid lemma that proves it, recursing into that lemma's own Section laws; a hypothesis of the context comes
   first, so a still-open contract stated as a Section hypothesis of the caller (ASpMachI4) is used as is. [gszJ]
   reads an image global's shadow off GlobShzA's row table, [inclJ] a literal trace list off ATRACES_A, [arithJ] a
   closed arithmetic side goal; none of the three runs on a goal with an evar. Made from my       tactic
   (                on my twin,        p5-p12) by                       *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* r2: the rows by AddrA name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.   (* r2: home of the cut instance theorems fake_flag_AI_of / frame_hb_AI_of / frame_geo_AI_of *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpMachI3.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA LuNewHeadA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIA HookCiInstA A_hputLA A_wdsiteA A_wisiteA A_rsiteA A_notemsgA A_stageA A_nsiteo A_nsite A_refileA A_hputLP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPendingA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS A_nsiteSo A_wisiteS A_wdsiteS A_stageSo A_refileIS A_notemsgS A_hputLS A_rsiteS A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt ZiPureStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a CalleeI6a RtMemsetA GlobRelroHeapA RtMemsetArtA CalleeSnp6a CalleeSnp6aP CalleeFw6a AsanFwrite6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteSo A_rsiteAo GlobInstA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt A_i2wA ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt ZdInitTopA2 ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepLawsA ZtWinPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurS A_kcurA A_refileIG A_refileIF A_refileIH A_refileIP A_refileIPS A_refileOS A_refileOA A_ksiteS A_ksiteA GlobShzImgA GlobShzImg2A NsitePendA ArmLawsHQA A_msgbA A4_gbslA A_ksiteC ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiKillA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtLawsPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdReset2A4 ZdSetHeaderA3 ZdPrimeA5 ZdGetDictA2 ZdReadPfA ZdParamsA14 ZdParamsStmtA A_dbStmt A_dbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncStmt A_isyncA A_ighStmt A_ighA A_ibiwStmt A_ibiwA A_ibewStmt A_ibewA A_i1wStmt A_i1wA A_iprwStmt A_iprwA A_irwStmt A_irwPureA A_irwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRdiRkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRdiPostTPU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiSdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_igdwStmt A_igdwA A_ir2wA A_infwStmt A_icL2A ZiBackStmtA A_isdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdTuneA3 ZdSetDictA14 ZdResetA7 ZdRead17A ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurDS A_kcurDA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a GlobShzA CalleeR6a AsanCalleeR6a.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdSetDictA15 ZdParamsA9 ZdDeflW4A ZdDeflW4TopGA ZdParamsAv0I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflApiF6a DeflInstWA BtFrameFk6a SmFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_killXS A1_versA A_ksiteL A_hgetS A_hgsiteA ASpMachFkI A_mnPenvA PenvZkI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF ADslRanges F_syscalls Stdio_kit AMallocTailI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SfOcc6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BudConcA.   (* r2: D17b/DUA/Tr2 (               ; repath misses it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require UnregA.   (* the exit kit's unregister address; r2: A13_rkgS / A13_rkgA dropped (             , see the header) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require BlkConcA.   (*         blk_keep_mutA (the dsk_blk carrier) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA ZcC2MainA ZcU2MainA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcU2StuckOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2FactsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2TotU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2DtOkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc Require ZcU2CarInitU.

(* image globals' shadow at the composition's glob_shzA: one ASAN_GLOBALS_A row per conjunct *)
#[local] Ltac gszJ :=
  let m := fresh "m" in let G := fresh "G" in intros m G;
  let T := fresh "T" in pose proof (GlobShzTopA.gs_tabTopA m G) as T;
  repeat match goal with |- _ /\ _ => split end;
  match goal with
  | |- ShadowA.shz0 _ _ ?P _ => let v := eval vm_compute in P in change P with v
  | |- ShadowA.shz _ _ ?P _ => let v := eval vm_compute in P in change P with v
  end;
  first [ apply GlobShzA.glob_shz0A; [exact T | GlobShzA.row_in | unfold GlobShzA.relro_globA; lia | reflexivity]
        | eapply proj1; apply (GlobShzA.glob_okA m); [exact T | GlobShzA.row_in | unfold GlobShzA.relro_globA; lia] ].

(* a literal list of traces inside the arms' trace table, row by row; never on an evar list (apply incl_cons would
   grow it forever:       p8's arm 12 ran to the cap at 12.7 GB) *)
#[local] Ltac inclJ :=
  lazymatch goal with |- incl ?l _ => tryif has_evar l then fail "evar list" else idtac end;
  repeat (apply incl_cons; [unfold ATRACES_A; cbn [In]; repeat (first [left; reflexivity | right]) |]);
  apply incl_nil_l.

(* a closed arithmetic side goal: lia, else computed *)
#[local] Ltac arithJ :=
  lazymatch goal with |- ?G => tryif has_evar G then fail "evar goal" else idtac end;
  solve [lia | vm_compute; repeat split; first [reflexivity | congruence | discriminate]].
(* head dispatch: one lemma per goal head, recursing into the lemma's own Section laws; a hypothesis of the context
   first, by eassumption, so that an open contract stated with a Section variable (zc_libDA's INF_IMG, arm 12's ticks /
   stack / traces) meets the caller's named hypothesis *)
Ltac discJ :=
  first [ solve [eassumption] |
  lazymatch goal with
  | |- A_nsiteS.note_siteA_stmt _ _ _ _ =>
      first [ solve [eapply A_nsite.note_siteA; discJ]
            | solve [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.NsitePendA.nsite_pendA; discJ] ]
  | |- A_nsiteSo.note_siteAo_stmt _ _ _ _ => eapply A_nsiteo.note_siteAo; try discJ
  | |- A_notemsgS.note_msg_siteAo_stmt _ _ _ _ => eapply A_notemsgA.note_msg_siteAo; try discJ
  | |- A_stageSo.stage_siteAo_stmt _ _ _ _ => eapply A_stageA.stage_siteAo; try discJ
  | |- A_rsiteS.report_siteA_stmt _ _ _ _ => eapply A_rsiteA.report_siteA; try discJ
  | |- A_wisiteS.want_inf_siteA_stmt _ _ _ _ _ => eapply A_wisiteA.want_inf_siteA; try discJ
  | |- A_wdsiteS.want_def_siteA_stmt _ _ _ _ _ => eapply A_wdsiteA.want_def_siteA; try discJ

  | |- A_hputLS.hput_siteLA_stmt _ _ _ _ _ _ _ _ _ => eapply A_hputLA.hput_siteLA; try discJ
  | |- A_hputLS.PEND_INTRO_A _ _ _ _ => eapply A_hputLP.PEND_INTRO_A_ok; try discJ
  | |- A_refileS.refile_defA_stmt _ _ _ _ _ _ _ => eapply A_refileA.refile_defA; try discJ
  | |- A_refileIS.refile_infSA_stmt _ _ _ _ _ _ _ => eapply A_refileIA.refile_infSA; try discJ
  | |- ZtLawsA.LU_NEW_HEAD_A _ _ => eapply LuNewHeadA.lu_new_headA; try discJ
  | |- CalleeF6a.asan_memset_run6aF => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
  | |- CalleeF6a.asan_memcpy_run6aF => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok
  | |- A_hookStmt.hook_ciA _ => exact HookCiInstA.hook_ciA_drv
  | |- FrameShA.frame_hb_a _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.frame_hb_AI_of _)
  | |- FrameShA.frame_geo_a _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.frame_geo_AI_of _)
  | |- ZiPureStmtA.inflateMark_stmtA => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_pureA.mark_okA
  | |- ZdStmt2A.deflatePending_stmtA => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdPendingA2.deflatePending_stmtA_ok
  | |- LibRepA.lib_lawsA _ _ => exact LibRepFullA.lib_lawsA_full
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset _ =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtMemsetArtA.rtms_heapA _)
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> Arr.u8ro _ _ (ShadowA.shadow_of _) _ =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA _)
  | |- CalleeSnp6a.vsnprintf_run6a => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6aP.vsnprintf_run6a_proof
  | |- CalleeSnp6a.snprintf_run6a => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeSnp6aP.snprintf_run6a_proof
  | |- CalleeFw6a.fwrite_run6a _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanFwrite6a.fwrite_run6a_ok _ _)
  | |- A_rsiteSo.report_siteAo_stmt _ _ _ _ => eapply A_rsiteAo.report_siteAo; try discJ
  | |- A_i2wStmt.inflateInit2_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wA.inflateInit2_A; try discJ
  | |- A_d2wStmt.deflateInit2_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdInitTopA2.deflateInit2_A; try discJ
  | |- LibRepA.TREP_FP_A _ _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepLawsA.trepA_fp
  | |- LibRepA.TREP_FRAME_A _ _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepLawsA.trepA_frame
  | |- LibRepA.TREP_ARENA_A _ _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtRepLawsA.trepA_arena
  | |- LibRepA.SREP_INF_FRAME_A _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepLawsA.srep_infA_frame
  | |- LibRepA.SREP_DEF_FRAME_A _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepLawsA.srep_defA_frame
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeI6a.rt_real_slots _ =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroHeapA.rtsl_heapA _)
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> ShadowA.shz0 _ _ _ 80 =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroHeapA.zerrmsg_shz_heapA _)
  | |- A_kcurS.keep_cur_infA_stmt _ _ _ _ _ => eapply A_kcurA.keep_cur_infA; try discJ
  | |- A_refileIS.refile_infGA_stmt _ _ _ _ _ _ _ => eapply A_refileIG.refile_infGA; try discJ
  | |- A_refileIS.refile_infFA_stmt _ _ _ _ _ _ _ => eapply A_refileIF.refile_infFA; try discJ
  | |- A_refileIS.refile_infHA_stmt _ _ _ _ _ _ _ => eapply A_refileIH.refile_infHA; try discJ
  | |- A_refileIPS.refile_infPA_stmt _ _ _ _ _ _ _ => eapply A_refileIP.refile_infPA; try discJ
  | |- A_refileOS.refile_def_outA_stmt _ _ _ _ _ _ _ => eapply A_refileOA.refile_def_outA; try discJ
  | |- A_ksiteS.keep_siteA_stmt _ _ _ _ _ =>
      (* LR_FILE holds only at a fixed header map: keep_siteC at every map, lifted (A_ksiteL) *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteL.keep_siteA_of_C; try discJ

  | |- ZdStmt2A.deflateReset_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdReset2A4.deflateReset_stmtA_ok; try discJ
  | |- ZdStmt2A.deflateSetHeader_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdSetHeaderA3.deflateSetHeader_stmtA_ok; try discJ
  | |- ZdStmt2A.deflatePrime_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdPrimeA5.deflatePrime_stmtA_ok; try discJ
  | |- ZdStmt2A.deflateGetDictionary_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdGetDictA2.deflateGetDictionary_stmtA_ok; try discJ
  | |- A_isyncStmt.inflateSync_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isyncA.isync_okA; try discJ
  | |- A_ighStmt.inflateGetHeader_stmtA _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ighA.igh_okA; try discJ
  | |- A_ibiwStmt.inflateBackInit_stmtA _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ibiwA.inflateBackInit_A_ok _ _)
  | |- A_ibewStmt.inflateBackEnd_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ibewA.inflateBackEnd_A; try discJ
  | |- A_i1wStmt.inflateInit_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i1wA.inflateInit_A; try discJ
  | |- A_dbStmt.deflateBound_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbA.deflateBound_okA; try discJ
  | |- A_iprwStmt.inflatePrime_stmtA => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iprwA.prime_okA
  (* zlib 1.4 (      ,           ; SEQr set): A_irwPureA.reset_okA is retired (inflateReset's ASan statement is the
     hook call A_irwStmt.inflateReset_stmtA AI RESV); the rule is s3's hooked lift (IRW set, s3 D40) *)
  | |- A_irwStmt.inflateReset_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwA.irw_A; try discJ
  (*                   (the     's       ): the strong A-level reset contract (mmap-port's ask; s3's theorem) *)
  | |- A_irwStmt.inflateReset_stmtA_cur _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwA.irw_cur_A _ _)

  | |- forall (o : _) (pv : _) (n : _) (nb : _), A_nsiteSo.note_siteAo_stmt _ _ _ _ =>
      (* NsitePendA's proof with A_nsiteo for A_nsite: the note site with output at the pending-grant library *)
      intros; eapply A_nsiteo.note_siteAo; try discJ
  | |- forall (o : _) (pv : _) (n : _) (nb : _), A_nsiteS.note_siteA_stmt _ _ _ _ =>
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.NsitePendA.nsite_pendA; try discJ

  | |- forall (HA : _) (q : _) (ma : _), A_nsiteS.note_siteA_stmt _ _ _ _ => eapply ArmLawsHQA.NSITE_Qd_I; try discJ
  | |- forall (HA : _) (q : _), A_nsiteS.note_siteA_stmt _ _ _ _ => eapply ArmLawsHQA.NSITE_Q_I; try discJ
  | |- forall (HA : _), A_ksiteC.keep_siteC_stmt _ _ _ _ _ =>
      let HA := fresh in intros HA; eapply A_ksiteC.keep_siteC; try discJ
  | |- forall (HA : _), A_notemsgS.note_msg_siteAo_stmt _ _ _ _ => eapply ArmLawsHQA.NMSG_H_I; try discJ
  | |- forall (HA : _), A_nsiteS.note_siteA_stmt _ _ _ _ => eapply ArmLawsHQA.NSITE_H_I; try discJ
  | |- forall (HA : _), A_nsiteSo.note_siteAo_stmt _ _ _ _ => eapply ArmLawsHQA.NOTEO_HI; try discJ
  | |- forall (HA : _), A_rsiteSo.report_siteAo_stmt _ _ _ _ => eapply ArmLawsHQA.REPORTO_HI; try discJ
  | |- ZdParamsStmtA.deflateParams_stmtA _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdParamsA14.deflateParams_stmtA_ok; try discJ
  | |- A_igdwStmt.inflateGetDictionary_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwA.igdw_okA; try discJ
  (* r2: the         dispatch line for arm 13's guard function (A13_rkgS.rkg_stmtA) is DROPPED (             ; header) *)

  | |- CalleeF6a.strlen_run6aF => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeF6a.strlen_run6aF_ok
  | |- CalleeR6a.asan_memcpy_run6aR => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
  | |- ZdStmt2A.deflateTune_stmtA => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdTuneA3.deflateTune_stmtA_ok
  | |- ZdStmt2A.deflateResetKeep_stmtA => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdResetA7.deflateResetKeep_stmtA_ok; try discJ
  | |- ZdRead17A.SREP_DEF_P17A _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdReadPfA.srep_defA_p17
  | |- ZdStmtA.deflateSetDictionary_stmtA => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdSetDictA15.deflateSetDictionary_stmtA_okA

  | |- forall (a : Z), A_mnPenvA.pv_bytes a -> exists iv : Z * Z, _ =>
      (* the stack guard's word and the R segment: aci rows ([a1115], [a1115]) and ([a1115], [a1115]) *)
      let a := fresh in let H := fresh in intros a H;
      unfold A_mnPenvA.pv_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard in H;
      (* r2 (   , by hand): r2's drv_img_ranges rows; the relabel's LIT names here (__abort_lock, ReInitialize+0x170) were
         11-15 coincidences of value, not the rows' objects *)
      destruct H as [H | H]; [exists (AddrA.d___stack_chk_guard, addr! (AddrA.d___stack_chk_guard + 8)) | exists (AddrA.img_lo, addr! (AddrA.seg1_lo + 0x1000))];
      (split; [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
                repeat (first [left; reflexivity | right])
              | cbn [fst snd]; lia ])
  | |- forall (a : Z), A_mnPenvA.pv_shad a -> exists iv : Z * Z, _ =>
      (* stdout's buffer region and the R segment: aci rows ([a1115], [a1115]) and ([a1115], [a1115]) *)
      let a := fresh in let H := fresh in intros a H; unfold A_mnPenvA.pv_shad in H;
      cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo
           OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi] in H;
      (* r2 (   , by hand): r2's rows (the 11-15 buffer row end was UNMAPPED by the relabel: r2 has three `buf` symbols) *)
      destruct H as [H | H]; [exists (AddrA.d_ofl_lock, addr! (AddrA.d_stdin__buf + 0x38)) | exists (AddrA.img_lo, addr! (AddrA.seg1_lo + 0x1000))];
      (split; [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
                repeat (first [left; reflexivity | right])
              | cbn [fst snd]; lia ])
  | |- A_hgetS.hget_siteA_stmt _ _ _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hgsiteA.hget_siteA; try discJ

  | |- ZcStmtA.compress2_stmtA _ _ =>
      first [ solve [eapply ZcStmtA.zc_compress2A; eassumption]
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcC2MainA.compress2_proofA; try discJ ]
  | |- ZcStmtA.uncompress2_stmtA _ _ _ =>
      first [ solve [eapply ZcStmtA.zc_uncompress2A; eassumption]
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcU2MainA.uncompress2_proofA; try discJ ]
  (* zlib 1.4 (      ,           ): uncompress's own statement (arm 2's flag-clear path, A2_callOkA's UNC1). Its
     proof on the ASan image is               's and not filed yet: until its name is known this rule closes the goal
     from a zc_libDA hypothesis only, and leaves it open otherwise (the citing text stays red) *)
  | |- ZcStmtA.uncompress_stmtA _ _ _ =>
      first [ solve [eapply ZcStmtA.zc_uncompressA; eassumption]
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcU2MainA.uncompress_proofA; try discJ ]
  | |- ZcStmtA.compress_stmtA _ _ =>
      first [ solve [eapply ZcStmtA.zc_compressA; eassumption]
            | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcC2MainA.compress_proofA; try discJ ]
              (* zlib 1.4 (      ,           ):               's D19, compress on compress2's chain (was ZcCMainA's) *)
  | |- ZcStmtA.zc_libDA _ _ _ =>
      constructor;
      [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcC2MainA.compress2_proofA
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcU2MainA.uncompress2_proofA
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcC2MainA.compress_proofA
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcU2MainA.uncompress_proofA
        (* zlib 1.4: zc_uncompressA, the fourth field (              's closed proof) *) ]; try discJ

  (* the flip (                 ; s3's ZdParamsA9           RDI_PSW17A := ZdHzPswU.RDI_PARAMS_SWITCH14, the 1.4
     hash-row form): s2b's row; before the flip this line cited ZdRdiPswU.rdi_params_switch *)
  | |- ZdParamsA9.RDI_PSW17A => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdHzPswU.rdi_params_switch14
  | |- ZdDeflW4A.deflate_hkGA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflW4TopGA.deflate_hkGA_of; try discJ
  | |- forall (fx : _), DeflApiF6a.deflate_run6agF _ _ _ _ =>
      exact (fun fx => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DeflInstWA.deflate_run6agF_AIw32k (fx := fx) _
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.frame_geo_AI_of _))
  | |- forall (fx : _), BtFrameFk6a.stack_malloc_run6aPFk _ 1 =>
      exact (fun fx => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmFk6a.stack_malloc_run6aPFk_1 (fx := fx))
  | |- forall (F : _) (d : _) (i : _) (z : _) (ds : _) (pv : _), h_p _ = Some (ZO_def _ _) -> kill_stmtA _ _ _ _ _ _ _ _ _ _ =>
      intros; first [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteL.kill_stmtAH_of_x
                    | apply A_killXS.kill_stmtA_of_x ];
      eapply ZdKillA6.kill_def_A; [try discJ .. | eassumption]
  | |- forall (F : _) (d : _) (i : _) (z : _) (st : _) (pv : _), h_p _ = Some (ZO_inf _ _) -> kill_stmtA _ _ _ _ _ _ _ _ _ _ =>
      intros; first [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_ksiteL.kill_stmtAH_of_x
                    | apply A_killXS.kill_stmtA_of_x ];
      eapply ZiKillA2.kill_inf_A; [try discJ .. | eassumption]
  | |- A_irwStmt.inflateSetDictionary_stmtA _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_isdA.isd_A _ _)
  | |- A_irwStmt.inflateReset2_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ir2wA.ir2w_A; try discJ
  | |- A_kcurDS.keep_cur_defA_stmt _ _ _ _ _ => eapply A_kcurDA.keep_cur_defA; try discJ
  | |- A_copyCS.copy_call_stmtA _ _ ZiRepA.srep_infA _ _ _ _ _ _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_icL2A.icopy_okA; try discJ
  | |- forall (a : _), RTlsA.RERRNO_A <= a < RTlsA.RERRNO_A + 4 -> alib_w a =>
      (* r25: errno is alib_w's last disjunct *)
      let a := fresh in let Ha := fresh in intros a Ha; unfold alib_w; repeat (first [exact Ha | right])
  | |- 0 < _ /\ _ <= _ => arithJ
  | |- 0 <= _ <= _ => arithJ
  | |- 0 < _ < _ => arithJ
  | |- 0 <= _ => arithJ
  | |- incl _ _ => solve [inclJ]
  | |- _ => first [ discI
                  | solve [intros; assumption]
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_get_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_tfp_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_set_ok

                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdReadPfA.srep_defA_p13
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiPostU.rdi_sethdr
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiPostU.rdi_init
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                  (* zlib 1.4 (      ,           ): s3's 1.4 statements take their DEQs / range rows as Section
                     hypotheses in the form of s2's DU/Zd/ZdRows14U (ZdReset2A4.DEQ_R14, ZdResetA7.DEQ_RK14: after the
                     flip with ZdHzNewU.KEEP_NOBUF, ZdPrimeA5.DEQ_P14 and RS_P14): the U rows, by name *)
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRows14U.deq_reset14_core
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRows14U.deq_resetkeep14_tl
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRows14U.deq_prime14_core
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRows14U.RS_prime14
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiSdU.rdi_setdict
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImgA.gs_ckTopA
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImg2A.gs_crcTopA
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImg2A.gs_strTopA
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImg2A.gs_fl20TopA
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImg2A.mstrTopA
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImg2A.gs_ttHeapA _)
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_msgbA.msgb_A
                  | (intros; eapply ZKillPendA.zkillD_def_addnbA; eassumption)
                  | (intros; eapply ZKillPendA.zkillD_inf_addnbA; eassumption)
                  | (intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdKillA6.kill_def_A; first [eassumption | discJ])
                  | (intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiKillA2.kill_inf_A; first [eassumption | discJ])
                  | exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_frame_sA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_arenaA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_clearA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_beginA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_emptyA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_staticsA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_fa_readyA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_bytesA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepA.ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full _))
                  | exact (LibRepFullA.lr_fileAH_full _)
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtLawsPfA.trepA_new_head_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepLawsA.srep_infA_ha
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepLawsA.srep_defA_ha
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.frame_hb_AI_of _)
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A4_gbslA.gbsla_proof _
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMallocTailI.AI_tail8 _))
                  | (eapply ArmLawsHQA.LVM_I; solve [discJ])
                  | (eapply A_hputLP.PEND_FRAME_A_ok; exact LibRepFullA.rep_lawsA_full)
                  | (eapply A_hputLP.PEND_VM_A_ok; exact LibRepFullA.rep_lawsA_full)
                  | exact A_hputLP.PEND_VM_A_ok
                  | exact (ASpMachI3.KD_I _) | exact (ASpMachI3.KI_I _)
                  | (let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                     exact (GlobInstA.vers_globA m MI (GlobShzTopA.gs_tabTopA m G)))
                  | (let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                     exact (GlobInstA.ibtab_globA m MI (GlobShzTopA.gs_tabTopA m G)))
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdParamsAv0I.av0_paI
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.GlobShzImgA.gs_infimgTopA
                  | (let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                     first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A1_versA.versc_globA m MI
                                      (GlobShzTopA.gs_tabTopA m G))
                           | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A1_versA.versu_globA m MI
                                      (GlobShzTopA.gs_tabTopA m G)) ])
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc.ZcU2StuckOk.inf_stuck
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc.ZcU2FactsU.car_inflate_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc.ZcU2FactsU.ui_inflate_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc.ZcU2FactsU.ui_init2_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc.ZcU2TotU.tot_inflate_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc.ZcU2DtOkU.u2_dt_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zc.ZcU2CarInitU.car_init2_u
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdSetDictA15.bsroom_sdA
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdSetDictA15.adler_sdA
                  | exact SmOcc6a.stack_malloc_occ6a_0
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SfOcc6a.stack_free_occ6a_5
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMachFkI.hfake2_I
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpMachFkI.hfake3_I
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.PenvZkI.penv_zkI
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.BudConcA.bud_keep_mutA _ _ _)
                  (*                  , AN UNBUILT LABELLED TRIAL EDITION (the dsk_blk carrier, B2): SpineA's new
                     last hypothesis BKKM, arm 27's model keeps dblk *)
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.BlkConcA.blk_keep_mutA _ _ _)
                  | exact FrameRelA.fake_release_AHI
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.fake_flag_AI_of _)
                  | solve [gszJ] ]
  end ].
