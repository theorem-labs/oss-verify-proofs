(*                         EDITION 2 of D17b/DUAU/Tr2/Sp/ASpMachTac.v, SUPERSEDES ed.1                                 
   (                  l.77, placed at      ), by the     's word        (                     ;          's short-qualifier
   audit,                                        item 1,       sqe1): in four Ltac `match goal` patterns (ed.1 l.158 /
   159 / 228 / 239) the short qualifier ShadowA bound to the ASan D17b.DUA.Tr2.ShadowA, so those branches never matched an
   AU goal; ed.2 writes the FULL path OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA there (shz0, shz,
   shadow_of). NOTHING ELSE CHANGED: ed.1's bytes follow this comment, those four lines aside (               ).
   RELABEL DATA CHECK (           ) of ed.1's image-data literals, against AddrAU: (ofl_lock, stdin__buf + 0x38) and
   (stack_chk_guard, + 8) are AU drv_img_ranges rows; (img_lo, seg1_lo + 0x1000) equals the AU (seg0_lo, seg0_hi + 0x1000)
   by value (AddrAU img_lo = seg0_lo, seg1_lo = seg0_hi); 80 is the placed zerrmsg_shz_heapA's own length. No wrong value. *)
(*                        (claim             ; I1 of the r2 AU instance layer,                       (A shape); mirror of
            's A ed.1, its           word): EDITION 1 of D17b/DUAU/Tr2/Sp/ASpMachTac.v. PROVISIONAL (    , a library text).
   TACTICS ONLY: no statement, no fact. Made by                    , four mechanical steps over            's relabel_au r14
   output of          's A D17b/DUA/Tr2/Sp/ASpMachTac.v ed.1 (        , published; relabel output           153 path rewrites,
   AddrA. 8; REVIEW-VOCAB ArmStmtA (compiles over the AU ArmStmtA), REVIEW-RSEG x2 (the pv_bytes / pv_shad aci rows: their
   rules are kept word for word; a row the AU table lacks only fails that alternative)):
   (1) CUT: every Required AU module with no .vo in the round's shared          and no published copy of mine (the cut list is
       the generator's printout; each is unplaced at the round). (2) CUT: every discJ clause and catch-all alternative that
       names a cut module, whole; `discI` (the AU ASpMachI3 defines none) -> leafJ. (3) ADDED: the AU r2 site clauses (one
       placed Sites/*_r2_proof per goal head, recursing) before the catch-all; leafJ (the AU leaf closers: instance laws by
       ASpMachI.img_factsI / aci_I_eq, RelroCellsA, LibRepAP.LIB_LAWS_A_ok, GlobRelroHeapA, the Rep laws, RtMemsetArtA, one
       AU drv_img_ranges row for a client cell); a last catch-all alternative: a goal `forall _, _` -> intros; discJ.
   (4) ADDED: the Requires of (3). Edition 2 (SUPERSEDES) restores the cut rules as their AU inputs place.
        the helpers gszJ / inclJ / arithJ / leafJ are #[local]; discJ is the one exported tactic. The A text's headers
   follow (they describe the A text). *)
(*                      (claim            ; I1 of the r2 A instance layer:               ,                         (A)):
   EDITION 1 of D17b/DUA/Tr2/Sp/ASpMachTac.v. PROVISIONAL (    , a library text). TACTICS ONLY: no statement, no fact.
   - CUT for edition 1 (their inputs are not placed): the Requires of              ,               ,             ,
     ZIBA/IbTopA, ZIBA/IbTabsA, Zd/ZdDeflW4TopGA, Zd/ZdParamsAv0I and D6A/DeflInstWA, and the 9 discJ rules that name them
     (deflate_hkGA, deflate_run6agF, inflate_stmtA, inflateBack_stmtA, TAB_STMT, av0_paI, AMEMCPY_I, ITF_I; the
     deflate_run6agF rule is 3 lines). No wired arm of ASpMachI4a / b / c needs them: in       rounds i4t / i4u / i4w over
                alone, the only goal left was arm 20's INFW, which is the premise stub PS_A20_INFW of ASpMachI4c. So this
     edition needs no     copy except ASpMachI3. Edition 2 (SUPERSEDES) restores the rules after their inputs are placed.
   - r2 NAME FAULTS, fixed at the first compile: the rules for ZiPureStmtA.inflateCodesUsed_stmtA / inflateSyncPoint_stmtA /
     inflateValidate_stmtA / inflateUndermine_stmtA and A_irwStmt.inflateResetKeep_stmtA are DROPPED. r2 dropped those
     statements (ZiPureStmtA l.78-81, A_irwStmt l.150): the r2 pin calls none of these functions. AsanW/AMallocTailI is now
     Required: one rule cites AMallocTailI.AI_tail8, and the draft did not load it.
   -      the helpers gszJ / inclJ / arithJ are #[local]. There is no `::=`. discJ is the one exported tactic.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* r2: the rows by AddrA name *)
(* r2: home of the cut instance theorems fake_flag_AI_of / frame_hb_AI_of / frame_geo_AI_of *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA GlobShzTopA ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpMachI3.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA LuNewHeadA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_refileIA HookCiInstA A_hputLA A_wdsiteA A_rsiteA A_notemsgA A_nsiteo A_nsite A_refileA A_hputLP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo A_refileIS A_notemsgS A_hputLS A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiPureStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a CalleeI6a RtMemsetA GlobRelroHeapA RtMemsetArtA CalleeSnp6a CalleeFw6a AsanFwrite6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_rsiteSo A_rsiteAo GlobInstA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_kcurS A_kcurA A_refileIG A_refileIF A_refileIH A_refileIP A_refileIPS A_ksiteS A_ksiteA A_msgbA A4_gbslA A_ksiteC ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdParamsStmtA A_dbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncStmt A_isyncA A_ighStmt A_ibiwStmt A_ibewStmt A_i1wStmt A_iprwStmt A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiRkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiPostTPU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiSdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_igdwStmt A_infwStmt ZiBackStmtA A_isdA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA CalleeR6a AsanCalleeR6a.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHzPswU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_killXS A_ksiteL A_hgetS A_hgsiteA A_mnPenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF ADslRanges F_syscalls Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec Require BudConcA.   (* r2: D17b/DUA/Tr2 (               ; repath misses it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require UnregA.   (* the exit kit's unregister address; r2: A13_rkgS / A13_rkgA dropped (             , see the header) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec Require BlkConcA.   (*         blk_keep_mutA (the dsk_blk carrier) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2FactsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2TotU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtOkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2CarInitU.

(* image globals' shadow at the composition's glob_shzA: one ASAN_GLOBALS_A row per conjunct *)
(* AU (           ): the Requires of the AU site clauses and leafJ *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroCellsA ASpMachOf LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepExt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 note_siteA_r2_proof acct_post_r2
  acct_post_r2_proof want_def_siteA_r2 want_def_siteA_r2_proof want_inf_siteA_r2 want_inf_siteA_r2_proof
  a2A_call_stmtA_r2 a2A_call_stmtA_r2_proof deflateTune_siteA_r2 deflateTune_siteA_r2_proof deflateGetDictionary_siteA_r2
  deflateGetDictionary_siteA_r2_proof report_siteGP_r2 report_siteGP_r2_proof new_stream_siteA_r2 new_stream_siteA_r2_proof
  inflateReset_siteA_r2 inflateReset_siteA_r2_proof inflateReset2_siteA_r2 inflateReset2_siteA_r2_proof
  inflateSetDictionary_siteA_r2 inflateSetDictionary_siteA_r2_proof zalloc_siteA_r2 zalloc_siteA_r2_proof.

#[local] Ltac gszJ :=
  let m := fresh "m" in let G := fresh "G" in intros m G;
  let T := fresh "T" in pose proof (GlobShzTopA.gs_tabTopA m G) as T;
  repeat match goal with |- _ /\ _ => split end;
  match goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ ?P _ => let v := eval vm_compute in P in change P with v
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz _ _ ?P _ => let v := eval vm_compute in P in change P with v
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
(* AU (           ): the leaf closers at THE instance (ASpMachI.AI_I), instance-generic forms (rc inferred) *)
#[local] Ltac rowJ := (left; reflexivity) + (right; rowJ).
#[local] Ltac leafJ :=
  first [ exact LibRepFullA.rep_lawsA_full
        | exact ASpMachI.aci_I_eq
        | solve [intros; eapply ARepExt.AHEAP_P_hb_fake; eassumption]   (* HBFK at AI_I (         's 4c       ) *)
        | exact (GlobShzTopA.gs_frameTopA _ ASpMachI.aci_I_eq)
        | exact (ASpMachOf.if_aci_fileA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_aci_bufA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_aci_dslcA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_aci_errnoA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_aci_gotstdA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_aci_stdcA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_aci_auxvA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_gs_frameA _ _ ASpMachI.img_factsI)
        | exact (ASpMachOf.if_gs_spineA _ _ ASpMachI.img_factsI)
        | exact RelroCellsA.got_std_lawA_ok
        | exact RelroCellsA.stdc_lawA_ok
        | exact (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full)
        | exact (LibRepA.ll_frameA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
        | exact (LibRepA.ll_vmA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
        | exact (LibRepA.ll_arenaA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
        | exact (LibRepA.ll_frame_sA _ _ (LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full))
        | exact (GlobRelroHeapA.cfg_shz_heapA _)
        | exact (GlobRelroHeapA.relro_desc_shz_heapA _)
        | exact ZdRepLawsA.srep_defA_cur_frame
        | exact ZiRepLawsA.srep_infA_cur_frame
        | exact (RtMemsetArtA.rtms_heapA _)
        (* a client cell in ONE AU drv_img_ranges row: rowJ picks rows with backtracking (`+`), so a row whose bounds fail
           gives way to the next one (a `first`-based search keeps the first row and fails) *)
        | solve [ eexists; split;
                  [ rewrite ASpMachI.aci_I_eq; unfold ADslRanges.drv_img_ranges; cbn [List.In]; rowJ
                  | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ] ] ].
Ltac discJ :=
  first [ solve [eassumption] |
  lazymatch goal with
  | |- A_nsiteSo.note_siteAo_stmt _ _ _ _ => eapply A_nsiteo.note_siteAo; try discJ
  | |- A_notemsgS.note_msg_siteAo_stmt _ _ _ _ => eapply A_notemsgA.note_msg_siteAo; try discJ
  | |- A_hputLS.hput_siteLA_stmt _ _ _ _ _ _ _ _ _ => eapply A_hputLA.hput_siteLA; try discJ
  | |- A_hputLS.PEND_INTRO_A _ _ _ _ => eapply A_hputLP.PEND_INTRO_A_ok; try discJ
  | |- A_refileS.refile_defA_stmt _ _ _ _ _ _ _ => eapply A_refileA.refile_defA; try discJ
  | |- A_refileIS.refile_infSA_stmt _ _ _ _ _ _ _ => eapply A_refileIA.refile_infSA; try discJ
  | |- ZtLawsA.LU_NEW_HEAD_A _ _ => eapply LuNewHeadA.lu_new_headA; try discJ
  | |- CalleeF6a.asan_memset_run6aF => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.asan_memset_run6aF_ok
  | |- CalleeF6a.asan_memcpy_run6aF => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.asan_memcpy_run6aF_ok
  | |- A_hookStmt.hook_ciA _ => exact HookCiInstA.hook_ciA_drv
  | |- ZiPureStmtA.inflateMark_stmtA => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_pureA.mark_okA
  | |- LibRepA.lib_lawsA _ _ => exact LibRepFullA.lib_lawsA_full
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset _ =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtMemsetArtA.rtms_heapA _)
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> Arr.u8ro _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of _) _ =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.stdout_sho_heapA _)
  | |- CalleeFw6a.fwrite_run6a _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanFwrite6a.fwrite_run6a_ok _ _)
  | |- A_rsiteSo.report_siteAo_stmt _ _ _ _ => eapply A_rsiteAo.report_siteAo; try discJ
  | |- LibRepA.TREP_FP_A _ _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepLawsA.trepA_fp
  | |- LibRepA.TREP_FRAME_A _ _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepLawsA.trepA_frame
  | |- LibRepA.TREP_ARENA_A _ _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepLawsA.trepA_arena
  | |- LibRepA.SREP_INF_FRAME_A _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.srep_infA_frame
  | |- LibRepA.SREP_DEF_FRAME_A _ => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepLawsA.srep_defA_frame
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeI6a.rt_real_slots _ =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.rtsl_heapA _)
  | |- forall (L : _) (RNG : _) (st : _) (LB : _) (m : _), _ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 _ _ _ 80 =>
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroHeapA.zerrmsg_shz_heapA _)
  | |- A_kcurS.keep_cur_infA_stmt _ _ _ _ _ => eapply A_kcurA.keep_cur_infA; try discJ
  | |- A_refileIS.refile_infGA_stmt _ _ _ _ _ _ _ => eapply A_refileIG.refile_infGA; try discJ
  | |- A_refileIS.refile_infFA_stmt _ _ _ _ _ _ _ => eapply A_refileIF.refile_infFA; try discJ
  | |- A_refileIS.refile_infHA_stmt _ _ _ _ _ _ _ => eapply A_refileIH.refile_infHA; try discJ
  | |- A_refileIPS.refile_infPA_stmt _ _ _ _ _ _ _ => eapply A_refileIP.refile_infPA; try discJ
  | |- A_ksiteS.keep_siteA_stmt _ _ _ _ _ =>
      (* LR_FILE holds only at a fixed header map: keep_siteC at every map, lifted (A_ksiteL) *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteL.keep_siteA_of_C; try discJ

  | |- A_isyncStmt.inflateSync_stmtA _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncA.isync_okA; try discJ
  | |- forall (o : _) (pv : _) (n : _) (nb : _), A_nsiteSo.note_siteAo_stmt _ _ _ _ =>
      (* NsitePendA's proof with A_nsiteo for A_nsite: the note site with output at the pending-grant library *)
      intros; eapply A_nsiteo.note_siteAo; try discJ
  | |- forall (HA : _), A_ksiteC.keep_siteC_stmt _ _ _ _ _ =>
      let HA := fresh in intros HA; eapply A_ksiteC.keep_siteC; try discJ
  (* r2: the         dispatch line for arm 13's guard function (A13_rkgS.rkg_stmtA) is DROPPED (             ; header) *)

  | |- CalleeF6a.strlen_run6aF => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.strlen_run6aF_ok
  | |- CalleeR6a.asan_memcpy_run6aR => exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
  | |- forall (a : Z), A_mnPenvA.pv_bytes a -> exists iv : Z * Z, _ =>
      (* the stack guard's word and the R segment: aci rows ([a1115], [a1115]) and ([a1115], [a1115]) *)
      let a := fresh in let H := fresh in intros a H;
      unfold A_mnPenvA.pv_bytes, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.F_syscalls.ssp_guard in H;
      (* r2 (   , by hand): r2's drv_img_ranges rows; the relabel's LIT names here (__abort_lock, ReInitialize+0x170) were
         11-15 coincidences of value, not the rows' objects *)
      destruct H as [H | H]; [exists (AddrAU.d___stack_chk_guard, addr! (AddrAU.d___stack_chk_guard + 8)) | exists (AddrAU.img_lo, addr! (AddrAU.seg1_lo + 0x1000))];
      (split; [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
                repeat (first [left; reflexivity | right])
              | cbn [fst snd]; lia ])
  | |- forall (a : Z), A_mnPenvA.pv_shad a -> exists iv : Z * Z, _ =>
      (* stdout's buffer region and the R segment: aci rows ([a1115], [a1115]) and ([a1115], [a1115]) *)
      let a := fresh in let H := fresh in intros a H; unfold A_mnPenvA.pv_shad in H;
      cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.RBstdout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rlo
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.r_rhi] in H;
      (* r2 (   , by hand): r2's rows (the 11-15 buffer row end was UNMAPPED by the relabel: r2 has three `buf` symbols) *)
      destruct H as [H | H]; [exists (AddrAU.d_ofl_lock, addr! (AddrAU.d_stdin__buf + 0x38)) | exists (AddrAU.img_lo, addr! (AddrAU.seg1_lo + 0x1000))];
      (split; [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
                repeat (first [left; reflexivity | right])
              | cbn [fst snd]; lia ])
  | |- A_hgetS.hget_siteA_stmt _ _ _ _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgsiteA.hget_siteA; try discJ

  | |- forall (F : _) (d : _) (i : _) (z : _) (ds : _) (pv : _), h_p _ = Some (ZO_def _ _) -> kill_stmtA _ _ _ _ _ _ _ _ _ _ =>
      intros; first [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteL.kill_stmtAH_of_x
                    | apply A_killXS.kill_stmtA_of_x ];
      eapply ZdKillA6.kill_def_A; [try discJ .. | eassumption]
  | |- A_irwStmt.inflateSetDictionary_stmtA _ _ => exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdA.isd_A _ _)
  | |- forall (a : _), RTlsA.RERRNO_A <= a < RTlsA.RERRNO_A + 4 -> alib_w a =>
      (* r25: errno is alib_w's last disjunct *)
      let a := fresh in let Ha := fresh in intros a Ha; unfold alib_w; repeat (first [exact Ha | right])
  | |- 0 < _ /\ _ <= _ => arithJ
  | |- 0 <= _ <= _ => arithJ
  | |- 0 < _ < _ => arithJ
  | |- 0 <= _ => arithJ
  | |- incl _ _ => solve [inclJ]
  (* AU (           ): the r2 AU site statements, one placed Sites/*_r2_proof per head (closeAU draft 5's discAU) *)
  | |- note_siteA_r2.note_siteA_r2_stmt _ _ _ _ => eapply note_siteA_r2_proof.note_siteA_r2_proof; try discJ
  | |- acct_post_r2.acct_post_generic_r2A_stmt _ _ _ _ => eapply acct_post_r2_proof.acct_post_generic_r2A; try discJ
  | |- acct_post_r2.acct_post_rc2_r2A_stmt _ _ _ _ => eapply acct_post_r2_proof.acct_post_rc2_r2A; try discJ
  | |- acct_post_r2.acct_post_clamp_r2A_stmt _ _ _ _ => eapply acct_post_r2_proof.acct_post_clamp_r2A; try discJ
  | |- want_def_siteA_r2.want_def_siteA_r2_stmt3 _ _ _ _ _ => eapply want_def_siteA_r2_proof.want_def_siteA_r2_proof3; try discJ
  | |- want_def_siteA_r2.want_def_siteA_r2_stmt _ _ _ _ _ => eapply want_def_siteA_r2_proof.want_def_siteA_r2_proof; try discJ
  | |- want_inf_siteA_r2.want_inf_siteA_r2_stmt3 _ _ _ _ _ => eapply want_inf_siteA_r2_proof.want_inf_siteA_r2_proof3; try discJ
  | |- want_inf_siteA_r2.want_inf_siteA_r2_stmt _ _ _ _ _ => eapply want_inf_siteA_r2_proof.want_inf_siteA_r2_proof; try discJ
  | |- a2A_call_stmtA_r2.a2A_call_stmtA_r2_stmt _ _ _ _ _ => eapply a2A_call_stmtA_r2_proof.a2A_call_stmtA_r2_proof; try discJ
  | |- deflateTune_siteA_r2.deflateTune_siteA_r2_stmt _ _ _ _ => eapply deflateTune_siteA_r2_proof.deflateTune_siteA_r2_proof; try discJ
  | |- deflateGetDictionary_siteA_r2.deflateGetDictionary_siteA_r2_stmt _ _ _ _ =>
      eapply deflateGetDictionary_siteA_r2_proof.deflateGetDictionary_siteA_r2_proof; try discJ
  | |- report_siteGP_r2.report_siteGP_r2_stmt _ _ _ _ => eapply report_siteGP_r2_proof.report_siteGP_r2_proof; try discJ
  | |- new_stream_siteA_r2.new_stream_siteA_r2_stmt _ _ _ _ _ => eapply new_stream_siteA_r2_proof.new_stream_siteA_r2_proof; try discJ
  | |- inflateReset_siteA_r2.inflateReset_siteA_r2_stmt _ _ _ _ _ => eapply inflateReset_siteA_r2_proof.inflateReset_siteA_r2_proof; try discJ
  | |- inflateReset2_siteA_r2.inflateReset2_siteA_r2_stmt _ _ _ _ _ => eapply inflateReset2_siteA_r2_proof.inflateReset2_siteA_r2_proof; try discJ
  | |- inflateSetDictionary_siteA_r2.inflateSetDictionary_siteA_r2_stmt _ _ _ _ _ =>
      eapply inflateSetDictionary_siteA_r2_proof.inflateSetDictionary_siteA_r2_proof; try discJ
  | |- zalloc_siteA_r2.zalloc_siteA_r2_stmt _ _ _ _ _ => eapply zalloc_siteA_r2_proof.zalloc_siteA_r2_proof; try discJ
  (* the def kill in its x form (ZdKillA6, placed); the inflate kill's AU proof (           ) is unplaced *)
  | |- A_killXS.kill_stmtAx _ _ _ _ _ _ _ => eapply ZdKillA6.kill_def_A; try discJ
  | |- _ => first [ leafJ
                  | solve [intros; assumption]
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiPostU.rdi_sethdr
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiPostU.rdi_init
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiRkU.rdi_reset
                  (* zlib 1.4 (      ,           ): s3's 1.4 statements take their DEQs / range rows as Section
                     hypotheses in the form of s2's DU/Zd/ZdRows14U (ZdReset2A4.DEQ_R14, ZdResetA7.DEQ_RK14: after the
                     flip with ZdHzNewU.KEEP_NOBUF, ZdPrimeA5.DEQ_P14 and RS_P14): the U rows, by name *)
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_reset14_core
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_resetkeep14_tl
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.deq_prime14_core
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRows14U.RS_prime14
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_prime
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiSdU.rdi_setdict
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_msgbA.msgb_A
                  | (intros; eapply ZKillPendA.zkillD_def_addnbA; eassumption)
                  | (intros; eapply ZKillPendA.zkillD_inf_addnbA; eassumption)
                  | (intros; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdKillA6.kill_def_A; first [eassumption | discJ])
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
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsPfA.trepA_new_head_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.srep_infA_ha
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepLawsA.srep_defA_ha
                  | (eapply A_hputLP.PEND_FRAME_A_ok; exact LibRepFullA.rep_lawsA_full)
                  | (eapply A_hputLP.PEND_VM_A_ok; exact LibRepFullA.rep_lawsA_full)
                  | exact A_hputLP.PEND_VM_A_ok
                  | (let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                     exact (GlobInstA.vers_globA m MI (GlobShzTopA.gs_tabTopA m G)))
                  | (let m := fresh in let MI := fresh in let G := fresh in intros m MI G;
                     exact (GlobInstA.ibtab_globA m MI (GlobShzTopA.gs_tabTopA m G)))
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcU2StuckOk.inf_stuck
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2FactsU.car_inflate_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2FactsU.ui_inflate_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2FactsU.ui_init2_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TotU.tot_inflate_u2
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2DtOkU.u2_dt_ok
                  | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2CarInitU.car_init2_u
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec.BudConcA.bud_keep_mutA _ _ _)
                  (*                  , AN UNBUILT LABELLED TRIAL EDITION (the dsk_blk carrier, B2): SpineA's new
                     last hypothesis BKKM, arm 27's model keeps dblk *)
                  | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DslSpec.BlkConcA.blk_keep_mutA _ _ _)
                  | solve [gszJ]
                  (* AU: a goal `forall _, _` (a law with binders): intros, then the dispatch on its conclusion *)
                  | (lazymatch goal with |- forall _, _ => intros; discJ end) ]
  end ].
