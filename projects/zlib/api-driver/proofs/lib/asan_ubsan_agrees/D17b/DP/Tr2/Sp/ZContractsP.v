(* FUNEXT (    /     ): this file INHERITS FunctionalExtensionality.functional_extensionality_dep through FOUR records,
   while its own text adds none: ZI_SYNC_P (ZiSyncP.zi_sync_P_ok; from ZiSync14P l.110), ZI_INFL_P
   (ZiInflCloseP.inflate_stmtP_ok, b60e2f57), ZIB_P and so ZIB_site (its back field J6BP/IbFinal9p.inf_back_P_ok,
   4538a4f9) and ZC_P (ZcLibDP.zc_libDP_of, 4dc1c675, from r2a's DU/Zc/ZcU2DtOkU l.43; its DEF term ZdC1P.c1p_ok shows the
   13 primitives only). Every other contract lemma shows the 13 kernel primitives only (          's run pa2 over      
   l0bn,       ; my check files agree).
                        r5c (r5b =         ): + ZI_GH_P, the full ZiStmt2DP.inflateGetHeader_stmtP at the concrete
   representations, as the site infhdr_siteO_r2_proof's Hypothesis ZI_GH states it (                         's ARM18_P
   needs it), by `exact ZiGhP.zi_gh_P2`: r2's full statement already has P2's two premises (see ZI_GH_P).
                        r5b (r5a =         ), over       's round l0bm: ZD2_P and ZC_DEF_P CLOSED, no premise left:
     ZD2_P := G08's ZdLib3DPok.zd_lib3DP_ok (        ) at its nine rows, OrigPlainArmsO l.198-210 word for word at r2's
       paths (ZdPblSmallP, D17b/DU/Zd ZdRdiPostTPU / ZdRdiRkU, DU/Zd ZdRdiPostU / ZdRdiSdU / ZdHzPswU / ZdDeqCopy14U /
       ZdRdiCopy14U, ZdParamsP);
     ZC_DEF_P := G08's ZdC1P.c1p_ok (54650325) at ZdPblSmallP / ZdRdiProjP / ZdRdiBsP (OrigPlainArmsO l.217-219); ZC_P with it.
   zd_lib3DP_ok_h and c1p_ok_h are gone: the only Section premises left are MALLOC and FREE (   ).
                        r5a (r4 =         ), over       's round l0bl (the     's priority               's              
   r6 closes the whole plain ARM side with ZD_P and ZD2_P):
     ZD_P := G08's ZdLibDP.zd_libDP_ok rc (f85fe210, built in l0bl): CLOSED, no premise left; ZD_INIT2_P its projection;
     ZC_P := ZC_bridge (G10's ZcLibDP.zc_libDP_of rc ZC_DEF_P) (4dc1c675, built in l0bl): zc_libDP_of_h is gone; ZC_P now
       rests on ZC_DEF_P alone.
   OPEN (2): zd_lib3DP_ok_h (ZD2_P) and c1p_ok_h (ZC_DEF_P). G08's ZdLib3DPok / ZdC1P / ZdPblSmallP / ZdDeflUnionP are
   .v only after l0bl (their import ZdLib2DP was stopped in l0bl,              ) and are l0bm targets; the published
   forms (OrigPlainArmsO l.198-210 / l.217-219 at r2's paths) are in the comments of ZD2_P and ZC_DEF_P.
                        r4 (r3 =         ), over       's whole-cone rounds l0bh / l0bi / l0bj / l0bk:
   CLOSED over the group texts       now builds (11-15 call lines):
     G10, built in l0bh: ZiInit2P (init2_P_ok, ZI_P / ZI_INIT2_P), ZiInitP (init__P2_ok, ZI_INIT__P), ZiGetDictP
       (getdict_P, ZI_P), ZiCopyClosedP (zi_copy_P_closed, ZI_COPY_P), CkLibP (ck_libP, CK_P);
     G10, built in l0bj: ZiInflCloseP (inflate_stmtP_ok, ZI_INFL_P), ZiBackInitP (inflateBackInit_ok, ZIB_P),
       ZiBackEndP (inflateBackEnd_ok, ZIB_P), ZiGhP (zi_gh_P2, ZI_GH_P2);
     G10, built in l0bk: ZiResetRP (reset_P, ZI_RESET_P), ZiReset2PProof (zi_reset2P_ok, ZI_RESET2_P), ZiSetdictPProof
       (zi_setdictP_ok, ZI_SD_P), ZiSyncP (zi_sync_P_ok, ZI_SYNC_P);
     G08, built in l0bk: ZdCopyClosedP (copy_closedP at the three DC14 rows of      's       ZdDeqCopy14U /
       ZdRdiCopy14U: ZD_COPY_P, the spec's route, no longer through ZD2_P);
     G05, built in l0bi: J6BP/IbFinal9p (inf_back_P_ok, ZIB_P's back field). ZIB_P is CLOSED (all four fields).
   NEW: ZC_P over the plain SITE's record zc_libDP_r2.zc_libDP (the     's               via       ) by ZC_bridge (field
     by field from      's      D17b/DP/Zc/ZcStmtDP record; all four fields convert), open zc_libDP_of_h (G10's ZcLibDP);
     ZC_DEF_P (deflate at ZcRep0P.srep_def_zc0P: ZcLibDP's one hypothesis DEF), open c1p_ok_h (G08's ZdC1P);
     ZIB_site : the census site zib_libDP_r2's statement (         ;                ) by ZIB_bridge from ZIB_P, over
     the      ZiBackStmtDP 4f5cf05d;
     ZI_GH_P2 : G10's ZiGhP.inflateGetHeader_stmtP2 (11-15's P2 form; its type text builds since l0bj).
   PRINT ASSUMPTIONS (   , recorded): the 13 kernel primitives, plus FunctionalExtensionality.functional_extensionality_dep
     in ZI_INFL_P, ZI_SYNC_P, ZIB_P and ZIB_site only. It is inherited from      's 11-15 texts: D17b/DP/Zi/ZiInflCloseP
     b60e2f57 (ZI_INFL_P), D17b/DP/Zi/ZiSync14P l.110 (ZI_SYNC_P, as          's INDEX records) and D17b/J6BP/IbFinal9p
     4538a4f9 (ZIB_P's back field; the other three fields' lemmas show the 13 primitives in the check). This file's own
     text adds no funext; the records above carry it (see FUNEXT at the top). r5a: ZC_P too, through ZcLibDP (         's
     record: r2a's 11-15 DU/Zc/ZcU2DtOkU l.43).
   STILL OPEN after l0bk (      holds the texts as .v only, or not at all): G08's ZdLibDP (zd_libDP_ok_h), ZdLib3DPok
     (zd_lib3DP_ok_h), ZdC1P (c1p_ok_h); G10's ZcLibDP (zc_libDP_of_h).
                        r3 (r2 =         ): TWO G10 FIELDS CLOSED over          's published texts that        built in
   round l0be: ZiApiP          (prime_P) and ZiMarkP          (mark_P); the hypotheses prime_P_h and mark_P_h are gone,
   ZI_P takes their 11-15 call lines. ZiInit2P 70267999, ZiInitP 6f908201, ZiGetDictP 643889eb and ZiCopyClosedP
            are published too but not built in       yet (their cone base texts are placed after         's
                     ,              ): init2_P_ok_h, init__P2_ok_h, getdict_P_h, zi_copy_P_closed_h stay open.
                        r2 (r1 =         ): + THE 19 PLAIN SECTION LAWS, CLOSED, at the concrete representations
   (                     ,                                     ): srep_def_frame, srep_inf_frame, srep_def_map,
   srep_inf_map, trep_frame, trep_fp, trep_arena, trep_cells, trep_begin, trep_t (Tr2/LibRepP's Section laws) and SDC,
   SDCF, SREP_DEF_ZS_P, SREP_DEF_ADLER_P, SREP_DEF_RDI_P, SREP_INF_CUR, SREP_INF_CUR_FRAME, SREP_INF_MSG_P, SREP_INF_TIN_P
   (the walks' stream laws), each by name from      's ZdLawsP / ZiLawsP /                   /                     ; and + ZIB_P.        placed G10's     re-points                                  and
   ZiBackRepP          in      , so ZIB_P is stated here over       alone (the private chk/ZibCheckP.v of r1 is retired):
   its laws field is ZiBackRepP.brep_laws_P; its other three fields are open (inflateBackInit_ok_h, inf_back_P_ok_h,
   inflateBackEnd_ok_h). inflateBackEnd_stmtP takes no representation. NOTE (               ): G10's ZiBackStmtDP
   a53d9d2b still imports the 11-15 DslSpec ArmStmtP;           republishes it (imports only, same statements), so ZIB_P
   is rebuilt, not edited, when        places the SUPERSEDES.
   r2 also fixes an     leak of r1 (        's r39scan,       ): hrep / hfp are Tr2/Sp/ZtHrepP's, not D17b/DP/ZtHrepP's.
                        r1 (r0 =         ): over       l0r. HOOK_ZALLOC_P / HOOK_ZFREE_P now take         's
   HookPProof          itself (l0r placed it at                      ): the two hook hypotheses of r0 are gone.
   ZIB_P is stated and checked privately over G10's published ZiBackStmtDP          / ZiBackRepP         
   (chk/ZibCheckP.v); it comes into this file when        places those two texts.
                        r0: ZContractsP, the plain zlib contract records at the concrete representations, on r2.
   Direction:         ,                            r1 (             's assignment of       ). The UBSan twin is
            's D17b/DU/Tr2/Sp/ZContractsU.v, in the same form.

   WHAT: the contract part of two 11-15 texts, at the Tr2 record and field types of RULING     
     D17b/DslZlibClosed.v l.258-380 (the P half) and D17b/DP/OrigPlainArmsO.v l.194-282 and l.369-386.
   Read from       's replay-free copies (                                     , 0 stored-replay lines).
   Left out (other seats hold them): the arms O_arm*, the serializers, the destructors KILL_*, the keep / stage /
   hput / want sites, GZNUL / ZTINV / LUX.

   TYPES (     , read only): Tr2/Sp ZdStmtDP         , ZdStmt2DP         , ZiStmtDP         , ZiStmt2DP         ,
   HookP be490d47, ZtRepP b7e237ef; D17b/DP/Ck/CkStmtDP (the r2a path, G10's text).
   REPRESENTATIONS, as in 11-15 (DslZlibClosed l.259-263): srep_def = DP/Zd/ZdRepP.srep_def, srep_inf =
   DP/Zi/ZiRepP.srep_inf, trep = Tr2/Sp/ZtRepP.trep, hrep / hfp = Tr2/Sp/ZtHrepP.hrep / hfp (r2: THE copy,    ;
   r0 / r1 named the 11-15 D17b/DP/ZtHrepP, flagged by         's r39scan       ).

   PREMISES: MALLOC : rmalloc_stmt and FREE : rfree_stmt (RULING    ). The other Section hypotheses are the
   OPEN fields: each one is the conclusion of one group lemma that is not published on r2 yet. Its name is that
   lemma's 11-15 name with the suffix _h; its type is the exact Tr2 field type at the representations above, after
   the 11-15 call discharges that lemma's own premises (MALLOC / FREE / the laws). When the group text is published,
   the hypothesis goes and the lemma's proof becomes the 11-15 line given in its comment.
   OPEN at r4 (4):
     G08                zd_libDP_ok_h (ZD_P; ZdLibDP f85fe210, in       .v only), zd_lib3DP_ok_h (ZD2_P; ZdLib3DPok
       a6dd86e5, in       .v only), c1p_ok_h (ZC_DEF_P; ZdC1P.c1p_ok, ZdC1P 54650325, in       .v only).
     G10            zc_libDP_of_h (ZcLibDP         , published       , not placed: its proof is
       `ZcLibDP.zc_libDP_of rc c1p_ok_h`, i.e. ZC_P = ZC_bridge (zc_libDP_of rc ZC_DEF_P); it carries funext_dep from
       the 11-15 DU/Zc/ZcU2DtOkU,    ).
   CONSUMED (published, in      ): G10's ZiBackRepP          (brep_laws_P); r3: G10's ZiApiP          (prime_P), ZiMarkP         
     (mark_P); r4: the texts in the r4 lines above.
   CONSUMED (published, in      ): Z0         's D17b/DP/Zi/HookPProof          (zalloc_hookP_ok, zfree_hookP_ok).

   FORCED (R4,               ): r2's zi_libDP has 4 fields (zi_init2, zi_prime, zi_getdict, zi_mark). ZI_P drops
   the 11-15 constructor alternatives ZiApiP.codesused_P, syncpoint_P, validate_P, undermine_P and
   ZiResetP.resetkeep_P (r2 links no such entry point), and ZiResetRP.reset_P (on r2 the reset field is
   ZiStmt2DP.zi_lib2DP's zi2_reset: ZI_RESET_P below gives it alone).
   NO zi_lib2DP RECORD on the plain side (spec): its fields are given one by one; the getheader field exists in
   11-15 only in ZiGhP's weaker P2 form.

   NAMES: the 11-15 lemma names. ZD_COPY_P is OrigPlainArmsO's ZD_COPY_O (l.369), named as the spec table names
   it; ZC_bridge / ZIB_bridge / ZIB_site are r2's (the site records). *)
(* the vocabulary prelude of Tr2/Sp/ZiStmt2DP 1ed58f32 (the law statements below speak it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState DeflateState GzHeader.
Import -(notations) ZIface InflateState DeflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (* lib_arena, qualified only (Tr2/Sp/ZtRepLawsP's) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
(* the law texts (     , built): ZdLawsP         , ZiLawsP         , Tr2/Sp/ZtRepLawsP         , Tr2/Sp/LibRepNoWin13          *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepLawsP LibRepNoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      THE copy (           's port over Tr2/Sp/ZtRepP), not D17b/DP/ZtHrepP *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP HookPProof ZiBackStmtDP ZiBackRepP.
(* r3: G10's published contract-field texts placed by        in l0be (         ,                     l.28-39) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiApiP ZiMarkP.
(* r4: the rest of G10's first field texts, built by       's whole-cone round l0bh (      ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInit2P ZiInitP ZiGetDictP ZiCopyClosedP.
(* r4: the G10 texts        built in l0bj *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflCloseP ZiBackInitP ZiBackEndP ZiGhP.
(* r4: the G10 texts        built in l0bk (      ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiResetRP ZiReset2PProof ZiSetdictPProof ZiSyncP.
(* r4: G08's ZdCopyClosedP (l0bk) and its three DC14 rows, r2a's DU/Zd texts unchanged (                       cite      ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdCopyClosedP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqCopy14U ZdRdiCopy14U.
(* r5: G08's ZdLibDP and G10's ZcLibDP, built by        in l0bl (ZdLib3DPok / ZdC1P / ZdPblSmallP / ZdDeflUnionP are
   still .v only after l0bl: ZD2_P and ZC_DEF_P stay open) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLibDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcLibDP.
(* r5b: G08's ZdLib3DPok / ZdC1P (l0bm) and the texts of their discharge lines (OrigPlainArmsO l.198-219) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLib3DPok ZdC1P ZdPblSmallP ZdParamsP ZdRdiProjP ZdRdiBsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiPostTPU ZdRdiRkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiPostU ZdRdiSdU ZdHzPswU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkLibP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcRep0P.
(* r4: G05's inflateBack proof, built by        in l0bi (     's J6BP/IbFinal9p         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbFinal9p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP.
(* r4: ZC (the     's               via       ): the plain SITE's record (         's                          , a premise
   of the DONE rows P_A01 / P_A02) from      's                 D17b/DP/Zc/ZcStmtDP record (G10's ZcLibDP proves it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zc_libDP_r2.
(* r4: the plain census site zib_libDP_r2 (         ; it restates ZiBackStmtDP / ZiBackRepP in its own module) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require zib_libDP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP HookP ZdStmtDP ZdStmt2DP ZiStmtDP ZiStmt2DP.
Open Scope Z_scope.

(* the concrete representations, as DslZlibClosed l.259-263 names them (abbreviations only: the statements below
   are over the       constants themselves) *)
#[local] Abbreviation srep_defP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRepP.srep_def.
#[local] Abbreviation srep_infP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiRepP.srep_inf.
#[local] Abbreviation trepP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.trep.
#[local] Abbreviation tfpP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepP.tfp.
#[local] Abbreviation hrepP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hrep.
#[local] Abbreviation hfpP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtHrepP.hfp.

(** * THE 19 PLAIN SECTION LAWS at the concrete representations, CLOSED (                     ;                            
    c01deb89). Each lemma has the name and the shape of the Section hypothesis it discharges: the ten laws of      's
    Tr2/LibRepP          (l.641-666) and the nine stream laws of the walks (11-15 P_dparams.v l.320-329,
    P_infpushO.v l.994-1001, P_dresetO.v l.132-135, word for word). Proofs: the       theorems by name. *)

(* Tr2/LibRepP's ten *)
Lemma srep_def_frame : forall m m' L HA pv z ds, srep_defP m L HA pv z ds ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_defP m' L HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_frame_ok. Qed.
Lemma srep_inf_frame : forall m m' L HA pv z st, srep_infP m L HA pv z st ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_infP m' L HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_frame_ok. Qed.
Lemma srep_def_map : forall m L L' HA pv z ds, srep_defP m L HA pv z ds ->
    (forall b, In b (def_blks ds) -> L' b = L b) -> srep_defP m L' HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_map_ok. Qed.
Lemma srep_inf_map : forall m L L' HA pv z st, srep_infP m L HA pv z st ->
    (forall b, In b (inf_blks st) -> L' b = L b) -> srep_infP m L' HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_map_ok. Qed.
Lemma trep_frame : forall m m' t LA HA, trepP m t LA HA ->
    (forall a, tfpP t LA HA a -> m' (wa a) = m (wa a)) -> trepP m' t LA HA.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_frame_ok. Qed.
Lemma trep_fp : forall m t LA HA a, trepP m t LA HA -> tfpP t LA HA a ->
    ihdr_range a \/ in_block (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.ArmStmtP.lib_arena LA) a.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_fp_ok. Qed.
Lemma trep_arena : forall m t LA HA blk, trepP m t LA HA -> (3 <= length LA)%nat ->
    trepP m t (blk :: LA) HA /\ (forall a, tfpP t (blk :: LA) HA a -> tfpP t LA HA a).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_arena_ok. Qed.
Lemma trep_cells : forall m t LA HA, trepP m t LA HA ->
    exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_cells_ok. Qed.
Lemma trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
    zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
    rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trepP m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_begin_ok. Qed.
Lemma trep_t : forall m t t' LA HA, trepP m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
    zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trepP m t' LA HA.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZtRepLawsP.trep_t_ok. Qed.

(* the walks' nine stream laws *)
Lemma SDC : forall m L HA pv z ds, srep_defP m L HA pv z ds ->
    exists ni ai no ao : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_cur_ok. Qed.
Lemma SDCF : forall m m' L HA pv z ds, srep_defP m L HA pv z ds ->
    (forall a, (fp_strm pv a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepLawsP.cur_ivlP pv a) \/ fp_blks L (def_blks ds) a ->
       m' (wa a) = m (wa a)) ->
    (exists ni ai no ao : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
    srep_defP m' L HA pv z ds.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_cur_frame_ok. Qed.
Lemma SREP_DEF_ZS_P : forall m L HA pv z ds, srep_defP m L HA pv z ds ->
    exists S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepP.zsrep m pv S z.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_zs_ok. Qed.
Lemma SREP_DEF_ADLER_P : forall m L HA pv z ds, srep_defP m L HA pv z ds ->
    rw_cells psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))]
    /\ 0 <= zs_adler z < 2^64.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLawsP.srep_def_adler_ok. Qed.
Lemma SREP_DEF_RDI_P : forall m L HA pv z ds, srep_defP m L HA pv z ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiDefU.dsk_rdi ds z.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.LibRepNoWin13.srep_def_rdi_P. Qed.
Lemma SREP_INF_CUR : forall m L HA pv z st, srep_infP m L HA pv z st ->
    exists ni ai no ao : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_cur_ok. Qed.
Lemma SREP_INF_CUR_FRAME : forall m m' L HA pv z st, srep_infP m L HA pv z st ->
    (forall a, (fp_strm pv a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepLawsP.cur_ivlP pv a) \/ fp_blks L (inf_blks st) a ->
       m' (wa a) = m (wa a)) ->
    (exists ni ai no ao : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
    srep_infP m' L HA pv z st.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_cur_frame_ok. Qed.
Lemma SREP_INF_MSG_P : forall m L HA pv z st, srep_infP m L HA pv z st ->
    exists ma, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.zmsgP (zs_msg z) = Some ma
               /\ rw_cells psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)].
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_msg_ok. Qed.
Lemma SREP_INF_TIN_P : forall m L HA pv z st, srep_infP m L HA pv z st ->
    rw_cells psegs m (pv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.AddrP.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))]
    /\ 0 <= zs_total_in z < 2^64.
Proof. exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiLawsP.srep_inf_tin_ok. Qed.

Section ZContractsP.
  Context {rc : runConstT}.

  (** the accepted premises (   ) *)
  Hypothesis MALLOC : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_iface.rmalloc_stmt rc.
  Hypothesis FREE : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_iface.rfree_stmt rc.

  (** the OPEN fields, one per unpublished group lemma (header) *)

  (** * the deflate records (G08) *)

  (** ZD: the first deflate record (DslZlibClosed l.297-298, OrigPlainArmsO l.225-226).
      Published form: exact (ZdLibDP.zd_libDP_ok rc). *)
  Lemma ZD_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.zd_libDP rc srep_defP trepP.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdLibDP.zd_libDP_ok rc). Qed.

  (** ZD2: the second deflate record (DslZlibClosed l.301-311, OrigPlainArmsO l.196-211).
      Published form (OrigPlainArmsO l.198-210 at r2's paths; once        builds ZdLib3DPok / ZdPblSmallP / ZdDeflUnionP):
        eapply (@D17b.DP.Zd.ZdLib3DPok.zd_lib3DP_ok rc); first [ exact D17b.DP.Zd.ZdPblSmallP.pbl_small0_P
          | exact D17b.DP.Zd.ZdPblSmallP.pbl_smallG_P | exact (conj D17b.DU.Zd.ZdRdiPostTPU.rdi_tune
              (conj DU.Zd.ZdRdiPostU.rdi_sethdr (conj D17b.DU.Zd.ZdRdiRkU.rdi_resetkeep (conj D17b.DU.Zd.ZdRdiRkU.rdi_reset
                 D17b.DU.Zd.ZdRdiPostTPU.rdi_prime))))
          | exact D17b.DP.Zd.ZdParamsP.gsn_okP | exact DU.Zd.ZdRdiSdU.rdi_setdict | exact DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
          | exact DU.Zd.ZdRdiCopy14U.rdi_dcpy14 | exact DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
          | exact DU.Zd.ZdHzPswU.rdi_params_switch14 ]. *)
  Lemma ZD2_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.zd_lib2DP rc srep_defP trepP.
  Proof.   (* OrigPlainArmsO l.198-210, word for word at r2's paths *)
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

  (** ZD_INIT2: the first field of ZD (OrigPlainArmsO l.385-386, word for word) *)
  Lemma ZD_INIT2_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP.deflateInit2_stmtP rc srep_defP.
  Proof. destruct ZD_P as [I2 _ _]. exact I2. Qed.

  (** ZD_COPY: the last field of ZD2 (OrigPlainArmsO l.369-370 ZD_COPY_O, word for word) *)
  Lemma ZD_COPY_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.deflateCopy_stmtP rc srep_defP.
  Proof.   (* r4: the spec's route, G08's ZdCopyClosedP at the three DC14 rows (11-15 ZD2_P's hypotheses), not ZD2_P *)
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdCopyClosedP.copy_closedP rc
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip).
  Qed.

  (** * the inflate record and fields (G10) *)

  (** ZI: the inflate record (DslZlibClosed l.313-327, OrigPlainArmsO l.229-243), its 4 r2 fields (header: FORCED).
      Published form: constructor; first [ eapply ZiInit2P.init2_P_ok | eapply ZiApiP.prime_P
        | eapply ZiGetDictP.getdict_P | eapply ZiMarkP.mark_P ]; first [ exact MALLOC | exact FREE ]. *)
  Lemma ZI_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP.zi_libDP rc srep_infP.
  Proof.
    constructor;
      first [ eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiInit2P.init2_P_ok rc)
            | eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiApiP.prime_P rc)
            | eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiGetDictP.getdict_P rc)
            | eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiMarkP.mark_P rc) ];
      first [ exact MALLOC | exact FREE ].
  Qed.

  (** ZI_INIT2 (OrigPlainArmsO l.246-247). Published form: eapply ZiInit2P.init2_P_ok; first [ exact MALLOC | exact FREE ]. *)
  Lemma ZI_INIT2_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmtDP.inflateInit2_stmtP rc srep_infP.
  Proof. eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiInit2P.init2_P_ok rc); first [ exact MALLOC | exact FREE ]. Qed.

  (** ZI_INIT_ (DslZlibClosed l.347-348, OrigPlainArmsO l.250-251). Published form:
      exact (@ZiInitP.init__P2_ok rc MALLOC). *)
  Lemma ZI_INIT__P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateInit__stmtP rc srep_infP.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiInitP.init__P2_ok rc MALLOC). Qed.

  (** ZI_RESET (DslZlibClosed l.364-367, OrigPlainArmsO l.253-254). Published form:
      exact (@ZiResetRP.reset_P rc FREE). *)
  Lemma ZI_RESET_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateReset_stmtP rc srep_infP.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiResetRP.reset_P rc FREE). Qed.

  (** ZI_RESET2 (DslZlibClosed l.369-370, OrigPlainArmsO l.256-257). Published form:
      eapply (@ZiReset2PProof.zi_reset2P_ok rc); first [ exact MALLOC | exact FREE ]. *)
  Lemma ZI_RESET2_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateReset2_stmtP rc srep_infP.
  Proof. eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiReset2PProof.zi_reset2P_ok rc); first [ exact MALLOC | exact FREE ]. Qed.

  (** ZI_SYNC (DslZlibClosed l.353-357, OrigPlainArmsO l.259-260). Published form:
      exact (@ZiSyncP.zi_sync_P_ok rc FREE). *)
  Lemma ZI_SYNC_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateSync_stmtP rc srep_infP.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncP.zi_sync_P_ok rc FREE). Qed.

  (** CK: the checksum record (DslZlibClosed l.360-361, OrigPlainArmsO l.262-263). Published form:
      intros fx. exact (@CkLibP.ck_libP fx). *)
  Lemma CK_P : forall fx, @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck.CkStmtDP.ck_libDP fx.
  Proof. intros fx. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck.CkLibP.ck_libP fx). Qed.

  (** ZI_SD (DslZlibClosed l.372-373, OrigPlainArmsO l.265-266). Published form:
      eapply (@ZiSetdictPProof.zi_setdictP_ok rc); first [ exact MALLOC | exact FREE | exact CK_P ]. *)
  Lemma ZI_SD_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateSetDictionary_stmtP rc srep_infP.
  Proof.
    eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSetdictPProof.zi_setdictP_ok rc);
      first [ exact MALLOC | exact FREE | exact CK_P ].
  Qed.

  (** ZI_INFL: inflate itself (the spec's row; 11-15 ZiInflCloseP.v:17, cited by OrigPlainArmsO's O_arm20).
      Published form: exact (@ZiInflCloseP.inflate_stmtP_ok rc). *)
  Lemma ZI_INFL_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflate_stmtP rc srep_infP hrepP hfpP.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiInflCloseP.inflate_stmtP_ok rc). Qed.

  (** ZI_COPY (DslZlibClosed l.328). Published form: exact (ZiCopyClosedP.zi_copy_P_closed rc). *)
  Lemma ZI_COPY_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateCopy_stmtP rc srep_infP.
  Proof. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiCopyClosedP.zi_copy_P_closed rc). Qed.

  (** ZI_GH_P2: inflateGetHeader in 11-15's weaker P2 form (the spec's row; 11-15 ZiGhP.zi_gh_P2, cited by
      OrigPlainArmsO's O_arm18): G10's ZiGhP defines the statement itself (stmtP2 = ZiStmt2DP's inflateGetHeader_stmtP
      at srep_inf / hrep / hfp plus the header-block and ranges-apart premises). Its type text is built since l0bj. *)
  Lemma ZI_GH_P2 : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiGhP.inflateGetHeader_stmtP2 rc.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiGhP.zi_gh_P2 rc). Qed.

  (** ZI_GH_P (r5c;              ,           's ARM18_P): the site infhdr_siteO_r2_proof's Hypothesis ZI_GH word for word,
      ZiStmt2DP.inflateGetHeader_stmtP at srep_inf := ZiRepP.srep_inf, ZtHrepP.hrep, ZtHrepP.hfp. r2's Tr2/Sp ZiStmt2DP
      (l.302-318) already carries the header-block and ranges-apart premises ((a), (b): ZiStmt2DP r7b's order, hrep, the
      footprint, (a), (b)), which are exactly ZiGhP's stmtP2 premises; so ZiGhP's own plan (its header, r2: "the top binds
      ZI_GH_P by `exact ZiGhP.zi_gh_P2`") holds: the two statements convert. *)
  Lemma ZI_GH_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZiStmt2DP.inflateGetHeader_stmtP rc srep_infP hrepP hfpP.
  Proof. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiGhP.zi_gh_P2 rc). Qed.

  (** ZC: the compress / uncompress record (DslZlibClosed l.376-380; OrigPlainArmsO l.281-282 ZC_O), STATED over the
      plain site's record zc_libDP_r2.zc_libDP (the     's              ). There is no Tr2/Sp ZcStmtDP: G10's ZcLibDP proves
           's                 D17b/DP/Zc/ZcStmtDP.zc_libDP, and ZC_bridge carries it field by field (the     's       
      form). r5: ZC_P := ZC_bridge (ZcLibDP.zc_libDP_of rc ZC_DEF_P), over G10's ZcLibDP 4dc1c675 (built in l0bl). *)
  (** ZC_DEF: ZC's one hypothesis, deflate at the zc hooks (OrigPlainArmsO l.214-220, the mover's DslZlibClosed l.375-376;
      on r2 it is ZcLibDP's Section hypothesis DEF,                 ). Statable since l0bh placed G10's ZcRep0P          
      Published form (OrigPlainArmsO l.217-219 at r2's paths; once        builds ZdC1P / ZdPblSmallP):
        eapply (@D17b.DP.Zd.ZdC1P.c1p_ok rc); first [ exact D17b.DP.Zd.ZdPblSmallP.pbl_small0_ZcP
          | exact D17b.DP.Zd.ZdRdiProjP.mi0_zcP | exact D17b.DP.Zd.ZdRdiBsP.bslibv0_zcP ]. *)
  Lemma ZC_DEF_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmt2DP.deflate_stmtP rc
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).
  Proof.   (* OrigPlainArmsO l.217-219, word for word at r2's paths *)
    eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdC1P.c1p_ok rc);
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdPblSmallP.pbl_small0_ZcP
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRdiProjP.mi0_zcP
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdRdiBsP.bslibv0_zcP ].
  Qed.
  Lemma ZC_bridge : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcStmtDP.zc_libDP rc ->
      @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zc_libDP_r2.zc_libDP rc.
  Proof.
    intros [c2 u2 c u]. exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zc_libDP_r2.mkZcLibDP rc c2 u2 c u).
  Qed.
  Lemma ZC_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zc_libDP_r2.zc_libDP rc.
  Proof. exact (ZC_bridge (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc.ZcLibDP.zc_libDP_of rc ZC_DEF_P)). Qed.

  (** ZIB: the inflateBack record (DslZlibClosed l.329-337, OrigPlainArmsO l.270-278). The laws field is G10's
      published ZiBackRepP.brep_laws_P. Published form: constructor; first [ eapply ZiBackRepP.brep_laws_P
        | eapply ZiBackInitP.inflateBackInit_ok | eapply J6BP.IbFinal9p.inf_back_P_ok
        | eapply ZiBackEndP.inflateBackEnd_ok ]; first [ exact MALLOC | exact FREE ]. *)
  Lemma ZIB_P : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackStmtDP.zib_libDP rc
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackRepP.brep_infP.
  Proof.
    constructor;
      first [ eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackRepP.brep_laws_P
            | eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackInitP.inflateBackInit_ok rc)
            | eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbFinal9p.inf_back_P_ok rc)
            | eapply (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackEndP.inflateBackEnd_ok rc) ];
      first [ exact MALLOC | exact FREE ].
  Qed.

  (** ZIB at the census site (               ): the site zib_libDP_r2 restates ZiBackStmtDP's and ZiBackRepP's names
      in its own module, so ZIB_P reaches it by a field-by-field bridge (the ZC pattern). It converts only over the     
      ZiBackStmtDP 4f5cf05d (whose prelro_cells0 is Tr2 ArmStmtP's, as the site's). *)
  Lemma ZIB_bridge : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackStmtDP.zib_libDP rc
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiBackRepP.brep_infP ->
                     @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt rc.
  Proof.
    intros [l i b e].
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zib_libDP_r2.mkZibLibDP rc
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zib_libDP_r2.brep_infP l i b e).
  Qed.
  Lemma ZIB_site : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt rc.
  Proof. exact (ZIB_bridge ZIB_P). Qed.

  (** * the two hook contracts (Z0:         's HookPProof 0d493b08, its Section Discharge l.560-575) *)
  Lemma HOOK_ZALLOC_P : forall garb : Z -> Z -> Z,
      @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.HookP.zalloc_hookP rc garb.
  Proof.
    intros garb. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.HookPProof.zalloc_hookP_ok. exact MALLOC.
  Qed.

  Lemma HOOK_ZFREE_P : forall garb : Z -> Z -> Z,
      @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.HookP.zfree_hookP rc garb.
  Proof.
    intros garb. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.HookPProof.zfree_hookP_ok. exact FREE.
  Qed.
End ZContractsP.
