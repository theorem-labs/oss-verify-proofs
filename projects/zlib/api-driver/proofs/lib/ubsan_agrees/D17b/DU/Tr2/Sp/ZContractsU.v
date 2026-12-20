(*                      (                        ;                        ; direction         ,                            section
   "ZContractsU"): D17b/DU/Tr2/Sp/ZContractsU.v, module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.ZContractsU = the UBSan
   zlib-CONTRACT RECORD ASSEMBLY at the concrete UBSan representations, the r2 form of the contract part of 11-15
   D17b/DslZlibClosed.v l.150-256 (read in the replay-free          copy                                                       ),
   the UBSan twin of          's ZContractsP. The 11-15 lemma names are kept. Types (   ):       's DU        ports ZdStmtDU
   (        ), ZdStmt2DU (        ), ZiStmtDU (        ), HookU (        ), ZtRepU (        ); D17b/DU/Ck/CkStmtDU (     ).
   Concrete representations, as in 11-15 (l.153-157): srep_def = D17b/DU/Zd/ZdRepU.srep_def, srep_inf = D17b/DU/Zi/ZiRepU.srep_inf,
   trep = Tr2/Sp ZtRepU.trep.
   Premises: only the accepted kinds (    /    ): MALLOC : rmalloc_stmt, FREE : rfree_stmt (11-15 used the proved rmalloc_spec /
   RF_free_spec.rfree_spec_proof in their place).
   OPEN (                rule: a consumed group lemma whose text is not published yet is a Section hypothesis named
   <its 11-15 lemma>_h with its exact Tr2 type; each is replaced by the published text as it lands):
   - (r6: CLOSED) zd_libDU_ok_h: ZD_U = G09 D17b/DU/Zd/ZdLibDU.zd_libDU_ok (        , re-pointed to Tr2/Sp ZtGzU; l0bj);
   - (r6: CLOSED) zd_lib3DU_ok_h: ZD2_U = G09 ZdLib3DUok.zd_lib3DU_ok with its nine rows (ZdPblSmallU.pbl_small0_U /
                     pbl_smallG_U, RDIS = the 5-conj of ZdRdiPostTPU / ZdRdiPostU / ZdRdiRkU (r2 keeps RDI_RESETKEEP),
                     DU.Zd.ZdHzPswU.rdi_params_switch14, ZdParamsU.gsn_okU, DU.Zd.ZdRdiSdU.rdi_setdict, the DC14 rows of
                     DU.Zd.ZdDeqCopy14U / ZdRdiCopy14U;              's closes; 11-15 ZD2_U l.215-225), all BUILT in l0bj;
   - (r5: CLOSED) init2_U_ok_h, prime_U_h, getdict_U_h, mark_U_h: ZI_U is now PROVED by G11 D17b/DU/Zi ZiInit2U.init2_U_ok
                     (at MALLOC / FREE), ZiApiU.prime_U, ZiGetDictU.getdict_U, ZiMarkU.mark_U (all BUILT in       round l0bi;
                     11-15 ZI_U l.226-240);
   - (r8: CLOSED) zi_lib2DU_of_h: ZI2_U = G11 D17b/DU/Zi/ZiLib2U.zi_lib2DU_of (        ) at MALLOC / FREE with G11's
                     ZiSyncU.zi_sync_U_ok (        ) at FREE (11-15 ZI2_U l.241-247), both BUILT in       round l0bn;
   - (r4: CLOSED) ck_libDU_h (G11 D17b/DU/Ck/CkLibDU; for every CkStmtDU {fx} context): CK_U is now PROVED by
                     CkLibDU.ck_libDU_all (BUILT in       by       's whole-cone round l0bh).
   PROVED from a published text: HOOK_ZALLOC_U, HOOK_ZFREE_U by D17b/DU/Zi/HookUProof (      l0r's copy;         's text,
   zalloc_hookU_ok, zfree_hookU_ok, HookUProof l.571-580) at MALLOC / FREE.
   r1 (      , against       round l0r): the representations are local notations, not new definitions (   ); CK_U moved into
   the main Section; ZI2_U added (ZiStmt2DU now built).
   r2 (      ,                ,                            ; the composition's layer I takes the DU librepP instance from here):
   the representation LAWS at the concrete UBSan reps, named as DU Tr2/LibRepP's Section hypotheses (645c3300 l.681-707)
   and as the DU theme proofs' hypotheses, with their exact types:
   - PROVED from placed       texts: trep_frame, trep_fp, trep_arena, trep_cells, trep_begin, trep_t (                         
             ,            , the      port of 11-15 D17b/DU/ZtRepLawsU), SREP_DEF_RDI_P (D17b/DU/Tr2/Sp/LibRepNoWin13
     .srep_def_rdi_U         ,         );
   - PROVED here as projections of the representations' z_stream part ZRepU.zsrep (      ZdRepU / ZiRepU, the destructuring
     G09 / G11 use): SREP_DEF_ZS (= G09 ZdReadU.srep_def_zs_ok ab68b04c), SDC (= ZdLawsU.srep_def_cur_ok), SREP_INF_CUR
     (= ZiLawsU.srep_inf_cur_ok);
   - OPEN (Section LawsOpenU, exact-type hypotheses <theorem>_h until       places the texts): srep_def_frame, srep_def_map,
     SDCF (G09 D17b/DU/Zd/ZdLawsU         , published, over ZdFrameU         ), srep_inf_frame, srep_inf_map,
     SREP_INF_CUR_FRAME (G11 D17b/DU/Zi/ZiLawsU         , published). Each published theorem fits its hypothesis's type: my
         private check src/chk/ChkLawsU.v (never published) applies each lemma to the published theorem over byte-identical
     copies.
   - PROVED from      's ZiRepU.srep_inf (               the DU sites take them): SREP_INF_MSG_P (du/LibRepMsg_r2_proof),
     SREP_INF_TIN (du/inflateSync_site_r2_proof), at those files' exact types;
   - Not here: SREP_DEF_ADLER (               no DU row or site takes it).
   - r3 (      , after       's round l0bb placed them): the six OPEN laws above are now PROVED by exact from      's
     ZdLawsU (srep_def_frame_ok, srep_def_map_ok) and ZiLawsU (srep_inf_frame_ok, srep_inf_map_ok), and SDCF /
     SREP_INF_CUR_FRAME from ZdLawsU.srep_def_cur_frame_ok / ZiLawsU.srep_inf_cur_frame_ok through a 4-line bridge (those
     state the cursor footprint over ZdLawsU.cur_ivl / zs_cur, the theme files over cur_ivlP / zs_curwR: the same cells);
     Section LawsOpenU is gone; ALL DU representation laws of                 are closed here.
   -     fix (        's r39scan       ): hrep / hfp come from the Tr2 copy D17b/DU/Tr2/Sp/ZtHrepU (over Tr2/Sp ZtRepU), not
     the 11-15 D17b/DU/ZtHrepU that r1 loaded;             0 leaks.
   FORCED (R4 /               ): zi_libDU on r2 has no codesused, syncpoint, validate, undermine or resetkeep field, so the
   11-15 ZI_U's five alternatives ZiApiU.codesused_U / syncpoint_U / validate_U / undermine_U and ZiResetU.resetkeep_U are DROPPED
   (and ZiResetRU.reset_U, the 11-15 record's reset field, is not a zi_libDU field on r2 either).
   r4: ZIB_U (ZiBackStmtDU.zib_libDU at ZiBackRepU.brep_infU; l.248-256) STATED, open as zib_libDU_h (both modules BUILT
   in      ). r7: ZIB_U PROVED (G11 ZiBackRepU / ZiBackInitU / ZiBackEndU, G06 J6B.IbFinal6; zib_libDU_h gone), and
   ZIB_bridge / ZIB_site at the site record sites/du/zib_libDP_r2 (      's ARM24_U).     (        l.430; the lead
         ,                ): ZIB_U / ZIB_site carry FunctionalExtensionality.functional_extensionality_dep, INHERITED via
   J6B/IbFinal6.inf_back_U a271fa4e from      's 11-15 library texts (                  over IbFinal6's 711-module cone:
   only non-D17b texts use it: PropExec, Lib/CTree, Spec/CMonad, AllocSim, ExitSim, MmapSim, spec/zmodel; no D17b text,
   and this text adds none); brep_laws_U, inflateBackInit_ok, inflateBackEnd_ok are 13-primitive.
   r8: ZI2_U PROVED (see above).     /       ZI2_U carries functional_extensionality_dep INHERITED from G11's ZiLib2U /
   ZiSyncU (         's INDEX rows: through 11-15 library lemmas only, spec/zmodel/InflateIeq16.SEQ_INFL16G,
   D17b/DslSpec/ZLogCompress.zliftD_ext and HarnessFacts loop lemmas; no D17b/DU text uses extensionality itself);
   this text adds none.
   r9: ZC_U PROVED by G11's ZcLibDU.zc_libDU_of (        , l0bo) at DEF = G09 ZdC1U.c1_rdi rc ZdPblSmallU.pbl_small0_Zc;
   zc_libDU_ok_h gone: the record has NO open hypothesis left (only the accepted premises MALLOC / FREE).
   r4 (      , the     's               relayed by       ): ZC_U is STATED over the site record                             
   .zc_libDU (                  , built in      ), OPEN as zc_libDU_ok_h until G11's ZcLibDU is built (then the field bridge
   to       's Tr2/Sp ZcStmtDU.zc_libDU; ZcLibDU's C1 premise "DEF" is G09's ZdC1U.c1_rdi rc ZdPblSmallU.pbl_small0_Zc).
   Not here (                "What and why"): arms, sers, kills, keep / stage / hput / want sites, GZNUL / ZTINV / LUX. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec.   (* CkStmtDU's {fx : FPState} *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU ZdStmt2DU ZiStmtDU ZiStmt2DU HookU ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtHrepU.   (* r2: the     Tr2 copy (over Tr2/Sp ZtRepU), not 11-15 D17b/DU/ZtHrepU (        's     scan) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiRepU HookUProof.
(* r2: the representation laws (                   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.   (* qualified: the z_stream field offsets *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP ArmStmtP.   (* qualified: fp_strm, fp_blks, ihdr_range, lib_arena *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD.   (* qualified: def_blks, inf_blks *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU ZtRepLawsU LibRepNoWin13.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require LibRepCurDef_r2 LibRepCur_r2_proof.   (* qualified: zs_curwR, cur_ivlP *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLawsU.   (* r3: G09, placed by l0bb *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiLawsU.   (* r3: G11, placed by l0bb *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zc_libDP_r2.   (* r4: qualified: ZC_U's record (site text) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiBackStmtDU ZiBackRepU.   (* r4: qualified: ZIB_U's record *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiBackInitU ZiBackEndU.   (* r7: qualified: ZIB_U's proof (G11, l0bk) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require IbFinal6.   (* r7: qualified: ZIB_U's inflateBack field (G06) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require zib_libDP_r2.   (* r7: qualified: ZIB_site's record (site text) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require CkLibDU.   (* r4: qualified: CK_U's proof (G11, l0bh) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInit2U ZiApiU ZiGetDictU ZiMarkU.   (* r5: qualified: ZI_U's proof (G11, l0bi) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdLibDU ZdLib3DUok ZdPblSmallU ZdParamsU ZdRdiPostTPU ZdRdiRkU.   (* r6: ZD_U / ZD2_U (G09, l0bj) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiPostU ZdRdiSdU ZdDeqCopy14U ZdRdiCopy14U ZdHzPswU.   (* r6: ZD2_U's rows (     ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiLib2U ZiSyncU.   (* r8: qualified: ZI2_U's proof (G11, l0bn) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcLibDU.   (* r9: qualified: ZC_U's proof (G11, l0bo) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdC1U.   (* r9: qualified: ZC_U's DEF (G09 C1,      ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Ck Require CkStmtDU.   (* LAST *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZContractsU () := KReplay.lz_vm "##+XK<9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DU3Tr22Sp8ZiStmtDU8zi_libDU01C;!s}]2Zi6ZiRepU8srep_inf!sub8ZiInit2U:init2_U_ok!tpeApiU7prime_U!stb:ZiGetDictU9getdict!szd7ZiMarkU6mark_U".
Open Scope Z_scope.

(** the concrete UBSan representations (11-15 DslZlibClosed.v l.153-157); notations only (     no definition
    under a new name), so the statements below are over the       constants themselves (         's ZContractsP form) *)
#[local] Notation srep_defU := ZdRepU.srep_def.
#[local] Notation srep_infU := ZiRepU.srep_inf.
#[local] Notation trepU := ZtRepU.trep.
#[local] Notation hrepU := ZtHrepU.hrep.
#[local] Notation hfpU := ZtHrepU.hfp.
#[local] Notation tfpU := ZtRepU.tfp.
#[local] Notation waU := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Mem.wa.

(** ** r2: the representation LAWS at the concrete UBSan representations (               ,                            ), named
    as DU Tr2/LibRepP's Section hypotheses (645c3300 l.681-707) and as the DU theme proofs' hypotheses, at their types *)
(** the six trep laws, from      's D17b/DU/Tr2/Sp/ZtRepLawsU (c250cb21,            ;      port of 11-15 D17b/DU/ZtRepLawsU) *)
Lemma trep_frame : forall (m m' : word -> option byte) t LA HA, trepU m t LA HA ->
    (forall a, tfpU t LA HA a -> m' (waU a) = m (waU a)) -> trepU m' t LA HA.
Proof. exact ZtRepLawsU.trep_frame_ok. Qed.
Lemma trep_fp : forall (m : word -> option byte) t LA HA a, trepU m t LA HA -> tfpU t LA HA a ->
    D17b.DU.Tr2.LibRepP.ihdr_range a \/ in_block (D17b.DU.Tr2.ArmStmtP.lib_arena LA) a.
Proof. exact ZtRepLawsU.trep_fp_ok. Qed.
Lemma trep_arena : forall (m : word -> option byte) t LA HA blk, trepU m t LA HA -> (3 <= length LA)%nat ->
    trepU m t (blk :: LA) HA /\ (forall a, tfpU t (blk :: LA) HA a -> tfpU t LA HA a).
Proof. exact ZtRepLawsU.trep_arena_ok. Qed.
Lemma trep_cells : forall (m : word -> option byte) t LA HA, trepU m t LA HA ->
    exists cs, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cells_size cs = 48%nat
               /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Step.rw_cells psegs m (PDSL_STATICS + 40) cs.
Proof. exact ZtRepLawsU.trep_cells_ok. Qed.
Lemma trep_begin : forall (m : word -> option byte) t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
    zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Step.rw_cells psegs m (PDSL_STATICS + 40)
      [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Step.rw_cells psegs m (A4 + 16)
      [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
    trepU m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
Proof. exact ZtRepLawsU.trep_begin_ok. Qed.
Lemma trep_t : forall (m : word -> option byte) t t' LA HA, trepU m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
    zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trepU m t' LA HA.
Proof. exact ZtRepLawsU.trep_t_ok. Qed.
(** the RDI law (the theme hypothesis SREP_DEF_RDI_P), from      's D17b/DU/Tr2/Sp/LibRepNoWin13.srep_def_rdi_U (        ) *)
Lemma SREP_DEF_RDI_P : forall (m : word -> option byte) L HA pv z ds, srep_defU m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
Proof. exact LibRepNoWin13.srep_def_rdi_U. Qed.
(** the two inflate cell laws the DU sites take (             ): SREP_INF_MSG_P (du/LibRepMsg_r2_proof          l.69, for
    LR_INF_MSG) and SREP_INF_TIN (du/inflateSync_site_r2_proof dee7ba13 l.173), at their exact types (zmsgP_r2 is
    note_msg_siteO_r2's abbreviation of ZRepU.zmsgU). PROVED here from      's ZiRepU.srep_inf itself: its z_stream part is
    ZRepU.zsrep (the destructuring of G11's ZiLawsU.srep_inf_zs_ok), whose msg cell and total_in cell + range these are *)
Lemma SREP_INF_MSG_P : forall (m : word -> option byte) L HA pv z st, srep_infU m L HA pv z st ->
    exists ma, ZRepU.zmsgU (zs_msg z) = Some ma
               /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrU.o_z_stream__msg)
                    [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ma)].
Proof.
  intros m L HA pv z st (s' & _ & S & W & h & ZS & _).
  unfold ZRepU.zsrep, ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & MSG & _). exact MSG.
Qed.
Lemma SREP_INF_TIN : forall (m : word -> option byte) L HA pv z st, srep_infU m L HA pv z st ->
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Step.rw_cells psegs m (pv + AddrU.o_z_stream__total_in)
      [OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (zs_total_in z))] /\ 0 <= zs_total_in z < 2^64.
Proof.
  intros m L HA pv z st (s' & _ & S & W & h & ZS & _).
  unfold ZRepU.zsrep, ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & TIN & _ & _ & _ & _ & _ & RTIN & _). exact (conj TIN RTIN).
Qed.
(** three more projections of the representations' z_stream part ZRepU.zsrep (      ZdRepU / ZiRepU), PROVED here; G09 / G11
    prove the same facts (ZdReadU.srep_def_zs_ok ab68b04c, ZdLawsU.srep_def_cur_ok, ZiLawsU.srep_inf_cur_ok) by the same
    destructuring: SREP_DEF_ZS (11-15 DU/Sp/A6.v:98), SDC (du/LibRepCurDef_r2_proof), SREP_INF_CUR (du/LibRepCur_r2_proof) *)
Lemma SREP_DEF_ZS : forall (m : word -> option byte) L HA pv z ds, srep_defU m L HA pv z ds -> exists S, ZRepU.zsrep m pv S z.
Proof. intros m L HA pv z ds (ds2 & _ & (S & p & gh & ZS & _) & _). exists S. exact ZS. Qed.
Lemma SDC : forall (m : word -> option byte) L HA pv z ds, srep_defU m L HA pv z ds ->
    exists ni ai no ao : word, LibRepCurDef_r2.zs_curwR m pv ni ai no ao.
Proof.
  intros m L HA pv z ds H. destruct (SREP_DEF_ZS m L HA pv z ds H) as (S & ZS).
  unfold ZRepU.zsrep, ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & _) & _).
  exists ni, ai, no, ao. unfold LibRepCurDef_r2.zs_curwR. exact (conj C1 (conj C2 (conj C3 C4))).
Qed.
Lemma SREP_INF_CUR : forall (m : word -> option byte) L HA pv z st, srep_infU m L HA pv z st ->
    exists ni ai no ao : word, LibRepCurDef_r2.zs_curwR m pv ni ai no ao.
Proof.
  intros m L HA pv z st (s' & _ & S & W & h & ZS & _).
  unfold ZRepU.zsrep, ZRepU.zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & _) & _).
  exists ni, ai, no, ao. unfold LibRepCurDef_r2.zs_curwR. exact (conj C1 (conj C2 (conj C3 C4))).
Qed.

(** r3: the six frame / map laws, by exact from      's G09 D17b/DU/Zd/ZdLawsU (88a24f34, over ZdFrameU b00d451b) and G11
                       (        ), placed by       's round l0bb (r2 had them as exact-type hypotheses) *)
Lemma srep_def_frame : forall (m m' : word -> option byte) L HA pv z ds, srep_defU m L HA pv z ds ->
    (forall a, D17b.DU.Tr2.LibRepP.fp_strm pv a \/ D17b.DU.Tr2.LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (waU a) = m (waU a)) -> srep_defU m' L HA pv z ds.
Proof. exact ZdLawsU.srep_def_frame_ok. Qed.
Lemma srep_inf_frame : forall (m m' : word -> option byte) L HA pv z st, srep_infU m L HA pv z st ->
    (forall a, D17b.DU.Tr2.LibRepP.fp_strm pv a \/ D17b.DU.Tr2.LibRepP.fp_blks L (LibInvD.inf_blks st) a -> m' (waU a) = m (waU a)) -> srep_infU m' L HA pv z st.
Proof. exact ZiLawsU.srep_inf_frame_ok. Qed.
Lemma srep_def_map : forall (m : word -> option byte) L L' HA pv z ds, srep_defU m L HA pv z ds ->
    (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_defU m L' HA pv z ds.
Proof. exact ZdLawsU.srep_def_map_ok. Qed.
Lemma srep_inf_map : forall (m : word -> option byte) L L' HA pv z st, srep_infU m L HA pv z st ->
    (forall b, In b (LibInvD.inf_blks st) -> L' b = L b) -> srep_infU m L' HA pv z st.
Proof. exact ZiLawsU.srep_inf_map_ok. Qed.
Lemma SDCF : forall (m m' : word -> option byte) L HA pv z ds, srep_defU m L HA pv z ds ->
    (forall a, (D17b.DU.Tr2.LibRepP.fp_strm pv a /\ ~ LibRepCur_r2_proof.cur_ivlP pv a) \/ D17b.DU.Tr2.LibRepP.fp_blks L (LibInvD.def_blks ds) a ->
               m' (waU a) = m (waU a)) ->
    (exists ni ai no ao : word, LibRepCurDef_r2.zs_curwR m' pv ni ai no ao) -> srep_defU m' L HA pv z ds.
Proof.
  (* ZdLawsU states it over its own cur_ivl / zs_cur: zs_cur has zs_curwR's body; cur_ivl = [pv, pv+12) u [pv+24, pv+36)
     covers cur_ivlP's four cursor fields (next_in 0, avail_in 8, next_out 24, avail_out 32) *)
  intros m m' L HA pv z ds H AG CW.
  apply (ZdLawsU.srep_def_cur_frame_ok m m' L HA pv z ds H).
  - intros a [[FS NC]|FB]; apply AG; [left; split; [exact FS|] | right; exact FB].
    intros CP. apply NC. unfold LibRepCur_r2_proof.cur_ivlP in CP. unfold ZdLawsU.cur_ivl. lia.
  - destruct CW as (ni & ai & no & ao & CW). exists ni, ai, no, ao. exact CW.
Qed.
Lemma SREP_INF_CUR_FRAME : forall (m m' : word -> option byte) L HA pv z st, srep_infU m L HA pv z st ->
    (forall a, (D17b.DU.Tr2.LibRepP.fp_strm pv a /\ ~ LibRepCur_r2_proof.cur_ivlP pv a) \/ D17b.DU.Tr2.LibRepP.fp_blks L (LibInvD.inf_blks st) a ->
               m' (waU a) = m (waU a)) ->
    (exists ni ai no ao : word, LibRepCurDef_r2.zs_curwR m' pv ni ai no ao) -> srep_infU m' L HA pv z st.
Proof.
  (* as SDCF: ZiLawsU states it over ZdLawsU.cur_ivl / zs_cur *)
  intros m m' L HA pv z st H AG CW.
  apply (ZiLawsU.srep_inf_cur_frame_ok m m' L HA pv z st H).
  - intros a [[FS NC]|FB]; apply AG; [left; split; [exact FS|] | right; exact FB].
    intros CP. apply NC. unfold LibRepCur_r2_proof.cur_ivlP in CP. unfold ZdLawsU.cur_ivl. lia.
  - destruct CW as (ni & ai & no & ao & CW). exists ni, ai, no, ao. exact CW.
Qed.

Section ZContractsU.
  Context {rc : runConstT}.
  (** the accepted premises (    /    ) *)
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  (** r9: no open hypothesis is left; every field below is proved from       texts (at MALLOC / FREE where its
      proof uses them) *)

  (** 11-15 l.202-203 *)
  Lemma ZD_U : ZdStmtDU.zd_libDU srep_defU trepU.
  Proof. exact (ZdLibDU.zd_libDU_ok rc). Qed.   (* r6: G09 ZdLibDU         , BUILT in       round l0bj *)

  (** 11-15 l.215-225 (the rows enter with ZdLib3DUok's published text) *)
  Lemma ZD2_U : ZdStmt2DU.zd_lib2DU srep_defU trepU.
  Proof.   (* r6: G09 ZdLib3DUok with its nine rows (             's closes, checked by reading; all BUILT in l0bj) *)
    eapply ZdLib3DUok.zd_lib3DU_ok;
      first [ exact ZdPblSmallU.pbl_small0_U | exact ZdPblSmallU.pbl_smallG_U
            | exact (conj ZdRdiPostTPU.rdi_tune (conj ZdRdiPostU.rdi_sethdr (conj ZdRdiRkU.rdi_resetkeep
                       (conj ZdRdiRkU.rdi_reset ZdRdiPostTPU.rdi_prime))))
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdHzPswU.rdi_params_switch14
            | exact ZdParamsU.gsn_okU
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiSdU.rdi_setdict
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
            | exact OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip ].
  Qed.

  (** 11-15 l.226-240, without the five unlinked alternatives (FORCED) *)
  Lemma ZI_U : ZiStmtDU.zi_libDU srep_infU.
  Proof.   (* r5: PROVED by G11's texts, BUILT in       round l0bi *)
    ltac2:(KReplay.run1z (kr_t_ZContractsU ()) [] "###yg0000p,2rcg001Gg002V!s5$p,6MALLOCp,4FREEO3g003i!sB$O1g0057!s2,6K!s2&O6o").
Qed.

  (** 11-15 l.241-247: the second inflate record at the gz_header representation ZtHrepU.hrep / hfp.
      r8: PROVED by G11's ZiLib2U.zi_lib2DU_of (        ) with ZiSyncU.zi_sync_U_ok (        ), BUILT in       round l0bn *)
  Lemma ZI2_U : @ZiStmt2DU.zi_lib2DU rc srep_infU hrepU hfpU.
  Proof. exact (@ZiLib2U.zi_lib2DU_of rc MALLOC FREE (@ZiSyncU.zi_sync_U_ok rc FREE)). Qed.

  (**         's HookUProof l.571-580 at the accepted premises *)
  Lemma HOOK_ZALLOC_U : forall garb : Z -> Z -> Z, HookU.zalloc_hookU garb.
  Proof. intros garb. exact (HookUProof.zalloc_hookU_ok garb MALLOC). Qed.
  Lemma HOOK_ZFREE_U : forall garb : Z -> Z -> Z, HookU.zfree_hookU garb.
  Proof. intros garb. exact (HookUProof.zfree_hookU_ok garb FREE). Qed.

  (** the checksum record: r4 PROVED by G11's D17b/DU/Ck/CkLibDU.ck_libDU_all (BUILT in      , round l0bh) *)
  Lemma CK_U : forall fx : ubsan_agrees.PropExec.FPState, @CkStmtDU.ck_libDU fx.
  Proof. intros fx. exact (CkLibDU.ck_libDU_all fx). Qed.

  (** r4: the compress record (11-15 DslZlibClosed ZC_U), over the site's record                                      
      (                  ; the     's               via       ). r9: PROVED by G11's ZcLibDU.zc_libDU_of (        , BUILT
      in       round l0bo) at its one premise DEF = G09's ZdC1U.c1_rdi rc ZdPblSmallU.pbl_small0_Zc (C1; exact type,
                          );       's Tr2/Sp ZcStmtDU.zc_libDU and the site's record have identical field texts, so the
      four fields carry over *)
  Lemma ZC_U : @zc_libDP_r2.zc_libDU rc.
  Proof.
    destruct (@ZcLibDU.zc_libDU_of rc (ZdC1U.c1_rdi rc ZdPblSmallU.pbl_small0_Zc)) as [c2 u2 c u].
    exact (zc_libDP_r2.mkZcLibDU c2 u2 c u).
  Qed.

  (** the inflateBack record (11-15 l.248-256): r7 PROVED by G11's ZiBackRepU.brep_laws_U (        ),
      ZiBackInitU.inflateBackInit_ok (        ) at MALLOC, ZiBackEndU.inflateBackEnd_ok (        ) at FREE and G06's
      J6B.IbFinal6.inf_back_U (        ), all BUILT in       (l0bk);           's argument-level check        *)
  Lemma ZIB_U : @ZiBackStmtDU.zib_libDU rc ZiBackRepU.brep_infU.
  Proof.
    constructor;
      first [ exact ZiBackRepU.brep_laws_U | exact (ZiBackInitU.inflateBackInit_ok MALLOC)
            | exact IbFinal6.inf_back_U | exact (ZiBackEndU.inflateBackEnd_ok FREE) ].
  Qed.

  (** r7 (             , for ARM24_U): ZIB_U at the SITE record                               (the same record text in
      the site's module), ZContractsP r4's ZIB_bridge / ZIB_site form *)
  Lemma ZIB_bridge : @ZiBackStmtDU.zib_libDU rc ZiBackRepU.brep_infU ->
                     @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt rc.
  Proof.
    intros [l i b e].
    exact (@OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.mkZibLibDU rc
             OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.brep_infU l i b e).
  Qed.
  Lemma ZIB_site : @OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.zib_libDP_r2.zib_libDP_r2_stmt rc.
  Proof. exact (ZIB_bridge ZIB_U). Qed.
End ZContractsU.
