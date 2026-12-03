(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 3 border Require(s) re-pointed at the twin's D17b/ texts, 2 full-path use(s) of shared modules that leave the cone written at the twin's path, 7 line(s) changed; nothing else differs *)
(* b6 DRAFT, UNBUILT, A HOLDER: the WALK part of the both twin of                    under the split by name; the text below is the ASan template's walk with the both names and is to be re-walked on the both image *)
(* reloc14 678e8c1ab93f95caa65678b0aee20e94 *)
(* RE-STATEMENT r2 (         ,           ,              ,            's scope of       ): the theorem now proves          's AU
   SITE STATEMENT Sites/want_def_siteA_r2 EDITION 2 (        ; edition 1          was too weak, see below) in place of the
   11-15 A_wdsiteS.want_def_siteA_stmt (not ported: the AU statement is its r2 form,     one copy). What the r2 statement
   changes, and what this proof does for it (everything else is the 11-15 proof, renamed):
   - the call's sp is ac_sp F itself (r2 inlines dsl_step): no caller frame cells (11-15: flo ++ C8 hv0 :: fhi at sp, with
     the frame-size / sp mod 16 / slot-alignment premises). The proof names ac_sp F `sp` (remember .. eqn:FSZ), so the
     11-15 arithmetic runs on FSZ : sp = ac_sp F; SP16 / SPLO are derived from actx_siteA; the frame transports (FRM2 ..
     FRMN) and the stk_release steps over the frame cells are gone (stk at sp IS stk at ac_sp F); dsl_hput (HPUTL) takes
     want_def's own frame alone as the caller cells;
   - hn = 0 or hn = ac_s1 F + A_SCR4, a word of target_run's REAL frame ABOVE ac_sp F, with its cell, its zero shadow, and
     hn + 8 <= al_top / <= ac_ab F (edition 2: want_def tests hn's shadow byte at want_def+0x6c .. +0x78 before `*hn = n`,
     report call at +0x23c; my gap report of       ). The hn word and its shadow byte reach each store through presFA over
     winVA (A_hnslotA.hn_cell_keepA / hn_sh_keepA); the store is closed by A_hnslotA.minvc_hnA (MemInvAc) and presFA_hnA
     (11-15: the warmA window of A_minvA.minvc_close_armA / presF_armA, which allows the stack below ac_sp F only);
   - the post: presFA over hnWinA F hn (11-15: winVA F), and the hn clause `hn <> 0 -> exists w', rw_cells m' hn [C8 w']
     /\ (w' = wz hnv on a found stream)` in place of the frame cells with hv';
   - dsl_note: Sites.note_siteA_r2 (placed; "renames only" of 11-15 A_nsiteS) for NOTE_L and its names;
   - new_stream:          's AU statement Sites.new_stream_siteA_r2 as the Section hypothesis NEWS (                    a
     site statement as a hypothesis, as the arms do), in place of the 11-15 kit lemma A_newstreamSA.new_stream_siteA;
     A_sitesAW and A_newstreamF are no longer required (no name of theirs was used). *)
(*         (           the want_def site, WD_TAIL;           ): the proof of A_wdsiteS.want_def_siteA_stmt (r2) at
   the library representation LibRepA.librepA, the instance the arms run at. It replays pc-inflate's A_wisiteA
   (want_inf's, its twin) line for line where the two functions agree. want_def's walk is A_wdsegA, packaged at the
   stack level in A_wdwalkA. Its calls:
   - dsl_hget: A_hgetA.dsl_hget_specA (machine), against the model's hget by ArmKitM1A.hget_sim;
   - dsl_zalloc(V, 112): A_sitesA.zalloc_siteA;
   - deflateInit2_: A_d2wStmt.deflateInit2_stmtA r1 (Section hypothesis D2W, the form (i) whole call), the invariant
     re-closed at the call by        's A_pendGA.minvc_close_callA_fpk and after it by A_pendCloseA (plain_closeA on a
     failed create, pend_closeA on a good one);
   - dsl_note: A_nsiteS.note_siteA_stmt (NOTE_L,       's) at librepA on a failed create, and the OPENED
     A_nsiteSo.note_siteAo_stmt (NOTE_PO) at A_hputLS.librepPendA on a good one, so that dsl_hput runs at the arena list
     the callers' writability is stated over;
   - dsl_hput of the new stream: A_hputLS.hput_siteLA_stmt (HPUTL, pc-inflate's), the pending representation
     introduced by A_hputLS.PEND_INTRO_A; then the store of n to *hn (wd_put0A / wd_putNA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Strings.String.
Import (notations) Stdlib.Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM1A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2.   (*            was Sp.A_nsiteS *)
(*            the statement proved (was Sp.A_wdsiteS):          's edition 3          (additive over ed.2         ),
   placed by        in l0bo *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdsegA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdsegAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdwalkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_wdwalkAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hputLS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendCloseA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_nsiteSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require U_zlinesD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_note.   (* DU NAMES: sdecZ_length, image-free (11-15 U_fr_note's) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetAW.   (* walk-split re-point: the lemma lives in the W text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require new_stream_siteA_r2.   (*            was Sp.A_sitesAW, Sp.A_newstreamSA, Sp.A_newstreamF *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.   (*            the note's V cells (note_siteA_r2's names) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ASpKit A_hnslotA.   (*            presFA's laws, the shadow band; the hn store above ac_sp F *)
(* b6: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_wdsiteA.
(* the non-walk half's Local Coercion, declared here again (a Local one does not pass through a Require) *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.

Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

Section WdsiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation LIBP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.librepPendA srep_defA srep_infA trepA tfpA).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the runtime contract dsl_zalloc's zeroing runs *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** the library's laws at librepA (LibRepInstA proves them for the concrete representations) *)
  Hypothesis LAWS : lib_lawsA LIB hp.
  (** the representations' own laws (LibRepInstA.rep_lawsA_inst): the library before the new stream's grant is kept
      at one header map (LibRepAP's lrx_* laws), which PEND_INTRO_A needs (pc-inflate's A_wisiteA REPL) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  (** the image ranges and globals' shadow (A_ksiteA's) *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the calls' contracts *)
  Hypothesis D2W : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  (** the library's deflate streams are ZdRepA's (A_d2wStmt's post names it; the arms' instance sets srep_defA to it,
      so an arm discharges this by the identity) *)
  Hypothesis SREP_D : forall m L HA pv z ds,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds -> srep_defA m L HA pv z ds.
  Hypothesis NOTE_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.
  (**           (r2): new_stream's AU site (         's statement; 11-15: the kit lemma A_newstreamSA.new_stream_siteA) *)
  Hypothesis NEWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.new_stream_siteA_r2.new_stream_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  (** the note before dsl_hput: OPENED (      's A_nsiteSo, FIT       ), so dsl_hput runs at the arena list the
      callers' writability is stated over *)
  Hypothesis NOTE_PO : forall o pv n nb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_siteAo_stmt (LIBP o pv n nb) hp AI glob_shzA.
  Hypothesis HPUTL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.hput_siteLA_stmt srep_defA srep_infA trepA tfpA
                       hp AI glob_shzA ZKD ZKI.
  Hypothesis PINTRO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_INTRO_A srep_defA srep_infA trepA tfpA.
  Hypothesis PFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_FRAME_A srep_defA srep_infA trepA tfpA.
  Hypothesis PVM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.PEND_VM_A srep_defA srep_infA trepA tfpA.
  (** the zalloc hook's image cells are client ranges (A_hookStmt's premise; pc-inflate's A_wisiteA HOOK_CI) *)
  Hypothesis HOOK_CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the version string "1.3.1" deflateInit2_ checks: its first byte and its shadow byte (                  from the
      asan_globals rows through GlobShzA.glob_okA; pc-inflate's A_wisiteA VERS) *)
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (* the non-walk half's lemmas that were stated inside its Section, with that Section's variables and hypotheses *)
  #[local] Abbreviation minvo_closeWD :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.minvo_closeWD srep_defA srep_infA trepA tfpA hp AI glob_shzA
       LAWS GS_FRAME ACI_FILE ACI_BUF).
  #[local] Abbreviation wd_minvo_swap :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_minvo_swap hp AI glob_shzA).
  #[local] Abbreviation wd_blk_apart_in2 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_blk_apart_in2 AI).
  #[local] Abbreviation wd_blk_apart_new := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_blk_apart_new AI).
  #[local] Abbreviation wd_libx_munch :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_libx_munch srep_defA srep_infA trepA tfpA REPL).
  #[local] Abbreviation wd_glob_keep :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_glob_keep AI glob_shzA GS_FRAME).
  #[local] Abbreviation wd_choices5A := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_choices5A hp).

  (** r2 ED.3 (                  ,            's gap): hn's shadow byte in the post. presFA over V's window keeps it
      (aclientA's last clause at a' = hn, a stack word at or above ac_sp F outside V) ... *)
  Lemma wd_hnsh_presA : forall F (m m' : mem) hn,
    actx_siteA F -> presFA AI F (winVA F) m m' -> ac_sp F <= hn -> hn + 8 <= 2 ^ 47 ->
    m' (Mem.wa (shadow_of hn)) = m (Mem.wa (shadow_of hn))
    /\ (wview psegs m (Mem.wa (shadow_of hn)) <> None -> wview psegs m' (Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros F m m' hn AOK PR H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA F AOK) as VB.
    pose proof (@ATOP_lo rc) as AL. pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band hn ltac:(lia)) as (SB1 & SB2).
    unfold HIGHMEM_LO in SB2.
    apply PR; [unfold SHB in *; lia|].
    right; right; right; right. exists hn. split; [left; lia|]. split; [unfold winVA; lia| reflexivity].
  Qed.

  (** ... and the 8-byte store to hn does not touch it (the shadow lies below HIGHMEM_LO, hn above) *)
  Lemma wd_hnsh_storeA : forall (m m' : mem) hn,
    munch [(hn, hn + 8)] m m' -> wmono psegs m m' -> HIGHMEM_LO <= hn -> hn + 8 <= 2 ^ 47 ->
    m' (Mem.wa (shadow_of hn)) = m (Mem.wa (shadow_of hn))
    /\ (wview psegs m (Mem.wa (shadow_of hn)) <> None -> wview psegs m' (Mem.wa (shadow_of hn)) <> None).
  Proof.
    intros m m' hn MU WM H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.shadow_band hn ltac:(unfold HIGHMEM_LO in H1; lia))
      as (SB1 & SB2).
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by (unfold SHB, HIGHMEM_LO in *; lia). cbn [outside]. split; [| exact I].
    unfold HIGHMEM_LO in *. lia.
  Qed.

  (** the two composed over a stretch m -> mX (presFA) and the store mX -> m' *)
  Lemma wd_hnsh_trans : forall (m mX m' : mem) a,
    (m' (Mem.wa a) = mX (Mem.wa a) /\ (wview psegs mX (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (mX (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs mX (Mem.wa a) <> None)) ->
    m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
  Proof. intros m mX m' a [E1 W1] [E2 W2]. split; [congruence| auto]. Qed.

  (**      Qed split (         ,           ): wd_failA from the note call on (dsl_note at the library, rc != Z_OK: return 0, the post) as its own lemma wd_note_tailA. Generated by             's
                              from a Show dump at the cut (premises = every context entry, in context order, with
      its name); a let-bound name of the caller is a plain variable with its equation (x : T) (Ex : x = body),
      passed eq_refl at the call (a let-binder form hung the caller's Qed when the caller's own lets came from
      its statement, w35 / w36); the dump's decimal image values written back as AddrAU names / hex. *)
  Lemma wd_note_tailA :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (hn : Z)
      (x1 : word)
      (x8 : word)
      (x9 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (PLP : 0 < zlength (d_prog d))
      (ROOM : arm_room d)
      (sp : Z)
      (FSZ : sp = ac_sp F)
      (S1SP : ac_s1 F = sp)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F + 536 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (TOP : ac_sp F <= ABase.al_top (ac_L F))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (VIM : AddrAU.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (AL : 0x7fff7f800000 <= ATOP)
      (AH : ATOP <= 0x7fffff800000)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp)
      (HNF : () -> hn = 0 \/ hn <> 0 /\ sp <= hn /\ hn + 8 <= ac_ab F /\ hn + 8 <= ABase.al_top (ac_L F) /\ hn mod 8 = 0 /\ (exists w0 : word, rw_cells psegs m hn [C8 w0]) /\ u8ro psegs m (hn ≫ 3 + SHB) [Z_to_bv 8 0])
      (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (d1 : DS)
      (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1))
      (KPg : d_prog d1 = d_prog d)
      (KCf : d_cfg d1 = d_cfg d)
      (KFe : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KAr : d_arena d1 = d_arena d)
      (KBl : d_blocks d1 = d_blocks d)
      (KSc : d_sched32 d1 = d_sched32 d)
      (KAn : d_alloc_n d1 = d_alloc_n d)
      (KOb : d_out_bytes d1 = d_out_bytes d)
      (KOw : d_out_written d1 = d_out_written d)
      (KDg : d_digest d1 = d_digest d)
      (KTe : d_terse d1 = d_terse d)
      (KLv : d_live d1 = d_live d)
      (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None)
      (VT : V_A F + 648 <= ATOP)
      (VIMA : AddrAU.img_hi <= V_A F)
      (PLP' : 0 < mv_prog_len c)
      (ZV : zu64 (V_A F))
      (ZH : zu64 hn)
      (DJF : forall A n : Z, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      (ALv : V_A F mod 8 = 0)
      (VPv : 0 < V_A F)
      (VBv : V_A F + 648 <= 2 ^ 64)
      (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c)
      (PCFEv : mv_pc c <= mv_frame_end c)
      (FEPLv : mv_frame_end c <= mv_prog_len c)
      (PPv : 0 < mv_prog c)
      (SEPv : mv_prog c + mv_prog_len c <= V_A F \/ V_A F + 648 <= mv_prog c)
      (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (PBLO : mv_prog c + mv_prog_len c <= ATOP)
      (LOA : 0x7fff7f800000 <= sp + -96)
      (ED1 : d1 = (u8DA d).2)
      (PCFE : d_pc d <= d_fe d)
      (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F)
      (j2 : list byte)
      (s2 : PStateA)
      (RNG2 : footprint)
      (m3 : mem)
      (p : aptrA)
      (A : Z)
      (LIVE : new_stream_siteA_r2.DSt.d_live d1 + (16 + 112) <= 4194304)
      (d2 : DS)
      (Ed2 : d2 = A_zallocA.zgrantA d1 p (16 + 112))
      (q : Z)
      (Eq : q = A + 16)
      (SOE3 : new_stream_siteA_r2.ZS.MA.psa_so s2 = new_stream_siteA_r2.ZS.MA.psa_so s)
      (PR03 : presFA AI F (winVA F) m m3)
      (WR03 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None)
      (c2 : vmc)
      (Ec2 : c2 = A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112))
      (d5 : DS)
      (Ed5 : d5 = (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).2)
      (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2))
      (W5 : vm_wf d5)
      (D5 : dinv d5)
      (K5p : d_prog d5 = d_prog d2)
      (K5c : d_cfg d5 = d_cfg d2)
      (K5f : d_fe d5 = d_fe d2)
      (K5h : d_h d5 = d_h d2)
      (K5t : d_t d5 = d_t d2)
      (K5a : d_arena d5 = d_arena d2)
      (K5b : d_blocks d5 = d_blocks d2)
      (K5s : d_sched32 d5 = d_sched32 d2)
      (K5n : d_alloc_n d5 = d_alloc_n d2)
      (K5o : d_out_bytes d5 = d_out_bytes d2)
      (K5w : d_out_written d5 = d_out_written d2)
      (K5g : d_digest d5 = d_digest d2)
      (K5r : d_terse d5 = d_terse d2)
      (K5l : d_live d5 = d_live d2)
      (LV : Z)
      (E__LV : LV = A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)))
      (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV)
      (WB : Z)
      (E__WB : WB = A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)))
      (EWB : ZArmsGen.wb_of (if (8 + Z.of_N (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).1 =? 8) && negb ((A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).1 =? 0)%N then 9 else 8 + Z.of_N (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).1) (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).1 = WB)
      (ML : Z)
      (E__ML : ML = A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)))
      (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML)
      (ST : Z)
      (E__ST : ST = A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)))
      (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST)
      (BK : AddrAU.img_hi <= A /\ A + (16 + 112) <= 0x7fff7000 \/ 0x10007fff8000 <= A /\ A + (16 + 112) <= ATOP)
      (BN0 : 0 <= 16 + 112)
      (BTOP : A + (16 + 112) <= ATOP)
      (B16 : A mod 16 = 0)
      (PLP2 : 0 < zlength (d_prog d2))
      (VIMA3 : AddrAU.img_hi <= V_A F)
      (PLP3 : 0 < mv_prog_len c2)
      (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F)
      (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64)
      (m5 : mem)
      (FW35 : Forall (fun iv : Z * Z => AddrAU.img_hi <= iv.1) [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)])
      (FS35 : Forall (fun iv : Z * Z => iv.2 <= SHB \/ SHB + 2 ^ 44 <= iv.1) [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)])
      (VS5 : exists vk : Z, u8ro psegs m5 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256)
      (RLV : -1 <= LV <= 9)
      (RWB : -16 <= WB <= 32)
      (RML : 1 <= ML <= 9)
      (RST : 0 <= ST <= 4)
      (AN5 : d_alloc_n d5 = d_alloc_n d)
      (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5))
      (OB : forall b : ablk3, In b (ac_lb F ++ LA ++ LBL) -> (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b) /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b) /\ ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP)
      (OUT35 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ A_DSLC_LO <= a < A_DSLC_HI \/ (exists a' : Z, (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a') -> outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)] a)
      (HAo : Z -> option Z)
      (HL4 : (4 <= length LA)%nat)
      (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
      (SDF : SREP_DEF_FRAME_A srep_defA)
      (SIF : SREP_INF_FRAME_A srep_infA)
      (TRF : TREP_FRAME_A trepA tfpA)
      (TFP : TREP_FP_A trepA tfpA)
      (TRA : TREP_ARENA_A trepA tfpA)
      (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (ESP : bv_unsigned (wz (sp + -96)) = sp + -96)
      (zr : ZRet)
      (d6 : DS)
      (s3 : PStateA)
      (RNG3 : footprint)
      (FPLEI : AFpZone.fpk (ac_L F) RNG2 RNG3)
      (u0 : word)
      (u1 : word)
      (u2 : word)
      (b7 : word)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (FRI : bvmap 5 word)
      (fcI : bv 32)
      (mI : mem)
      (FRM0I : frm0 fcI)
      (EDI : d6 = sd_alloc_n (sd_blocks d5 (d_blocks d5)) (d_alloc_n d6))
      (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5)
      (NBI : forall b : N, In b (map fst (@nil (N * (aptrA * Z)))) -> d_alloc_n d5 <= Z.of_N b < d_alloc_n d6)
      (HPI : AHEAPa (ac_L F) RNG3 (psa_m s3) (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ [] ++ LBL) ++ ac_fk F) mI)
      (SOI : psa_so s3 = psa_so s2)
      (AEFI : aef_cells psegs PAEF_BLOCK PAEF_EXT mI d6)
      (MII : mem_inv psegs mI)
      (RTI : RtCellsA.rt_cellsA mI)
      (STI : stk psegs mI (ac_lo F) (sp + -96))
      (KEEPI : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) (bv_unsigned (wz (sp + -96))) a -> ~ A_d2wStmt.d2wX q a -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31)
      (RCN : zr_rc zr <> Z_OK)
      (MSG : (exists ma : Z, ZdRepA.zmsg_defA (zs_msg (zr_strm zr)) ma /\ rw_cells psegs mI (q + 48) [C8 (wz ma)]) /\ (zs_msg (zr_strm zr) = MSG_NULL \/ zs_msg (zr_strm zr) = MSG_ERR Z_MEM_ERROR))
      (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3)
      (KST : forall a : Z, sp + -96 <= a < 2 ^ 47 -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24))
      (NXA : forall a : Z, A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648 \/ A_hookStmt.hook_XA a -> ~ aclientA AI F (winVA F) a)
      (NXS : forall a : Z, sp + -96 - 16 <= a < sp + -96 -> ~ aclientA AI F (winVA F) a)
      (PR35 : presFA AI F (winVA F) m3 m5)
      (PRI5 : presFA AI F (winVA F) m5 mI)
      (WR0I : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs mI (wa a) <> None)
      (MF05 : mfA 0 d d5)
      (OB5 : d_out_bytes d5 = d_out_bytes d)
      (AN5x : 0 <= d_alloc_n d5 /\ d_alloc_n d5 + 5 < 2 ^ 31)
      (PC5 : d_pc d5 <= d_fe d5)
      (LVM : forall (HA : Z -> option Z) (m0 : mem) (e e' : DS) (ps : list Z) (LA0 LBL0 : list ablk3), librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA -> d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e -> librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA)
      (FIa : d_arena d6 = d_arena d5)
      (FIt : d_t d6 = d_t d5)
      (FIp : d_prog d6 = d_prog d5)
      (FIc : d_cfg d6 = d_cfg d5)
      (FIh : d_h d6 = d_h d5)
      (FIb : d_blocks d6 = d_blocks d5)
      (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
      (WFI : vm_wf d6)
      (MOI : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv)
      (MCI : MemInvAc LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2))
      (OBI : d_out_bytes d6 = d_out_bytes d),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (fun (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => implMDA RNG' (ret None r.2) s' (fun (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ want_def_siteA_r2.wdA_postA3 LIB hp AI glob_shzA F d m LA hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrAU.d___str__83) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz WB) (wz LV) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrAU.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM sp FSZ S1SP RA2 ALO ALS AAB AB47 TOP VFK VIM VAB AL AH SP16 SPLO HNF FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV ZH DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE d2 Ed2 q Eq SOE3 PR03 WR03 c2 Ec2 d5 Ed5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV E__LV ELV WB E__WB EWB ML E__ML EML ST E__ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 VQ QBAND m5 FW35 FS35 VS5 RLV RWB RML RST AN5 IDS5 OB OUT35 HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI FRM0I EDI DAN NBI HPI SOI AEFI MII RTI STI KEEPI RCR RCN MSG FPLEt KST FRWI NXA NXS PR35 PRI5 WR0I MF05 OB5 AN5x PC5 LVM FIa FIt FIp FIc FIh FIb RELI WFI MOI MCI OBI.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
          { eapply (NOTE_L F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl
                      (wd_lineW LV WB ML ST (zr_rc zr))
                      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i LV;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i WB;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i ML;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i ST;
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                      AddrAU.d___str__83 (sp + -96) []);
              [ exact AOK
              | fpAk FPLEt; [ exact FP]
              | exact MCI | exact SF0 | exact SF3
              | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; clear - SPLO; lia
              | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
              | clear - SP16; Z.div_mod_to_equations; lia
              | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
                clear - SPLO ALS ALO AL FSZ AAB AB47; lia
              | vm_compute; reflexivity
              | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app];
                refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA];
                (split; [clear - RLV RWB RML RST RCR; lia
                        | rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply wd_mod64_mod32])
              | unfold wd_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlinesD.zline_want_def;
                clear - RLV RWB RML RST RCR; lia
              | vm_compute; reflexivity
              | apply wd_line_lenW
              | apply wd_line_bytesW
              | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
              | exact FRM0I ]. }
          cbv beta. intros [u dN] sN RNGN msN [FPLEN NP].
          destruct NP as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                          & -> & FRM0N & EDN & MCN & PRN & MUN & WMN & KPN).
          cbn [snd] in EDN, MCN |- *. subst dN.
          fptr_as FPLEt FPLEN FPLEtN.
          pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGN _ sN mN _) MCN) as (LAn & LBLn & errvn & MON).
          pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKN & _).
          destruct (stk_split psegs mN (ac_lo F) (sp + -96) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [STN _].
          assert (FRWN : rw_cells psegs mN (sp + -96)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRWI|]. intros x Hx.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq;
              [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
          cbv beta iota.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
          (* ==== rc != Z_OK: return 0 (A_wdwalkAW.wd_rcbadA) ==== *)
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_rcbadA RNGN x1 (wz (ac_gp F)) (wz RATP_A)
                    x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRN fcN sp (V_A F) hn (ac_lo F)).
          all: lazymatch goal with
               | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
               | |- bv_unsigned _ <> 0 =>
                   rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2^64); unfold Z_OK in RCN;
                   intros E0; apply RCN; clear - E0 RCR; Z.div_mod_to_equations; lia
               | |- zu64 _ => first [exact ZV | exact ZH]
               | |- stk _ _ _ _ => exact STN
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ =>
                   rngkx FPLEtN FSTKk
               | |- _ => first [ (exists j2; exact FRWN) | (clear - ALS SPLO ALO AL FSZ AAB AB47; lia)
                               | (first [assumption | lia]) ]
               end.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
          split; [exact FPLEtN|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.wdA_postA3. rewrite <- FSZ.
          exists n0, n1, n2, na1, na2, na3, na4, na5, na6, na7, n3, n4, n5, n6, FRN, fcN, mN. eexists. exists 0.
          split; [reflexivity|]. split; [exact FRM0N|].
          split; [exact MCN|].
          assert (PRmN : presFA AI F (winVA F) m mN).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5| exact PRN]. }
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken; [exact PRmN| intros a X; left; exact X]|].
          assert (HLN : zlength (wd_lineW LV WB ML ST (zr_rc zr)) <= 239) by (pose proof (wd_line_lenW LV WB ML ST (zr_rc zr)); lia).
          assert (DI6 : dinv d6).
          { rewrite EDI. apply wd_dinv_alloc; [exact D5| clear - DAN AN5x; lia|].
            apply (wd_ids_ok_grow [] _ (d_alloc_n d5)); [exact IDS5| intros b []| constructor| clear - DAN; lia]. }
          assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite EDI; exact PC5).
          split.
          { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv true _ d6 HLN
                     ltac:(rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia)
                     DI6). }
          split.
          { assert (M56 : mfA 5 d5 d6) by (rewrite EDI; apply wd_mfA_alloc; [zcst| exact PC5| exact DAN]).
            assert (M6N : mfA 1 d6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wd_lineW LV WB ML ST (zr_rc zr)) d6))
              by exact (wd_mfA_of_mf 1 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf true _ d6 HLN PC6)).
            assert (M5N : mfA 6 d5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true (wd_lineW LV WB ML ST (zr_rc zr)) d6)).
            { eapply wd_mfA_join; [exact (wd_mfA_mono 5 6 _ _ M56 ltac:(zcst))| exact (wd_mfA_mono 1 6 _ _ M6N ltac:(zcst))| |].
              - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true (wd_lineW LV WB ML ST (zr_rc zr)) d6)
                  as (_ & _ & _ & _ & _ & _ & _ & AN & _). exact AN.
              - rewrite EDI. reflexivity. }
            change 6 with (0 + 6). eapply wd_mfA_transW; [exact MF05| exact M5N| zcst| zcst]. }
          split; [intros a Ha HB W; apply WMN; exact (WR0I a Ha HB W)|].
          (* r2: hn's word as the arm left it, carried by presFA over winVA *)
          split.
          { intros HNZ. destruct (HNF tt) as [HN0|(_ & HL & HAB & HTP & H8 & (w0 & HC0) & _)]; [exfalso; exact (HNZ HN0)|].
            exists w0. split; [| exact I].
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI);
              [exact AOK| exact PRmN| clear - HL FSZ; lia| clear - HAB AB47; lia| exact HC0]. }
          (* ED.3: hn's shadow byte, kept by presFA over winVA *)
          split.
          { intros HNZ. destruct (HNF tt) as [HN0|(_ & HL & HAB & _)]; [exfalso; exact (HNZ HN0)|].
            eapply wd_hnsh_presA; [exact AOK| exact PRmN| clear - HL FSZ; lia| clear - HAB AB47; lia]. }
          reflexivity.
  Qed.


  (**      Qed split (         ,           ): the deflateInit2_ failure path (note at the library, return 0) of want_def_siteA as its own lemma wd_failA. Generated by
                  's                         from a Show dump at the cut (premises = the context entries the tail
      uses, in context order, with their names; the main proof's let-bound names stay lets, in the statement);
      the dump's decimal image values written back as AddrAU names / the 11-15 ASan layout hex. *)
  Lemma wd_failA :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (hn : Z)
      (x1 : word)
      (x8 : word)
      (x9 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (PLP : 0 < zlength (d_prog d))
      (ROOM : arm_room d)
      (sp : Z)
      (FSZ : sp = ac_sp F)
      (S1SP : ac_s1 F = sp)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F + 536 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (TOP : ac_sp F <= ABase.al_top (ac_L F))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (VIM : AddrAU.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (AL : 0x7fff7f800000 <= ATOP)
      (AH : ATOP <= 0x7fffff800000)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp)
      (HNF : () -> hn = 0 \/ hn <> 0 /\ sp <= hn /\ hn + 8 <= ac_ab F /\ hn + 8 <= ABase.al_top (ac_L F) /\ hn mod 8 = 0 /\ (exists w0 : word, rw_cells psegs m hn [C8 w0]) /\ u8ro psegs m (hn ≫ 3 + SHB) [Z_to_bv 8 0])
      (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (d1 : DS)
      (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1))
      (KPg : d_prog d1 = d_prog d)
      (KCf : d_cfg d1 = d_cfg d)
      (KFe : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KAr : d_arena d1 = d_arena d)
      (KBl : d_blocks d1 = d_blocks d)
      (KSc : d_sched32 d1 = d_sched32 d)
      (KAn : d_alloc_n d1 = d_alloc_n d)
      (KOb : d_out_bytes d1 = d_out_bytes d)
      (KOw : d_out_written d1 = d_out_written d)
      (KDg : d_digest d1 = d_digest d)
      (KTe : d_terse d1 = d_terse d)
      (KLv : d_live d1 = d_live d)
      (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None)
      (VT : V_A F + 648 <= ATOP)
      (VIMA : AddrAU.img_hi <= V_A F)
      (PLP' : 0 < mv_prog_len c)
      (ZV : zu64 (V_A F))
      (ZH : zu64 hn)
      (DJF : forall A n : Z, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      (ALv : V_A F mod 8 = 0)
      (VPv : 0 < V_A F)
      (VBv : V_A F + 648 <= 2 ^ 64)
      (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c)
      (PCFEv : mv_pc c <= mv_frame_end c)
      (FEPLv : mv_frame_end c <= mv_prog_len c)
      (PPv : 0 < mv_prog c)
      (SEPv : mv_prog c + mv_prog_len c <= V_A F \/ V_A F + 648 <= mv_prog c)
      (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (PBLO : mv_prog c + mv_prog_len c <= ATOP)
      (LOA : 0x7fff7f800000 <= sp + -96)
      (ED1 : d1 = (u8DA d).2)
      (PCFE : d_pc d <= d_fe d)
      (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F)
      (j2 : list byte)
      (s2 : PStateA)
      (RNG2 : footprint)
      (m3 : mem)
      (p : aptrA)
      (A : Z)
      (LIVE : new_stream_siteA_r2.DSt.d_live d1 + (16 + 112) <= 4194304),
    let d2 : DS := A_zallocA.zgrantA d1 p (16 + 112) in
    let q : Z := A + 16 in
    forall (SOE3 : new_stream_siteA_r2.ZS.MA.psa_so s2 = new_stream_siteA_r2.ZS.MA.psa_so s)
      (PR03 : presFA AI F (winVA F) m m3)
      (WR03 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None),
    let c2 : vmc := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) in
    let d5 : DS := (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).2 in
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2))
      (W5 : vm_wf d5)
      (D5 : dinv d5)
      (K5p : d_prog d5 = d_prog d2)
      (K5c : d_cfg d5 = d_cfg d2)
      (K5f : d_fe d5 = d_fe d2)
      (K5h : d_h d5 = d_h d2)
      (K5t : d_t d5 = d_t d2)
      (K5a : d_arena d5 = d_arena d2)
      (K5b : d_blocks d5 = d_blocks d2)
      (K5s : d_sched32 d5 = d_sched32 d2)
      (K5n : d_alloc_n d5 = d_alloc_n d2)
      (K5o : d_out_bytes d5 = d_out_bytes d2)
      (K5w : d_out_written d5 = d_out_written d2)
      (K5g : d_digest d5 = d_digest d2)
      (K5r : d_terse d5 = d_terse d2)
      (K5l : d_live d5 = d_live d2),
    let LV : Z := A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) in
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV),
    let WB : Z := A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) in
    forall (EWB : ZArmsGen.wb_of (if (8 + Z.of_N (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).1 =? 8) && negb ((A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).1 =? 0)%N then 9 else 8 + Z.of_N (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).1) (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).1 = WB),
    let ML : Z := A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) in
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML),
    let ST : Z := A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) in
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST)
      (BK : AddrAU.img_hi <= A /\ A + (16 + 112) <= 0x7fff7000 \/ 0x10007fff8000 <= A /\ A + (16 + 112) <= ATOP)
      (BN0 : 0 <= 16 + 112)
      (BTOP : A + (16 + 112) <= ATOP)
      (B16 : A mod 16 = 0)
      (PLP2 : 0 < zlength (d_prog d2))
      (VIMA3 : AddrAU.img_hi <= V_A F)
      (PLP3 : 0 < mv_prog_len c2)
      (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F)
      (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64)
      (m5 : mem)
      (FW35 : Forall (fun iv : Z * Z => AddrAU.img_hi <= iv.1) [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)])
      (FS35 : Forall (fun iv : Z * Z => iv.2 <= SHB \/ SHB + 2 ^ 44 <= iv.1) [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)])
      (VS5 : exists vk : Z, u8ro psegs m5 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256)
      (RLV : -1 <= LV <= 9)
      (RWB : -16 <= WB <= 32)
      (RML : 1 <= ML <= 9)
      (RST : 0 <= ST <= 4)
      (AN5 : d_alloc_n d5 = d_alloc_n d)
      (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5))
      (OB : forall b : ablk3, In b (ac_lb F ++ LA ++ LBL) -> (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b) /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b) /\ ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP)
      (OUT35 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ A_DSLC_LO <= a < A_DSLC_HI \/ (exists a' : Z, (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a') -> outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)] a)
      (HAo : Z -> option Z)
      (HL4 : (4 <= length LA)%nat)
      (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
      (SDF : SREP_DEF_FRAME_A srep_defA)
      (SIF : SREP_INF_FRAME_A srep_infA)
      (TRF : TREP_FRAME_A trepA tfpA)
      (TFP : TREP_FP_A trepA tfpA)
      (TRA : TREP_ARENA_A trepA tfpA)
      (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (ESP : bv_unsigned (wz (sp + -96)) = sp + -96)
      (zr : ZRet)
      (d6 : DS)
      (s3 : PStateA)
      (RNG3 : footprint)
      (FPLEI : AFpZone.fpk (ac_L F) RNG2 RNG3)
      (u0 : word)
      (u1 : word)
      (u2 : word)
      (b7 : word)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (FRI : bvmap 5 word)
      (fcI : bv 32)
      (mI : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM0I : frm0 fcI)
      (EDI : d6 = sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) (d_alloc_n d6))
      (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5)
      (NBI : forall b : N, In b (map fst nb) -> d_alloc_n d5 <= Z.of_N b < d_alloc_n d6)
      (HPI : AHEAPa (ac_L F) RNG3 (psa_m s3) (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ NL ++ LBL) ++ ac_fk F) mI)
      (SOI : psa_so s3 = psa_so s2)
      (AEFI : aef_cells psegs PAEF_BLOCK PAEF_EXT mI d6)
      (MII : mem_inv psegs mI)
      (RTI : RtCellsA.rt_cellsA mI)
      (STI : stk psegs mI (ac_lo F) (sp + -96))
      (KEEPI : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) (bv_unsigned (wz (sp + -96))) a -> ~ A_d2wStmt.d2wX q a -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31)
      (RES : zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ (exists ma : Z, ZdRepA.zmsg_defA (zs_msg (zr_strm zr)) ma /\ rw_cells psegs mI (q + 48) [C8 (wz ma)]) /\ (zs_msg (zr_strm zr) = MSG_NULL \/ zs_msg (zr_strm zr) = MSG_ERR Z_MEM_ERROR))
      (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3)
      (KST : forall a : Z, sp + -96 <= a < 2 ^ 47 -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24))
      (NXA : forall a : Z, A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648 \/ A_hookStmt.hook_XA a -> ~ aclientA AI F (winVA F) a)
      (NXS : forall a : Z, sp + -96 - 16 <= a < sp + -96 -> ~ aclientA AI F (winVA F) a)
      (PR35 : presFA AI F (winVA F) m3 m5)
      (PRI5 : presFA AI F (winVA F) m5 mI)
      (WR0I : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs mI (wa a) <> None)
      (MF05 : mfA 0 d d5)
      (OB5 : d_out_bytes d5 = d_out_bytes d)
      (AN5x : 0 <= d_alloc_n d5 /\ d_alloc_n d5 + 5 < 2 ^ 31)
      (PC5 : d_pc d5 <= d_fe d5)
      (LVM : forall (HA : Z -> option Z) (m0 : mem) (e e' : DS) (ps : list Z) (LA0 LBL0 : list ablk3), librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA -> d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e -> librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (fun (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => implMDA RNG' (ret None r.2) s' (fun (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ want_def_siteA_r2.wdA_postA3 LIB hp AI glob_shzA F d m LA hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrAU.d___str__83) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz WB) (wz LV) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrAU.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM sp FSZ S1SP RA2 ALO ALS AAB AB47 TOP VFK VIM VAB AL AH SP16 SPLO HNF FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV ZH DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE d2 q SOE3 PR03 WR03 c2 d5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB EWB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 VQ QBAND m5 FW35 FS35 VS5 RLV RWB RML RST AN5 IDS5 OB OUT35 HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt KST FRWI NXA NXS PR35 PRI5 WR0I MF05 OB5 AN5x PC5 LVM.
          destruct RES as (RCN & -> & -> & MSG).
          cbn [app] in EDI.
          assert (FI : d_arena d6 = d_arena d5 /\ d_t d6 = d_t d5 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5
                       /\ d_h d6 = d_h d5 /\ d_blocks d6 = d_blocks d5) by (rewrite EDI; repeat split; reflexivity).
          destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
          assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
            by (rewrite EDI; generalize (d_blocks d5) (d_alloc_n d6); revert R5;
                generalize d5 (A_wdwalkA.wdA_v5 c2); intros dd cc H bl k; exact H).
          assert (WFI : vm_wf d6) by (rewrite EDI; apply wd_vm_wf_alloc; [exact W5| clear - DAN AN5x; lia]).
          (* the invariant after the failed call (A_pendCloseA.plain_closeA_fpk), back at the library *)
          assert (MOI : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG3 d6 s3 mI
                          (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) ([] ++ LBL) errv).
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.plain_closeA_fpk
              with (d0 := d1) (d := d5) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -96).
            all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                       | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                       | exact ACI_BUFH | exact ACI_RSEG | exact SDF | exact SIF | exact TRF | exact LVM | exact AOK
                       | exact MO5h | exact LXo5 | idtac ].
            all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                       | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb
                       | (rewrite K5t; reflexivity) | (rewrite K5h; reflexivity) | (rewrite K5b; reflexivity)
                       | (rewrite <- app_assoc in HPI; exact HPI)
                       | lazymatch goal with
                         | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                         | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                         | |- _ <= ac_sp _ => clear - FSZ; lia
                         end
                       | idtac ].
            intros a Ha HC NX. apply KEEPI; [exact Ha| rewrite ESP, <- app_assoc; exact HC| exact NX]. }
          assert (MCI : MemInvAc LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)).
          { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2))).
            exists ((p, A, 16 + 112) :: LA), ([] ++ LBL), errv. eapply wd_minvo_swap; [exact MOI|].
            pose proof MOI as (_ & _ & _ & _ & _ & _ & LRI & _). exists HAo. exact LRI. }
          assert (OBI : d_out_bytes d6 = d_out_bytes d) by (rewrite EDI; exact OB5).
          (* ==== dsl_note at the library ==== *)
          exact (wd_note_tailA F RNG d s m c LA LBL errv hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM sp FSZ S1SP RA2 ALO ALS AAB AB47 TOP VFK VIM VAB AL AH SP16 SPLO HNF FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV ZH DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE d2 eq_refl q eq_refl SOE3 PR03 WR03 c2 eq_refl d5 eq_refl R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV eq_refl ELV WB eq_refl EWB ML eq_refl EML ST eq_refl EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 VQ QBAND m5 FW35 FS35 VS5 RLV RWB RML RST AN5 IDS5 OB OUT35 HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI FRM0I EDI DAN NBI HPI SOI AEFI MII RTI STI KEEPI RCR RCN MSG FPLEt KST FRWI NXA NXS PR35 PRI5 WR0I MF05 OB5 AN5x PC5 LVM FIa FIt FIp FIc FIh FIb RELI WFI MOI MCI OBI).
  Qed.


  (**      Qed split (         ,           ): the deflateInit2_ success path (pending representation, note, dsl_hput, the two put exits) of want_def_siteA as its own lemma wd_okA. Generated by
                  's                         from a Show dump at the cut (premises = the context entries the tail
      uses, in context order, with their names; the main proof's let-bound names stay lets, in the statement);
      the dump's decimal image values written back as AddrAU names / the 11-15 ASan layout hex. *)
  Lemma wd_okA :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (hn : Z)
      (x1 : word)
      (x8 : word)
      (x9 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (PLP : 0 < zlength (d_prog d))
      (ROOM : arm_room d)
      (sp : Z)
      (FSZ : sp = ac_sp F)
      (S1SP : ac_s1 F = sp)
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F + 536 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (TOP : ac_sp F <= ABase.al_top (ac_L F))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (VIM : AddrAU.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F)))
      (AL : 0x7fff7f800000 <= ATOP)
      (AH : ATOP <= 0x7fffff800000)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp)
      (HNF : () -> hn = 0 \/ hn <> 0 /\ sp <= hn /\ hn + 8 <= ac_ab F /\ hn + 8 <= ABase.al_top (ac_L F) /\ hn mod 8 = 0 /\ (exists w0 : word, rw_cells psegs m hn [C8 w0]) /\ u8ro psegs m (hn ≫ 3 + SHB) [Z_to_bv 8 0])
      (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (d1 : DS)
      (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1))
      (KPg : d_prog d1 = d_prog d)
      (KCf : d_cfg d1 = d_cfg d)
      (KFe : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KAr : d_arena d1 = d_arena d)
      (KBl : d_blocks d1 = d_blocks d)
      (KSc : d_sched32 d1 = d_sched32 d)
      (KAn : d_alloc_n d1 = d_alloc_n d)
      (KOb : d_out_bytes d1 = d_out_bytes d)
      (KOw : d_out_written d1 = d_out_written d)
      (KDg : d_digest d1 = d_digest d)
      (KTe : d_terse d1 = d_terse d)
      (KLv : d_live d1 = d_live d)
      (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None)
      (VT : V_A F + 648 <= ATOP)
      (VIMA : AddrAU.img_hi <= V_A F)
      (PLP' : 0 < mv_prog_len c)
      (ZV : zu64 (V_A F))
      (ZH : zu64 hn)
      (DJF : forall A n : Z, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      (ALv : V_A F mod 8 = 0)
      (VPv : 0 < V_A F)
      (VBv : V_A F + 648 <= 2 ^ 64)
      (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c)
      (PCFEv : mv_pc c <= mv_frame_end c)
      (FEPLv : mv_frame_end c <= mv_prog_len c)
      (PPv : 0 < mv_prog c)
      (SEPv : mv_prog c + mv_prog_len c <= V_A F \/ V_A F + 648 <= mv_prog c)
      (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (PBLO : mv_prog c + mv_prog_len c <= ATOP)
      (LOA : 0x7fff7f800000 <= sp + -96)
      (ED1 : d1 = (u8DA d).2)
      (PCFE : d_pc d <= d_fe d)
      (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F)
      (j2 : list byte)
      (s2 : PStateA)
      (RNG2 : footprint)
      (m3 : mem)
      (p : aptrA)
      (A : Z)
      (LIVE : new_stream_siteA_r2.DSt.d_live d1 + (16 + 112) <= 4194304),
    let d2 : DS := A_zallocA.zgrantA d1 p (16 + 112) in
    let q : Z := A + 16 in
    forall (SOE3 : new_stream_siteA_r2.ZS.MA.psa_so s2 = new_stream_siteA_r2.ZS.MA.psa_so s)
      (PR03 : presFA AI F (winVA F) m m3)
      (WR03 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None),
    let c2 : vmc := A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112) in
    let d5 : DS := (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).2 in
    forall (R5 : vm_rel hp (ac_pay F) (ac_cfg F) d5 (A_wdwalkA.wdA_v5 c2))
      (W5 : vm_wf d5)
      (D5 : dinv d5)
      (K5p : d_prog d5 = d_prog d2)
      (K5c : d_cfg d5 = d_cfg d2)
      (K5f : d_fe d5 = d_fe d2)
      (K5h : d_h d5 = d_h d2)
      (K5t : d_t d5 = d_t d2)
      (K5a : d_arena d5 = d_arena d2)
      (K5b : d_blocks d5 = d_blocks d2)
      (K5s : d_sched32 d5 = d_sched32 d2)
      (K5n : d_alloc_n d5 = d_alloc_n d2)
      (K5o : d_out_bytes d5 = d_out_bytes d2)
      (K5w : d_out_written d5 = d_out_written d2)
      (K5g : d_digest d5 = d_digest d2)
      (K5r : d_terse d5 = d_terse d2)
      (K5l : d_live d5 = d_live d2),
    let LV : Z := A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) in
    forall (ELV : -1 + Z.of_N (A_hsiteA.choiceDA 11 d2).1 = LV),
    let WB : Z := A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) in
    forall (EWB : ZArmsGen.wb_of (if (8 + Z.of_N (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).1 =? 8) && negb ((A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).1 =? 0)%N then 9 else 8 + Z.of_N (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).1) (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).1 = WB),
    let ML : Z := A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) in
    forall (EML : 1 + Z.of_N (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).1 = ML),
    let ST : Z := A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) in
    forall (EST : Z.of_N (A_hsiteA.choiceDA 5 (A_hsiteA.choiceDA 9 (A_hsiteA.choiceDA 3 (A_hsiteA.choiceDA 8 (A_hsiteA.choiceDA 11 d2).2).2).2).2).1 = ST)
      (BK : AddrAU.img_hi <= A /\ A + (16 + 112) <= 0x7fff7000 \/ 0x10007fff8000 <= A /\ A + (16 + 112) <= ATOP)
      (BN0 : 0 <= 16 + 112)
      (BTOP : A + (16 + 112) <= ATOP)
      (B16 : A mod 16 = 0)
      (PLP2 : 0 < zlength (d_prog d2))
      (VIMA3 : AddrAU.img_hi <= V_A F)
      (PLP3 : 0 < mv_prog_len c2)
      (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F)
      (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64)
      (m5 : mem)
      (FW35 : Forall (fun iv : Z * Z => AddrAU.img_hi <= iv.1) [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)])
      (FS35 : Forall (fun iv : Z * Z => iv.2 <= SHB \/ SHB + 2 ^ 44 <= iv.1) [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)])
      (VS5 : exists vk : Z, u8ro psegs m5 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256)
      (RLV : -1 <= LV <= 9)
      (RWB : -16 <= WB <= 32)
      (RML : 1 <= ML <= 9)
      (RST : 0 <= ST <= 4)
      (AN5 : d_alloc_n d5 = d_alloc_n d)
      (IDS5 : ids_ok (d_blocks d5) (d_alloc_n d5))
      (OB : forall b : ablk3, In b (ac_lb F ++ LA ++ LBL) -> (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b) /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b) /\ ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP)
      (OUT35 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ A_DSLC_LO <= a < A_DSLC_HI \/ (exists a' : Z, (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a') -> outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)] a)
      (HAo : Z -> option Z)
      (HL4 : (4 <= length LA)%nat)
      (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
      (TFP : TREP_FP_A trepA tfpA)
      (TRA : TREP_ARENA_A trepA tfpA)
      (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + 64 < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (ESP : bv_unsigned (wz (sp + -96)) = sp + -96)
      (ds : deflate_state)
      (zr : ZRet)
      (d6 : DS)
      (s3 : PStateA)
      (RNG3 : footprint)
      (FPLEI : AFpZone.fpk (ac_L F) RNG2 RNG3)
      (u0 : word)
      (u1 : word)
      (u2 : word)
      (b7 : word)
      (u3 : word)
      (u4 : word)
      (u5 : word)
      (u6 : word)
      (FRI : bvmap 5 word)
      (fcI : bv 32)
      (mI : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM0I : frm0 fcI)
      (EDI : d6 = sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) (d_alloc_n d6))
      (DAN : d_alloc_n d5 <= d_alloc_n d6 <= d_alloc_n d5 + 5)
      (NBI : forall b : N, In b (map fst nb) -> d_alloc_n d5 <= Z.of_N b < d_alloc_n d6)
      (NBD : List.NoDup (map fst nb))
      (LBRI : lbl_relA nb NL)
      (HPI : AHEAPa (ac_L F) RNG3 (psa_m s3) (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ NL ++ LBL) ++ ac_fk F) mI)
      (SOI : psa_so s3 = psa_so s2)
      (AEFI : aef_cells psegs PAEF_BLOCK PAEF_EXT mI d6)
      (MII : mem_inv psegs mI)
      (RTI : RtCellsA.rt_cellsA mI)
      (STI : stk psegs mI (ac_lo F) (sp + -96))
      (KEEPI : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) ++ ac_fk F) (bv_unsigned (wz (sp + -96))) a -> ~ A_d2wStmt.d2wX q a -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31)
      (RES : zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blksA ds) /\ (forall HA : Z -> option Z, ZdRepA.srep_defA mI (bmapA (nb ++ d_blocks d5) (NL ++ LBL)) HA q (zr_strm zr) ds) /\ ds_gzhead ds = 0 /\ forall t : zt, ZtInvU.def_hdr_ok t (WB + WB_BIAS) ds)
      (FPLEt : AFpZone.fpk (ac_L F) RNG RNG3)
      (KST : forall a : Z, sp + -96 <= a < 2 ^ 47 -> mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None))
      (FRWI : rw_cells psegs mI (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24))
      (NXA : forall a : Z, A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648 \/ A_hookStmt.hook_XA a -> ~ aclientA AI F (winVA F) a)
      (NXS : forall a : Z, sp + -96 - 16 <= a < sp + -96 -> ~ aclientA AI F (winVA F) a)
      (PR35 : presFA AI F (winVA F) m3 m5)
      (PRI5 : presFA AI F (winVA F) m5 mI)
      (WR0I : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs mI (wa a) <> None)
      (MF05 : mfA 0 d d5)
      (OB5 : d_out_bytes d5 = d_out_bytes d)
      (AN5x : 0 <= d_alloc_n d5 /\ d_alloc_n d5 + 5 < 2 ^ 31)
      (PC5 : d_pc d5 <= d_fe d5)
      (LVM : forall (HA : Z -> option Z) (m0 : mem) (e e' : DS) (ps : list Z) (LA0 LBL0 : list ablk3), librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA -> d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e -> librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA),
    implMDA RNG3 (znote psa_so set_so_psa (wd_lineW LV WB ML ST (zr_rc zr)) d6) s3 (fun (r : () * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => implMDA RNG' ((if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (WB + WB_BIAS);; ret (Some (slot, WB + WB_BIAS, zr_strm zr, ds)) else ret None) r.2) s' (fun (r0 : option ZArmsGen.defh * DS) (s'0 : PStateA) (RNG'0 : footprint) (ms'0 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ want_def_siteA_r2.wdA_postA3 LIB hp AI glob_shzA F d m LA hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r0 s'0 RNG'0 ms'0) ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NOTE) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 (wz hn) (wz q) (wz (V_A F)) (wz AddrAU.d___str__83) (wz LV) (wz WB) (wz ML) (wz ST) (wz (zr_rc zr)) b7 (wz (V_A F)) (wz WB) (wz LV) (wz ML) (wz ST) (wz (zr_rc zr)) (wz SHB) x25 x26 x27 u3 u4 u5 u6) FRI (wz AddrAU.f_dsl_note) fcI None mI (seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM sp FSZ S1SP RA2 ALO ALS AAB AB47 TOP VFK VIM VAB FSTK FSTKS AL AH SP16 SPLO HNF FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV ZH DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE d2 q SOE3 PR03 WR03 c2 d5 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l LV ELV WB EWB ML EML ST EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 VQ QBAND m5 FW35 FS35 VS5 RLV RWB RML RST AN5 IDS5 OB OUT35 HAo HL4 LXo5 TFP TRA MO5h RM1 RM2 RM3 ESP ds zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt KST FRWI NXA NXS PR35 PRI5 WR0I MF05 OB5 AN5x PC5 LVM.
        destruct RES as (RCOK & PMB & SRD & GZ & HDR).
        assert (FI : d_arena d6 = d_arena d5 /\ d_t d6 = d_t d5 /\ d_prog d6 = d_prog d5 /\ d_cfg d6 = d_cfg d5
                     /\ d_h d6 = d_h d5 /\ d_blocks d6 = nb ++ d_blocks d5) by (rewrite EDI; repeat split; reflexivity).
        destruct FI as (FIa & FIt & FIp & FIc & FIh & FIb).
        assert (RELI : vm_rel hp (ac_pay F) (ac_cfg F) d6 (A_wdwalkA.wdA_v5 c2))
          by (rewrite EDI; generalize (nb ++ d_blocks d5) (d_alloc_n d6); revert R5;
              generalize d5 (A_wdwalkA.wdA_v5 c2); intros dd cc H bl k; exact H).
        assert (WFI : vm_wf d6) by (rewrite EDI; apply wd_vm_wf_alloc; [exact W5| clear - DAN AN5x; lia]).
        assert (IDS6 : ids_ok (nb ++ d_blocks d5) (d_alloc_n d6))
          by (apply (wd_ids_ok_grow nb _ (d_alloc_n d5)); [exact IDS5| exact NBI| exact NBD| clear - DAN; lia]).
        assert (DI6 : dinv d6) by (rewrite EDI; apply wd_dinv_alloc; [exact D5| clear - DAN AN5x; lia| exact IDS6]).
        assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks d5) -> fst x <> b).
        { intros b x Hb Hx E. pose proof (NBI b Hb) as Hb'. destruct IDS5 as [FB _].
          rewrite Forall_forall in FB. pose proof (FB x Hx) as Hx'. cbv beta in Hx'. rewrite E in Hx'. clear - Hb' Hx'. lia. }
        set (o := ZO_def (zr_strm zr) ds) in *.
        (* the opened invariant after the call over the pending representation (A_pendCloseA.pend_closeA_fpk) *)
        assert (MOP : MemInvAo (LIBP o q (WB + WB_BIAS) nb) hp AI glob_shzA F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2)
                        ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendCloseA.pend_closeA_fpk
            with (d0 := d1) (d := d5) (s := s2) (m := m5) (RNG := RNG2) (sp := sp + -96) (HA := HAo).
          all: first [ exact TFP | exact TRA | exact PINTRO | exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO
                     | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP
                     | exact ACI_BUFH | exact ACI_RSEG | exact AOK | exact MO5h | exact LXo5 | idtac ].
          all: first [ exact FPLEI | exact SOI | exact AEFI | exact MII | exact RTI | exact STI | exact RELI | exact WFI
                     | exact FIa | exact FIt | exact FIp | exact FIc | exact FIh | exact FIb | exact LBRI | exact FRS
                     | exact PMB
                     | (rewrite K5t; reflexivity) | (rewrite K5h; reflexivity) | (rewrite K5b; reflexivity)
                     | (rewrite <- app_assoc in HPI; exact HPI)
                     | lazymatch goal with
                       | |- 16 + 112 <= _ => unfold ab3_size; cbn [fst snd]; apply Z.le_refl
                       | |- ac_lo _ <= _ => clear - SPLO ALS; lia
                       | |- _ <= ac_sp _ => clear - FSZ; lia
                       end
                     | idtac ].
          all: lazymatch goal with
               | |- forall a, _ -> _ -> ~ _ -> _ =>
                   intros a Ha HC NX; apply KEEPI; [exact Ha| rewrite ESP, <- app_assoc; exact HC| exact NX]
               | |- lib_payload _ = true => reflexivity
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.srep_ofA _ _ _ _ _ _ _ =>
                   exact (SREP_D _ _ _ _ _ _ (SRD HAo))
               | |- zt_slot_okA _ _ =>
                   unfold zt_slot_okA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.hput_eA, o; cbn [h_p h_n];
                   split; [left; exact GZ| apply HDR]
               end. }
        assert (OBI : d_out_bytes d6 = d_out_bytes d) by (rewrite EDI; exact OB5).
        (* ==== dsl_note at the pending representation (opened, A_nsiteOS) ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (NOTE_PO o q (WB + WB_BIAS) nb F RNG3 d6 s3 mI (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) (NL ++ LBL)
                    errv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_want_def_lvl
                    (wd_lineW LV WB ML ST (zr_rc zr))
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i LV;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i WB;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i ML;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i ST;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                    AddrAU.d___str__83 (sp + -96) []);
            [ exact AOK
            | fpAk FPLEt; [ exact FP]
            | exact MOP | exact SF0 | exact SF3
            | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A; clear - SPLO; lia
            | unfold zlength; cbn [length Z.of_nat]; clear - FSZ; lia
            | clear - SP16; Z.div_mod_to_equations; lia
            | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil;
              clear - SPLO ALS ALO AL FSZ AAB AB47; lia
            | vm_compute; reflexivity
            | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app];
              refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA];
              (split; [clear - RLV RWB RML RST RCR; lia
                      | rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply wd_mod64_mod32])
            | unfold wd_lineW, nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.U_zlinesD.zline_want_def;
              clear - RLV RWB RML RST RCR; lia
            | vm_compute; reflexivity
            | apply wd_line_lenW
            | apply wd_line_bytesW
            | rewrite OBI; pose proof ROOM as (_ & _ & RO); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO; clear - RO; lia
            | exact FRM0I ]. }
        cbv beta. intros [u dN] sN RNGN msN [FPLEN NP].
        destruct NP as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FRN & fcN & mN
                        & -> & FRM0N & EDN & MON & PRN & MUN & WMN & KPN).
        cbn [snd] in EDN, MON |- *. subst dN.
        set (lnW := wd_lineW LV WB ML ST (zr_rc zr)) in *.
        set (dN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true lnW d6) in *.
        (* r2: the DU Tr2 port of U_vnote, as Sites.note_siteA_r2 and A_nsiteSo state it (same names; 11-15: D17b.DU.Sp) *)
        set (cN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 1 (A_wdwalkA.wdA_v5 c2) lnW
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted (A_wdwalkA.wdA_v5 c2) (zlength lnW))) in *.
        fptr_as FPLEt FPLEN FPLEtN.
        assert (HLN : zlength lnW <= 239) by (unfold lnW; pose proof (wd_line_lenW LV WB ML ST (zr_rc zr)); lia).
        assert (OB6 : d_out_bytes d6 + 239 < 2^63).
        { rewrite OBI. pose proof ROOM as (_ & _ & RO). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RO. clear - RO. lia. }
        assert (DIN : dinv dN) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv true lnW d6 HLN OB6 DI6).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.vnote_d_same true lnW d6)
          as (VSa & VSh & VSt & VSb & VSp & VSc & VSs & VSn & VSpc & VSfe & VSl).
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true lnW d6) with dN
          in VSa, VSh, VSt, VSb, VSp, VSc, VSs, VSn, VSpc, VSfe, VSl.
        pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STKN & _).
        destruct (stk_split psegs mN (ac_lo F) (sp + -96) (ac_sp F) STKN ltac:(clear - SPLO ALS FSZ; lia)) as [STN _].
        assert (FRWN : rw_cells psegs mN (sp + -96)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact FRWI|]. intros x Hx.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq;
            [apply KPN; clear - Hx FSZ SPLO ALS AAB AB47; lia| intros W; apply WMN; exact W]. }
        (* the model: rc = Z_OK, so dsl_hput of the stream *)
        replace (zr_rc zr =? Z_OK) with true by (rewrite RCOK; reflexivity).
        cbv beta iota.
        assert (RW0 : wz (zr_rc zr) = wz 0) by (rewrite RCOK; reflexivity). rewrite RW0.
        (* ==== rc = Z_OK: s3 = wb + 64; dsl_hput(V, K_DEF, q, s3) (A_wdwalkAW.wd_putA) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_putA.
        all: lazymatch goal with
             | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia
                             | (rngkx FPLEtN FSTKk)
                             | idtac ]
             end.
        all: try (clear - ALS SPLO; lia).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { eapply (HPUTL F RNGN dN sN mN cN ((p, A, 16 + 112) :: LA) (NL ++ LBL) errv K_DEF o q (WB + WB_BIAS) nb (sp + -96)
                    (* r2: the caller's cells are want_def's frame alone (its sp + 96 = ac_sp F) *)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24));
            [ exact AOK
            | fpAk FPLEtN; [ exact FP]
            | exact MON
            | exact DIN
            | rewrite VSp, FIp, K5p; exact PLP2
            | exact FRWN
            | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA; cbn [cells_size csize Nat.add];
              clear - FSZ; lia
            | clear - SP16; Z.div_mod_to_equations; lia
            | unfold ARM_STACK_A, KILL_STACK_A; clear - SPLO; lia
            | left; split; [reflexivity| exists (zr_strm zr), ds; reflexivity]
            | unfold WB_BIAS; clear - RWB; lia
            | vm_compute; reflexivity
            | exact FRM0N ]. }
        cbv beta. intros [slot dH] sH RNGH msH [FPLEH HQ].
        destruct HQ as (raH & h0 & h1 & h2 & ha0 & ha1 & ha2 & ha3 & ha4 & ha5 & ha6 & ha7 & h3 & h4 & h5 & h6 & FRH & fcH & mH
                        & dk & cH & -> & FRM0H & MCH & FRMH & PRH & ESL & KF & DIK & EDH & DIH & SLT & PWH & WRH).
        cbv beta iota delta [fst snd].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        (* the facts both returns share *)
        fptr_as FPLEtN FPLEH FPLEtH.
        pose proof (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGH dH sH mH cH) MCH) as (LAh & LBLh & errvh & MOH).
        pose proof MOH as (VH & RELH & WFH & CHH & SCRH & HPH & LRH & AEFH & SOH & PAYH & CFGH & IB1H & IB2H & IB3H & ERRH
                           & SPCH & MIH & STKH & AUXH & RTCH & SZ0H & SWH & SHZVH & GLOBH & VHUH & PENH).
        destruct (stk_split psegs mH (ac_lo F) (sp + -96) (ac_sp F) STKH ltac:(clear - SPLO ALS FSZ; lia)) as [STH _].
        rename FRMH into FRWH.
        assert (PRmH : presFA AI F (winVA F) m mH).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR03|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR35|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRI5|].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PRN| exact PRH]. }
        assert (WRmH : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                         wview psegs mH (wa a) <> None).
        { intros a Ha HB W. apply WRH; [exact Ha| | apply WMN; exact (WR0I a Ha HB W)].
          destruct HB as (b & Hb & Hr). exists b. split; [| exact Hr].
          apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; right; exact Hb]. }
        assert (MFdH : mfA 6 d dH).
        { assert (PC6 : d_pc d6 <= d_fe d6) by (rewrite EDI; exact PC5).
          assert (M56 : mfA 5 d5 d6) by (rewrite EDI; apply wd_mfA_alloc; [zcst| exact PC5| exact DAN]).
          assert (M6N : mfA 1 d6 dN)
            by exact (wd_mfA_of_mf 1 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf true lnW d6 HLN PC6)).
          assert (M5N : mfA 6 d5 dN).
          { eapply wd_mfA_join; [exact (wd_mfA_mono 5 6 _ _ M56 ltac:(zcst))| exact (wd_mfA_mono 1 6 _ _ M6N ltac:(zcst))| |].
            - exact VSn.
            - rewrite EDI. reflexivity. }
          assert (PCN : d_pc dN <= d_fe dN) by (rewrite VSpc, VSfe; exact PC6).
          assert (MNH : mfA 0 dN dH) by (rewrite EDH; exact (wd_mfA_hput dN dk slot _ KF PCN)).
          change 6 with (0 + (6 + 0)).
          eapply wd_mfA_transW; [exact MF05| eapply wd_mfA_transW; [exact M5N| exact MNH| zcst| zcst]| zcst| zcst]. }
        assert (NTH : nthN slot (d_h dH) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds); h_n := WB + WB_BIAS |}).
        { rewrite EDH. cbn [d_h sd_h]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
          - reflexivity.
          - pose proof (vw_h_len _ (di_wf _ DIK)) as HL. rewrite HL. clear - SLT. lia. }
        assert (QR : 0 < q < 2^64) by (unfold q; clear - BK BTOP AL AH; lia).
        destruct (HNF tt) as [HN0|(HNZ & HL & HAB & HTP & H8 & (w0 & HC0) & HS0)].
        * (* ==== hn = NULL: return q (A_wdwalkAW.wd_put0A) ==== *)
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_put0A RNGH x1 (wz (ac_gp F)) (wz RATP_A)
                    x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRH fcH sp (V_A F) hn (ac_lo F)).
          all: lazymatch goal with
               | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
               | |- zu64 _ => first [exact ZV | exact ZH]
               | |- _ = 0 => exact HN0
               | |- stk _ _ _ _ => exact STH
               | |- mem_inv _ _ => exact MIH
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ =>
                   rngkx FPLEtH FSTKk
               | |- _ => first [ (exists j2; exact FRWH) | (clear - ALS SPLO ALO AL FSZ AAB AB47; lia)
                               | (first [assumption | lia]) ]
               end.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
          split; [exact FPLEtH|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.wdA_postA3. rewrite <- FSZ.
          exists h0, h1, h2, ha1, ha2, ha3, ha4, ha5, ha6, ha7, h3, h4, h5, h6, FRH, fcH, mH, cH, q.
          split; [reflexivity|]. split; [exact FRM0H|]. split; [exact MCH|].
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken; [exact PRmH| intros a X; left; exact X]|].
          split; [exact DIH|]. split; [exact MFdH|]. split; [exact WRmH|].
          split; [intros X; exfalso; exact (X HN0)|].
          split; [intros X; exfalso; exact (X HN0)|].   (* ED.3: hn's shadow byte *)
          split; [exact QR|]. split; [exact SLT|]. split; [unfold WB_BIAS; clear - RWB; lia|].
          split; [exact NTH| exact PWH].
        * (* ==== r2: hn = the scratch word s1 + 504 above sp: *hn = n, return q (A_wdwalkAW.wd_putNA) ==== *)
          (* the arithmetic below runs on the few facts it reads: a full-context lia (and Z.div_mod_to_equations) over this
             proof's ~400 hypotheses does not finish *)
          assert (H8u : forall _ : unit, hn mod 8 = 0) by (intros _; exact H8). clear H8.   (*       no mod fact for lia *)
          assert (HCH : rw_cells psegs mH hn [C8 w0])
            by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI);
                  [exact AOK| exact PRmH| clear - HL FSZ; lia| clear - HAB AB47; lia| exact HC0]).
          assert (SZHH : u8ro psegs mH (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0])
            by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_sh_keepA AI);
                  [exact AOK| exact PRmH| clear - HL FSZ; lia| clear - HAB AB47; lia| exact HS0]).
          assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGH hn 8).
          { rngk_sub FPLEtH FSTK; [ |]; clear - HL HTP FSZ ALS ALO AL; lia. }
          assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGH (Z.shiftr hn 3 + SHB) 1).
          { rngk_sub FPLEtH FSTKS; [ |];
              clear - HL HTP H8u FSZ ALS ALO AL; specialize (H8u tt);
              unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_putNA RNGH x1 (wz (ac_gp F)) (wz RATP_A)
                    x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FRH fcH sp (V_A F) hn (ac_lo F)).
          all: lazymatch goal with
               | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
               | |- zu64 _ => first [exact ZV | exact ZH]
               | |- _ <> 0 => exact HNZ
               | |- stk _ _ _ _ => exact STH
               | |- mem_inv _ _ => exact MIH
               | |- rw_cells _ _ _ _ => exact HCH
               | |- u8ro _ _ _ _ => exact SZHH
               | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ =>
                   first [ exact RHN | exact RHS
                         | rngkx FPLEtH FSTKk ]
               | |- _ mod 8 = 0 => exact (H8u tt)
               | |- _ => first [ (exists j2; exact FRWH)
                               | (clear - HL FSZ HAB ALS SPLO ALO AL AAB AB47 HNZ; lia)
                               | (first [assumption | lia]) ]
               end.
          intros m7 MU7 WM7 MI7 HC7.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
          split; [exact FPLEtH|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.wdA_postA3. rewrite <- FSZ.
          exists h0, h1, h2, ha1, ha2, ha3, ha4, ha5, ha6, ha7, h3, h4, h5, h6, FRH, fcH, m7, cH, q.
          split; [reflexivity|]. split; [exact FRM0H|].
          (* the store closed by A_hnslotA: the invariant, presFA over hnWinA *)
          split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvc_hnA LIB hp AI glob_shzA (ll_frameA _ _ LAWS) GS_FRAME);
                    [exact AOK| exact MCH| exact MU7| exact WM7| exact MI7| clear - HL FSZ; lia| exact HAB]|].
          split.
          { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans;
              [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken; [exact PRmH| intros a X; left; exact X]|].
            exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI F RNGH sH LAh LBLh mH mH m7 hn AOK HPH MU7 WM7
                     ltac:(clear - HL FSZ; lia) ltac:(clear - HAB AB47; lia)). }
          split; [exact DIH|]. split; [exact MFdH|].
          split; [intros a Ha HB W; apply WM7; exact (WRmH a Ha HB W)|].
          split; [intros _; exists (wz (WB + 64)); split; [exact HC7| reflexivity]|].
          (* ED.3: hn's shadow byte, kept from m to mH (presFA over winVA) and by the store *)
          split.
          { intros _. eapply wd_hnsh_trans;
              [ eapply wd_hnsh_storeA; [exact MU7| exact WM7| unfold HIGHMEM_LO; clear - HL FSZ ALS ALO AL; lia
                                       | clear - HAB AB47; lia]
              | eapply wd_hnsh_presA; [exact AOK| exact PRmH| clear - HL FSZ; lia| clear - HAB AB47; lia] ]. }
          split; [exact QR|]. split; [exact SLT|]. split; [unfold WB_BIAS; clear - RWB; lia|].
          split; [exact NTH| exact PWH].
  Qed.


  (**      Qed split (         ,           ): the granted bullet of want_def_siteA's miss path (new_stream gave a block: the five choices, deflateInit2_, the note, dsl_hput; cut before the sets of c2 / d2, so no let binders) as its own lemma wd_grantA. Generated by             's
                              from a Show dump at the cut (premises = every context entry, in context order, with
      its name); a let-bound name of the caller is a plain variable with its equation (x : T) (Ex : x = body),
      passed eq_refl at the call (a let-binder form hung the caller's Qed when the caller's own lets came from
      its statement, w35 / w36); the dump's decimal image values written back as AddrAU names / hex. *)
  Lemma wd_grantA :
    forall (F : actxA)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (m : mem)
      (c : vmc)
      (LA : list ablk3)
      (LBL : list ablk3)
      (errv : word)
      (hn : Z)
      (x1 : word)
      (x5 : word)
      (x6 : word)
      (x7 : word)
      (x8 : word)
      (x9 : word)
      (x12 : word)
      (x13 : word)
      (x14 : word)
      (x15 : word)
      (x16 : word)
      (x17 : word)
      (x18 : word)
      (x19 : word)
      (x20 : word)
      (x21 : word)
      (x22 : word)
      (x23 : word)
      (x24 : word)
      (x25 : word)
      (x26 : word)
      (x27 : word)
      (x28 : word)
      (x29 : word)
      (x30 : word)
      (x31 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (AOK : actx_siteA F)
      (FP : fpA F RNG)
      (V : VAT psegs m (V_A F) c)
      (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c)
      (WF : vm_wf d)
      (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA)
      (SCR : scratch_okA m d LA)
      (HP : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m)
      (LR : LIB m d (pws c) LA LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (SO : stdout_file m (psa_so s))
      (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)))
      (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)))
      (pb : aptrA)
      (Ab : Z)
      (kb : Z)
      (IB1 : Ab <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= Ab + kb)
      (ERR : rw_cells psegs m RERRNO_A [C4 errv])
      (SPC : astdout_ptr_cells m)
      (MI : mem_inv psegs m)
      (STK : stk psegs m (ac_lo F) (ac_sp F))
      (AUX : rauxv_okA m (ac_ab F))
      (RTC : RtCellsA.rt_cellsA m)
      (SZ0 : stk_shz0 psegs m (ac_sp F) 131072)
      (SW : stk_shw psegs m (ac_sp F) 131072)
      (SHZV : shz0 psegs m (V_A F) A_V_SIZE)
      (GLOB : glob_shzA m)
      (VHU : vhull_okA RNG m (V_A F))
      (PEN : PenvA.penvA RNG m)
      (DI : dinv d)
      (SF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0)
      (SF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3)
      (HTR : In [ABase.AMALLOC_PC; AddrAU.f_fa_zalloc_hook + 92] (ABase.al_U (ac_L F)))
      (FTR : Forall (fun r : Z => In [ABase.AFREE_PC; r] (ABase.al_U (ac_L F))) AKitDefs.D2W_FREE_RAS)
      (PLP : 0 < zlength (d_prog d))
      (ROOM : arm_room d)
      (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV)
      (sp : Z)
      (FSZ : sp = ac_sp F)
      (S1SP : ac_s1 F = sp)
      (SZW : stk_shz0 psegs m sp (96 + 64 + 32768))
      (SWW : stk_shw psegs m sp (96 + 64 + 32768))
      (RA2 : bv_unsigned x1 mod 2 = 0)
      (FRM0 : frm0 fc)
      (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv)
      (ALO : ATOP + 4096 <= ac_lo F)
      (ALS : ac_lo F + 131072 <= ac_sp F)
      (AAB : ac_sp F + 536 <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : In (ac_buf F) (ac_lb F))
      (TOP : ac_sp F <= ABase.al_top (ac_L F))
      (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))
      (FKA : forall b : ABase.ablock, In b (ac_fk F) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b))
      (VFK : exists c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) /\ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c)
      (UZ2 : In [ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (ABase.al_U (ac_L F)))
      (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F)))
      (RV : amem_rng (V_A F) A_V_SIZE)
      (VIM : AddrAU.img_hi <= V_A F)
      (VAB : V_A F + A_V_SIZE <= ac_ab F /\ atraces_okA (ac_L F))
      (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F))
      (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F)))
      (FIMG : ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (FIMGS : ExecF.rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (FAKR : AFake_iface.afake_rng (ac_L F) RNG)
      (FV : ExecF.rng RNG (V_A F) A_V_SIZE)
      (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE)))
      (FFR : ExecF.rng RNG (ac_fr F) 2048)
      (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256)
      (AL : 0x7fff7f800000 <= ATOP)
      (AH : ATOP <= 0x7fffff800000)
      (SP16 : sp mod 16 = 0)
      (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp)
      (HNF : () -> hn = 0 \/ hn <> 0 /\ sp <= hn /\ hn + 8 <= ac_ab F /\ hn + 8 <= ABase.al_top (ac_L F) /\ hn mod 8 = 0 /\ (exists w0 : word, rw_cells psegs m hn [C8 w0]) /\ u8ro psegs m (hn ≫ 3 + SHB) [Z_to_bv 8 0])
      (STL : stk psegs m (ac_lo F) sp)
      (FSTKk : ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      (d1 : DS)
      (EG : ArmKitM1A.hgetDA K_DEF d = (None, d1))
      (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 (set_pc c (u8_pc c)))
      (WF1 : vm_wf d1)
      (KPg : d_prog d1 = d_prog d)
      (KCf : d_cfg d1 = d_cfg d)
      (KFe : d_fe d1 = d_fe d)
      (KH : d_h d1 = d_h d)
      (KT : d_t d1 = d_t d)
      (KAr : d_arena d1 = d_arena d)
      (KBl : d_blocks d1 = d_blocks d)
      (KSc : d_sched32 d1 = d_sched32 d)
      (KAn : d_alloc_n d1 = d_alloc_n d)
      (KOb : d_out_bytes d1 = d_out_bytes d)
      (KOw : d_out_written d1 = d_out_written d)
      (KDg : d_digest d1 = d_digest d)
      (KTe : d_terse d1 = d_terse d)
      (KLv : d_live d1 = d_live d)
      (HG : H_hget.hget_res c (to_bytes (d_prog d)) K_DEF = None)
      (VT : V_A F + 648 <= ATOP)
      (WFC : vmc_wf c)
      (PRE : u8_pre (V_A F) c (to_bytes (d_prog d)))
      (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d)))
      (SHB0 : shbase_ok psegs m)
      (SZV0 : shz0 psegs m (V_A F) 648)
      (SZP0 : shz psegs m (mv_prog c) (mv_prog_len c))
      (RVA : amem_rng (V_A F) 648)
      (RPA : amem_rng (mv_prog c) (mv_prog_len c))
      (VIMA : AddrAU.img_hi <= V_A F)
      (PLP' : 0 < mv_prog_len c)
      (ZV : zu64 (V_A F))
      (ZH : zu64 hn)
      (m1 : mem)
      (MU1 : munch [(sp + -96, sp)] m m1)
      (WM1 : wmono psegs m m1)
      (MI1 : mem_inv psegs m1)
      (ST1 : stk psegs m1 (ac_lo F) (sp + -96))
      (j0 : list byte)
      (FR1 : rw_cells psegs m1 (sp + -96) (A_wdsegA.wd_frameA j0 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24))
      (SHB1 : shbase_ok psegs m1)
      (DJF : forall A n : Z, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      (V1 : VAT psegs m1 (V_A F) c)
      (WFc : vmc_wf c)
      (ALv : V_A F mod 8 = 0)
      (VPv : 0 < V_A F)
      (VBv : V_A F + VSIZE <= 2 ^ 64)
      (PLv : Z.of_nat (length (to_bytes (d_prog d))) = mv_prog_len c)
      (PCFEv : mv_pc c <= mv_frame_end c)
      (FEPLv : mv_frame_end c <= mv_prog_len c)
      (PPv : 0 < mv_prog c)
      (SEPv : mv_prog c + mv_prog_len c <= V_A F \/ V_A F + VSIZE <= mv_prog c)
      (BBUF : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)
      (E1 : mv_prog c = ac_pay F)
      (E2 : mv_prog_len c = zlength (d_prog d))
      (PBLO : mv_prog c + mv_prog_len c <= ATOP)
      (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d)))
      (LOA : 0x7fff7f800000 <= sp + -96)
      (SZV1 : shz0 psegs m1 (V_A F) 648)
      (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c))
      (SZOA : shz0 psegs m1 (sp + -88) 8)
      (NC1 : rw_cells psegs m1 (sp + -88) [C8 (wz 0)])
      (EBUF : ac_buf F = (pb, Ab, kb))
      (INHb : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := Ab; ABase.ab_size := kb |} (LBa F LA LBL))
      (RPG : ExecF.rng RNG (mv_prog c) (mv_prog_len c))
      (WPG : CalleeF6a.win_shad_rng RNG (mv_prog c) (mv_prog_len c))
      (RPS : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))))
      (RSS : ExecF.rng RNG (shadow_of (sp + -88)) 1)
      (y11 : word)
      (y12 : word)
      (y13 : word)
      (y14 : word)
      (y15 : word)
      (y16 : word)
      (y17 : word)
      (m2 : mem)
      (MU2 : munch [(V_A F + 16, V_A F + 24); (sp + -88, sp + -88 + 8); (sp + -96 - 64, sp + -96)] m1 m2)
      (WM2 : wmono psegs m1 m2)
      (MI2 : mem_inv psegs m2)
      (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c)))
      (PB2 : u8ro psegs m2 (mv_prog c) (to_bytes (d_prog d)))
      (ST2 : stk psegs m2 (ac_lo F) (sp + -96))
      (NC2 : rw_cells psegs m2 (sp + -88) [C8 (wz 0)])
      (SHB2 : shbase_ok psegs m2)
      (SZV2 : shz0 psegs m2 (V_A F) VSIZE)
      (SZP2 : shz psegs m2 (mv_prog c) (mv_prog_len c))
      (SZOA2 : shz0 psegs m2 (sp + -88) 8)
      (ED1 : d1 = (u8DA d).2)
      (PCFE : d_pc d <= d_fe d)
      (DI1 : dinv d1)
      (MF1 : mfA 1 d d1)
      (MU02 : munch [(sp - 160, sp); (V_A F + 16, V_A F + 24)] m m2)
      (WM02 : wmono psegs m m2)
      (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F)
      (SZ0K : forall m' : mem, munch [(sp - 160, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A)
      (LAD : forall b : ablk3, In b LA -> disjoint_from [(sp - 160, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b))
      (FR2 : forall nw : word, rw_cells psegs m2 (sp + -88) [C8 nw] -> A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw)
      (j2 : list byte)
      (FRW2 : rw_cells psegs m2 (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24))
      (STA2 : stk psegs m2 (ac_lo F) (ac_sp F))
      (WA : warmA F [(sp - 160, sp); (V_A F + 16, V_A F + 24)] [])
      (SI : scr_ivsA LA [])
      (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv)
      (d2 : DS)
      (s2 : PStateA)
      (RNG2 : footprint)
      (FPLE2 : ITreeAU2.fp_le RNG RNG2)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (m3 : mem)
      (ZC : new_stream_siteA_r2.ZS.zsite_commonA AI glob_shzA F s s2 d1 LA LBL (sp + -96) m2 m3 errv)
      (VH3 : new_stream_siteA_r2.AS.vhull_okA RNG2 m3 (new_stream_siteA_r2.AS.V_A F))
      (CASE : exists (p : aptrA) (A : Z), d2 = new_stream_siteA_r2.ZA.zgrantA d1 p (16 + 112) /\ a0 = wz (A + 16) /\ ABase.ablock_range A (16 + 112) /\ new_stream_siteA_r2.DSt.d_live d1 + (16 + 112) <= 4194304 /\ new_stream_siteA_r2.VC.VAT psegs m3 (new_stream_siteA_r2.AS.V_A F) (new_stream_siteA_r2.VC.set_arena (set_pc c (u8_pc c)) A (new_stream_siteA_r2.VC.mv_live (set_pc c (u8_pc c)) + (16 + 112))) /\ new_stream_siteA_r2.VR.vm_rel hp (new_stream_siteA_r2.AS.ac_pay F) (new_stream_siteA_r2.AS.ac_cfg F) d2 (new_stream_siteA_r2.VC.set_arena (set_pc c (u8_pc c)) A (new_stream_siteA_r2.VC.mv_live (set_pc c (u8_pc c)) + (16 + 112))) /\ new_stream_siteA_r2.VR.vm_wf d2 /\ new_stream_siteA_r2.VR.arena_chain psegs m3 A (new_stream_siteA_r2.DSt.d_arena d2) ((p, A, 16 + 112) :: LA) /\ new_stream_siteA_r2.AS.scratch_okA m3 d2 ((p, A, 16 + 112) :: LA) /\ AHEAPa (new_stream_siteA_r2.AS.ac_L F) RNG2 (new_stream_siteA_r2.MA.psa_m s2) (new_stream_siteA_r2.MI.LBa F ((p, A, 16 + 112) :: LA) LBL) m3 /\ LIB m3 d1 (new_stream_siteA_r2.AS.pws (set_pc c (u8_pc c))) LA LBL /\ rw_cells psegs m3 (A + 16) new_stream_siteA_r2.ns_streamA /\ ExecF.rng RNG2 A (16 + 112) /\ ExecF.rng RNG2 (AsanEmbed.shad A) (AsanEmbed.shlen (16 + 112 + 7)))
      (MI3 : mem_inv psegs m3)
      (STA3 : stk psegs m3 (new_stream_siteA_r2.ZS.AS.ac_lo F) (new_stream_siteA_r2.ZS.AS.ac_sp F))
      (ERR3 : rw_cells psegs m3 RERRNO_A [C4 errv])
      (AUX3 : rauxv_okA m3 (new_stream_siteA_r2.ZS.AS.ac_ab F))
      (SOE3 : new_stream_siteA_r2.ZS.MA.psa_so s2 = new_stream_siteA_r2.ZS.MA.psa_so s)
      (AEF3 : new_stream_siteA_r2.ZS.VR.aef_cells psegs PAEF_BLOCK PAEF_EXT m3 d1)
      (SO3 : stdout_file m3 (new_stream_siteA_r2.ZS.MA.psa_so s2))
      (PAY3 : bytes_at psegs m3 (new_stream_siteA_r2.ZS.AS.ac_pay F) (to_bytes (new_stream_siteA_r2.ZS.DSt.d_prog d1)))
      (CFG3 : bytes_at psegs m3 (new_stream_siteA_r2.ZS.AS.ac_cfg F) (to_bytes (new_stream_siteA_r2.ZS.DSt.d_cfg d1)))
      (UP3 : new_stream_siteA_r2.ZS.AS.astdout_ptr_cells m3)
      (RT3 : RtCellsA.rt_cellsA m3)
      (SZ3 : stk_shz0 psegs m3 (new_stream_siteA_r2.ZS.AS.ac_sp F) new_stream_siteA_r2.ZS.AS.ARM_STACK_A)
      (SW3 : stk_shw psegs m3 (new_stream_siteA_r2.ZS.AS.ac_sp F) new_stream_siteA_r2.ZS.AS.ARM_STACK_A)
      (SZV3 : shz0 psegs m3 (new_stream_siteA_r2.ZS.AS.V_A F) new_stream_siteA_r2.ZS.AS.A_V_SIZE)
      (GS3 : glob_shzA m3)
      (FRK3 : forall (A0 : Z) (cs : list cell), rw_cells psegs m2 A0 cs -> sp + -96 <= A0 -> A0 + Z.of_nat (cells_size cs) <= 2 ^ 47 -> rw_cells psegs m3 A0 cs)
      (PR23 : new_stream_siteA_r2.ZS.AS.presFA AI F (new_stream_siteA_r2.ZS.AS.winVA F) m2 m3)
      (ZP3 : new_stream_siteA_r2.ZS.ZA.zpresA AI (new_stream_siteA_r2.ZS.MI.LBa F LA LBL) (sp + -96) (new_stream_siteA_r2.ZS.AS.V_A F) m2 m3)
      (HP2 : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m2)
      (PEN2m : PenvA.penvA_m m2)
      (PEN2r : PenvA.penvA_rng RNG)
      (FRW3 : rw_cells psegs m3 (sp + -96) (A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24))
      (ST3 : stk psegs m3 (ac_lo F) (sp + -96))
      (PR03 : presFA AI F (winVA F) m m3)
      (WR03 : forall a : Z, 0 <= a < 2 ^ 64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m3 (wa a) <> None),
    implMDA RNG2 ((if negb (true, d2).1 then ret None else lv <- dsl_choice 11;; bs <- dsl_choice 8;; wrap <- dsl_choice 3;; mlc <- dsl_choice 9;; stc <- dsl_choice 5;; ' (os, zr) <- zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => Deflate.deflateInit2_m hk {| zc_input := []; zc_avail_out := 0; zc_strm := zstrm0 |} (-1 + Z.of_N lv) Z_DEFLATED (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap) (1 + Z.of_N mlc) (Z.of_N stc));; znote psa_so set_so_psa (DslBytes.s "want_def lvl=" ++ sdecZ (-1 + Z.of_N lv) ++ DslBytes.s " wb=" ++ sdecZ (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap) ++ DslBytes.s " ml=" ++ sdecZ (1 + Z.of_N mlc) ++ DslBytes.s " st=" ++ sdecZ (Z.of_N stc) ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ nl);;; match os with | Some ds => if zr_rc zr =? Z_OK then slot <- dsl_hput Lz (z_killD ZKD ZKI) K_DEF (Some (ZO_def (zr_strm zr) ds)) (ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap + WB_BIAS);; ret (Some (slot, ZArmsGen.wb_of (if (8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N then 9 else 8 + Z.of_N bs) wrap + WB_BIAS, zr_strm zr, ds)) else ret None | None => ret None end) (true, d2).2) s2 (fun (r : option ZArmsGen.defh * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => AFpZone.fpk (ac_L F) RNG RNG' /\ want_def_siteA_r2.wdA_postA3 LIB hp AI glob_shzA F d m LA hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms') (MS (mkR (wz A_wdsegA.A_WD_RET_NEW) (wz (sp + -96)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) x9 a0 a1 a2 a3 a4 a5 a6 a7 (wz (V_A F)) x19 x20 x21 x22 x23 (wz SHB) x25 x26 x27 t3 t4 t5 t6) FR (ret_pc (wz A_wdsegA.A_WD_RET_NEW)) fc None m3 (PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv hn x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab kb IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN DI SF0 SF3 HTR FTR PLP ROOM RSV sp FSZ S1SP SZW SWW RA2 FRM0 MO0 ALO ALS AAB AB47 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS AL AH SP16 SPLO HNF STL FSTKk d1 EG REL1 WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT WFC PRE PB SHB0 SZV0 SZP0 RVA RPA VIMA PLP' ZV ZH m1 MU1 WM1 MI1 ST1 j0 FR1 SHB1 DJF V1 WFc ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO PB1 LOA SZV1 SZP1 SZOA NC1 EBUF INHb RPG WPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MU2 WM2 MI2 V2 PB2 ST2 NC2 SHB2 SZV2 SZP2 SZOA2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2 j2 FRW2 STA2 WA SI MO2 d2 s2 RNG2 FPLE2 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m3 ZC VH3 CASE MI3 STA3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 RT3 SZ3 SW3 SZV3 GS3 FRK3 PR23 ZP3 HP2 PEN2m PEN2r FRW3 ST3 PR03 WR03.
        destruct CASE as (p & A & -> & -> & BR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BLK3 & RA3 & RSA3).
        set (c2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrowA_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
        set (d2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d1 p (16 + 112)) in *.
        assert (DI2 : dinv d2)
          by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zgrantA_dinv; [exact DI1| lia| exact LIVE]).
        (* the model's five choices: dsl_u8 reads (wd_choices5A) *)
        cbv beta iota delta [negb].
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 11)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 8)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 3)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta zeta.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 9)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice 5)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5));
          [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dsl_choice_runA|].
        cbv beta zeta.
        destruct (wd_choices5A (ac_pay F) (ac_cfg F) d2 c2 REL3 WF3 DI2)
          as (R5 & W5 & D5 & MF5 & K5 & ELV & EWB & EML & EST).
        (* the fresh z_stream q = A + 16 in the granted block *)
        set (q := A + 16) in *.
        pose proof BR as (BK & BN0 & BTOP & B16).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
        assert (INQ : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
        { apply in_or_app. left. apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG2 (psa_m s2)
                    (LBa F ((p, A, 16 + 112) :: LA) LBL) m3 p A (16 + 112) q 112 HP3 INQ ltac:(unfold q; lia)
                    ltac:(unfold q; lia) ltac:(lia)) as (SHQ & _ & RQ & _).
        assert (SZQ : shz0 psegs m3 q 112)
          by (apply wd_shz_al_shz0; [unfold q; lia| lia| unfold q; Z.div_mod_to_equations; lia| exact SHQ]).
        assert (RQS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) 14).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSA3| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB, q;
            rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        (* ==== the hooks: new_stream has stored them (the payload BLK3 is A_newstreamSA.ns_streamA); there is no
           machine step here, so the ASan text's memory after the hook stores is m3 itself ==== *)
        pose proof (munch_refl [(q + 64, q + 88)] m3) as MU4. pose proof (wmono_refl psegs m3) as WM4.
        pose proof MI3 as MI4.
        assert (BLK4 : rw_cells psegs m3 q [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrAU.f_fa_zalloc_hook);
                                              C8 (wz AddrAU.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)])
          by exact BLK3.
        (* the opened invariant after the grant (m3, d2, c2, the grown arena) *)
        assert (LR3g : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
        { apply (ll_arenaA _ _ LAWS m3 d2 (pws c2) LA LBL d1 p A (16 + 112)); try reflexivity. exact LR3. }
        assert (MO3 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
        { split; [exact V3|]. split; [exact REL3|]. split; [exact WF3|]. split; [exact CH3|]. split; [exact SCR3|].
          split; [exact HP3|]. split; [exact LR3g|]. split; [exact AEF3|]. split; [exact SO3|].
          split; [exact PAY3|]. split; [exact CFG3|].
          assert (EP2 : d_prog d2 = d_prog d) by exact KPg. assert (EC2 : d_cfg d2 = d_cfg d) by exact KCf.
          rewrite EBUF, EP2, EC2. unfold ab3_addr, ab3_size. cbn [fst snd].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
          split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
          split; [exact VH3|].
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                       | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                       | exact ACI_DSLC | exact ACI_ERRNO ].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
        (* the reads' premises at m3 (ArmReadA.rd_pre_ofA), then through the hooks' stores *)
        assert (PLP2 : 0 < zlength (d_prog d2)) by (change (d_prog d2) with (d_prog d1); rewrite KPg; exact PLP).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 AOK
                    (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ MO3))) PLP2)
          as (WFC3 & PRE3 & PB3 & SHB3 & SZV3' & SZP3 & RVA3 & RPA3 & VIMA3 & PLP3).
        assert (BUFAP : ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= A \/ A + (16 + 112) <= ab3_addr (ac_buf F)).
        { pose proof (wd_blk_apart_new (ac_L F) RNG2 (psa_m s2) m3 (ac_lb F) (LA ++ LBL) (ac_fk F) (ac_buf F) (p, A, 16 + 112)
                        HP3 INB) as X. exact X. }
        rewrite EBUF in BUFAP. unfold ab3_addr, ab3_size in BUFAP. cbn [fst snd] in BUFAP.
        assert (VQ : V_A F + 648 <= A \/ A + (16 + 112) <= V_A F).
        { destruct VFK as (cf & INF & VSZ).
          assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
            by (apply in_or_app; right; exact INF).
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INQ INF'
                      ltac:(discriminate)) as [DJ|DJ]; cbn in DJ; unfold V_A, A_V_OFF, A_V_SIZE in *; lia. }
        assert (QBAND : q + 88 <= SHB \/ SHB + 2 ^ 44 <= q + 64) by (unfold q, SHB; lia).
        unfold VSIZE in *.
        assert (V4 : VAT psegs m3 (V_A F) c2).
        { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size.
          cbn [disjoint_from]. unfold VSIZE. split; [unfold q; lia| exact I]. }
        assert (PB4 : u8ro psegs m3 (mv_prog c2) (to_bytes (d_prog d2))).
        { eapply u8ro_transport; [exact PB3| exact MU4|]. cbn [disjoint_from]. split; [| exact I].
          unfold to_bytes. rewrite length_map. change (d_prog d2) with (d_prog d1). change (mv_prog c2) with (mv_prog c).
          rewrite KPg, E1. unfold zlength in *. unfold q.
          first [ (clear - BUFAP IB1 IB2 IB3; lia) | lia ]. }   (*      (         ): 1.9 s u over the whole context *)
        assert (SZV4 : shz0 psegs m3 (V_A F) 648).
        { unfold shz0 in *. eapply wd_u8ro_shadow_keep2; [exact SZV3'| exact MU4| lia| | exact QBAND].
          rewrite repeat_length. apply wd_shadow_end_band; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
        assert (SZP4 : shz psegs m3 (mv_prog c2) (mv_prog_len c2)).
        { destruct SZP3 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
          eapply wd_u8ro_shadow_keep2; [exact SZU0| exact MU4| unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia| | exact QBAND].
          unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
          pose proof (nshz_pos (mv_prog c2) (mv_prog_len c2) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia) ltac:(first [exact PLP3| lia])) as NP.
          pose proof (wd_shadow_end_band (mv_prog c2) (mv_prog_len c2) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia) ltac:(first [exact PLP3| lia])
                        ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA3; lia)) as SE. first [ (clear - NP SE; lia) | lia ]. }
        (* ==== the five choices and deflateInit2_'s call (A_wdwalkAW.wd_choiceA: on the both image five dsl_u8 CALLS at
           sp - 96, so the lemma takes the free stack below want_def's frame and the shadow base, and hands them on) ==== *)
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_choiceA with (v := c2) (q := q) (lo := ac_lo F).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, _ => idtac
             | |- _ => first [ exact V4 | exact PB4 | exact MI4 | exact PRE3 | exact PLP3 | exact SZV4 | exact SZP4
                             | exact RVA | exact RPA3 | exact VIMA | exact ST3 | exact SHB3
                             | (rngk FPLE2; [ assumption])
                             | (rngkx FPLE2 FSTKk)
                             | assumption
                             (*      (         ): the bounds on the few facts they read first, every whole-context lia last
                                (6.6 s u, then 3.3 s u with the exacts after the lias) *)
                             | (unfold zu64; clear - ALS ALO AL AH FSZ SPLO AAB AB47 BK BN0 BTOP B16 VT; try unfold q in *; lia)
                             | (clear - ALS ALO AL AH FSZ SPLO AAB AB47 BK BN0 BTOP B16 VT; try unfold q in *; lia)
                             | (unfold VSIZE in *; clear - ALS ALO AL AH FSZ SPLO AAB AB47 BK BN0 BTOP B16 VT RV VIM; try unfold q in *; lia)
                             | (change (mv_prog c2) with (mv_prog c); change (mv_prog_len c2) with (mv_prog_len c);
                                clear - PBLO E1 E2 ALS ALO AL AH FSZ SPLO AAB AB47 BK BN0 BTOP B16 VT; lia)
                             | (unfold zu64; lia) | lia | (unfold q; lia)
                             | (unfold VSIZE; lia)
                             | (change (mv_prog c2) with (mv_prog c); change (mv_prog_len c2) with (mv_prog_len c); lia)
                             | idtac ]
             end.
        intros m5 MU5 WM5 MI5 V5 PB5 ST5k SHB5k SZV5 SZP5.
        (* wd_u8ro_shadow_keep2 for a step with TWO windows (the choices' store in V and dsl_u8's frame on the stack) *)
        assert (KW3 : forall (mA mB : mem) lo1 hi1 lo2 hi2 P0 (bs0 : list byte),
                  u8ro psegs mA (shadow_of P0) bs0 -> munch [(lo1, hi1); (lo2, hi2)] mA mB -> 0 <= P0 ->
                  shadow_of P0 + Z.of_nat (length bs0) <= SHB + 2 ^ 44 ->
                  hi1 <= SHB \/ SHB + 2 ^ 44 <= lo1 -> hi2 <= SHB \/ SHB + 2 ^ 44 <= lo2 ->
                  u8ro psegs mB (shadow_of P0) bs0).
        { intros mA mB lo1 hi1 lo2 hi2 P0 bs0 HK MUK HPK HLK HK1 HK2. eapply u8ro_transport; [exact HK| exact MUK|].
          clear - HPK HLK HK1 HK2.   (*      (         ): this general fact needs none of the proof's context (9.8 s u) *)
          cbn [disjoint_from].
          assert (SLK : SHB <= shadow_of P0)
            by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
          split; [lia| split; [lia| exact I]]. }
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        cbn [fst snd].
        (* the model's five values = the machine's (wd_choices5A) *)
        rewrite ELV, EML, EST.
        match goal with |- context [ZArmsGen.wb_of ?b ?w] =>
          replace (ZArmsGen.wb_of b w) with (A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) by (rewrite <- EWB; reflexivity)
        end.
        set (d5 := snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 5
                     (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 9
                        (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 3
                           (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 8
                              (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA 11 d2)))))))))) in *.
        (* ==== deflateInit2_(q, level, 8, wb, ml, st, "1.3.1", 112) (A_d2wStmt.deflateInit2_stmtA) ==== *)
        assert (MU35 : munch [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)] m3 m5).
        { eapply munch_trans; [eapply munch_weaken; [| exact MU4]| eapply munch_weaken; [| exact MU5]];
            unfold sub_fp; cbn [outside]; intros; lia. }
        assert (WM35 : wmono psegs m3 m5) by (eapply wmono_trans; [exact WM4| exact WM5]).
        assert (FW35 : Forall (fun iv => AddrAU.img_hi <= fst iv)
                         [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)]).
        { apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst]; unfold q in *;
            lia. }
        assert (FS35 : Forall (fun iv => snd iv <= SHB \/ SHB + 2 ^ 44 <= fst iv)
                         [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)]).
        { apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd];
            unfold q, SHB in *; lia. }
        assert (HP5 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m5).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP3| exact MU35| exact WM35|].
          destruct VFK as (cf & INF & VSZ).
          apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range.
          - right; left. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
            split; [exact INQ|]. cbn. unfold q. lia.
          - right; left. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)).
            split; [apply in_or_app; right; exact INF|]. cbn. unfold V_A, A_V_OFF, A_V_SIZE in *. lia.
          - (* dsl_u8's frame: application memory above the allocator's stack floor *)
            left. left. first [ (clear - ALS ALO AL FSZ SPLO AAB AB47; lia) | lia ]. }
        assert (GS5 : glob_shzA m5) by (eapply wd_glob_keep; [exact MU35| exact WM35| exact FS35| exact GS3]).
        destruct (VERS m5 MI5 GS5) as (VB5 & VS5).
        assert (RT5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m5)
          by (eapply wd_rt_cells_keep; [exact MU35| exact WM35| exact FW35| exact RT3]).
        destruct K5 as (K5p & K5c & K5f & K5h & K5t & K5a & K5b & K5s & K5n & K5o & K5w & K5g & K5r & K5l & _).
        assert (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d5).
        { pose proof (wd_aef_keep m3 m5 _ d1 MU35 WM35 FW35 AEF3) as X.
          unfold aef_cells in *. rewrite K5c, K5s, K5n. exact X. }
        assert (ST5 : stk psegs m5 (ac_lo F) (sp + -96)) by exact ST5k.
        assert (SZ5 : stk_shz0 psegs m5 (sp + -96) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_STACK_A).
        { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_STACK_A in *. unfold ARM_STACK_A in SZ3.
          (*      (         ): the bounds on the stack facts alone (2.9 / 3.1 s u with whole-context lias) *)
          assert (S5 : shz0 psegs m5 (ac_sp F - 131072) 131072)
            by (eapply wd_shz0_keep; [exact MU35| exact FS35| | | | exact SZ3];
                first [ (clear - ALS ALO AL AH FSZ SPLO AAB AB47; lia) | lia ]).
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072).
          all: first [ exact S5 | (clear - ALS ALO AL AH FSZ SPLO AAB AB47; lia) | lia ]. }
        assert (ZS5 : rw_cells psegs m5 q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA.
          eapply rw_cells_transport; [exact BLK4| exact MU5| exact WM5|].
          cbn [cells_size csize Nat.add disjoint_from]. unfold q in *.
          split; [first [ (clear - VQ BK BN0 BTOP B16 ALS ALO AL FSZ SPLO; lia) | lia ]|
                  split; [first [ (clear - VQ BK BN0 BTOP B16 ALS ALO AL FSZ SPLO; lia) | lia ]| exact I]]. }
        assert (SZQ5 : shz0 psegs m5 q 112)
          by (eapply wd_shz0_keep; [exact MU35| exact FS35| unfold q; lia| lia| unfold q; lia| exact SZQ]).
        assert (RQS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG2 (shadow_of q) (Z.of_nat (nshz q 112))).
        { replace (Z.of_nat (nshz q 112)) with 14; [exact RQS|].
          unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold q; lia). change (2 ^ 3) with 8. unfold q in *.
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations; lia. }
        assert (RLV : -1 <= A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2)) <= 9).
        { unfold A_wdwalkA.wdA_lv. pose proof (Z.mod_pos_bound (u8_val c2 (to_bytes (d_prog d2))) 11 ltac:(lia)). lia. }
        assert (RWB : -16 <= A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2)) <= 32).
        { unfold A_wdwalkA.wdA_wb, A_wdsegA.wbA. cbv zeta.
          pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx c2) (to_bytes (d_prog d2))) 8 ltac:(lia)).
          repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
        assert (RML : 1 <= A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2)) <= 9).
        { unfold A_wdwalkA.wdA_ml.
          pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c2))) (to_bytes (d_prog d2))) 9
                        ltac:(lia)). lia. }
        assert (RST : 0 <= A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2)) <= 4).
        { unfold A_wdwalkA.wdA_st.
          pose proof (Z.mod_pos_bound (u8_val (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx (A_wdwalkA.vnx c2))))
                                        (to_bytes (d_prog d2))) 5 ltac:(lia)). lia. }
        assert (LBR5 : lbl_relA (d_blocks d5) LBL).
        { rewrite K5b. change (d_blocks d2) with (d_blocks d1). rewrite KBl.
          pose proof LR as (HA0 & _ & _ & LBR0 & _). exact LBR0. }
        assert (AN5 : d_alloc_n d5 = d_alloc_n d) by (rewrite K5n; exact KAn).
        pose proof (di_wf _ D5) as WF5'. pose proof (di_ids _ D5) as IDS5.
        (* ==== the invariant at deflateInit2_'s call (pc-inflate's A_wisiteA, replayed) ==== *)
        assert (MCC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt LIB hp AI glob_shzA).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA.minvc_close_callA_fpk.
          all: first [ exact GS_FRAME | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                     | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG ]. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGA.minvc_close_callA_fpk_stmt in MCC.
        (* the blocks before the grant: apart from the new block and from V's frame, inside the heap's bounds *)
        assert (OB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  (ab3_addr b + ab3_size b <= A \/ A + (16 + 112) <= ab3_addr b)
                  /\ (ab3_addr b + ab3_size b <= V_A F \/ V_A F + 648 <= ab3_addr b)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
        { intros b Hb.
          pose proof (wd_blk_apart_in2 _ _ _ _ (ac_lb F) (LA ++ LBL) (ac_fk F) b (p, A, 16 + 112) HP3 Hb) as D1.
          destruct VFK as (cf & INF & VSZ).
          assert (INb : In (to_ablock b) (LBa F ((p, A, 16 + 112) :: LA) LBL)).
          { apply in_or_app; left; apply in_map. apply in_app_or in Hb as [Hb|Hb]; apply in_or_app;
              [left; exact Hb| right; right; exact Hb]. }
          assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F ((p, A, 16 + 112) :: LA) LBL))
            by (apply in_or_app; right; exact INF).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb) as (B0 & _ & BB).
          destruct b as [[pb0 Ab0] kb0].
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INF'
                      ltac:(discriminate)) as [DJ|DJ];
            cbn in DJ, B0, BB; unfold ab3_addr, ab3_size in D1 |- *; cbn [fst snd] in D1 |- *;
            unfold V_A, A_V_OFF, A_V_SIZE in VSZ |- *; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0 |- *;
            clear - D1 DJ B0 BB VSZ; repeat split; lia. }
        assert (OUT35 : forall a, 0 <= a < 2^64 ->
                  (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
                   \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
                  outside [(q + 64, q + 88); (V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)] a).
        { assert (OBL : forall b, In b LBL \/ In b (lib_arenaA LA) -> In b (ac_lb F ++ LA ++ LBL)).
          { intros b [Hb|Hb]; apply in_or_app; right; apply in_or_app; [right; exact Hb| left].
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_lib_arenaA; exact Hb. }
          intros a Ha HA.
          destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|(a' & Ha' & ->)]]].
          - pose proof (OB b (OBL b (or_introl Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
            clear - O1 O2 O4 Hr ALO ALS SPLO. repeat split; lia.
          - pose proof (OB b (OBL b (or_intror Hb))) as (O1 & O2 & O3 & O4). cbn [outside]. unfold q.
            clear - O1 O2 O4 Hr ALO ALS SPLO. repeat split; lia.
          - unfold A_DSLC_LO, A_DSLC_HI in Hd. cbn [outside]. unfold q. clear - Hd BK VIM LOA. repeat split; lia.
          - assert (A' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= a' < ATOP).
            { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)];
                [pose proof (OB b (OBL b (or_introl Hb))) as (_ & _ & O3 & O4)
                | pose proof (OB b (OBL b (or_intror Hb))) as (_ & _ & O3 & O4)]; clear - O3 O4 Hr; lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A' AH. unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
            cbn [outside]. unfold SHB in SB, QBAND. clear - SB QBAND VBAND LOA. repeat split; lia. }
        (* the library before the grant, at its header map, carried to m5 *)
        pose proof LR3 as (HAo & LXo3).
        pose proof LXo3 as (_ & _ & LBRo & _ & _ & HL4 & _).
        assert (LXo5 : librepAx srep_defA srep_infA trepA tfpA m5 d1 (pws (set_pc c (u8_pc c))) LA LBL HAo)
          by (eapply wd_libx_munch; [exact LXo3| exact MU35| exact WM35| exact OUT35]).
        (* the library at the grown list at m3 *)
        assert (LR4 : LIB m3 d2 (pws c2) ((p, A, 16 + 112) :: LA) LBL).
        { exists HAo. pose proof REPL as (_ & _ & _ & _ & _ & _ & TRA & _).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m3 d1 d2);
            [| reflexivity| reflexivity| reflexivity].
          eapply wd_libx_munch; [exact LXo3| exact MU4| exact WM4|].
          intros a Ha HA. pose proof (OUT35 a Ha HA) as (O1 & _ & _). split; [exact O1| exact I]. }
        assert (HP4 : AHEAPa (ac_L F) RNG2 (psa_m s2) (LBa F ((p, A, 16 + 112) :: LA) LBL) m3).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP3| exact MU4| exact WM4|].
          constructor; [| constructor]. cbn [fst snd]. right; left.
          exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
          split; [exact INQ| cbn; unfold q; lia]. }
        (* m3: the hooks' stores lie in the new stream's payload (A_pendGA.minvc_close_callA_fpk) *)
        assert (MO4 : MemInvAo LIB hp AI glob_shzA F RNG2 d2 s2 m3 c2 ((p, A, 16 + 112) :: LA) LBL errv).
        { eapply (MCC LIB F RNG2 RNG2 d2 d2 s2 s2 m3 m3 c2 ((p, A, 16 + 112) :: LA) LBL [] errv (sp + -96)
                    (fun a => q + 64 <= a < q + 88)).
          - exact AOK.
          - exact MO3.
          - clear - SPLO ALS. lia.
          - clear - FSZ. lia.
          - fprf.
          - intros a Ha _ NX. split; [apply MU4; rewrite wa_unsigned by lia; cbn [outside]; split; [exact NX| exact I]| apply WM4].
          - intros a Xa. left. exists (p, A, 16 + 112). split.
            + unfold lib_arenaA. cbn [length]. replace (S (length LA) - 3)%nat with (S (length LA - 3)) by (clear - HL4; lia).
              cbn [firstn]. left. reflexivity.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. cbv beta in Xa. unfold q in Xa. clear - Xa. lia.
          - exact HP4.
          - reflexivity.
          - eapply wd_aef_cells_munch; [exact AEF3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn [fst]. unfold q.
            clear - BK. lia.
          - exact MI4.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP3| exact HP4| exact RT3].
          - eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4|]. cbn [disjoint_from]. unfold q.
            split; [clear - BK ALO AL; lia| exact I].
          - exact REL3.
          - exact WF3.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - exact LR4. }
        (* m5: the choices' store is V's pc word (minvo_closeWD) *)
        assert (MO5 : MemInvAo LIB hp AI glob_shzA F RNG2 d5 s2 m5 (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv).
        { pose proof MO4 as (_ & _ & _ & _ & SCR4 & _ & _ & _ & SO4 & _ & _ & _ & _ & _ & _ & _ & _ & STK4 & _ & _ & SZ04 & _).
          eapply (minvo_closeWD F RNG2 d2 d5 s2 m3 m5 [(V_A F + 16, V_A F + 24); (sp + -96 - 16, sp + -96)] [] c2
                    (A_wdwalkA.wdA_v5 c2));
            [exact MO4| exact AOK| exact MU5| exact WM5| | intros iv []| exact MI5| | | | | exact V5| exact R5| exact W5
            | reflexivity| reflexivity| exact K5a| exact K5h| exact K5t| exact K5b| exact K5p| exact K5c| exact K5s
            | exact K5n].
          - constructor; [| constructor; [| apply warmA_nil]].
            + right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia.
            + (* dsl_u8's 16-byte frame, in the arm's stack *) left. cbn [fst snd].
              first [ (clear - ALS ALO AL FSZ SPLO; lia) | lia ].
          - (* the free stack: above want_def's frame it rides through (the windows end at sp - 96); below it the
               choice lemma hands it on.      (         ): the bounds on the stack facts alone (1.6 s u each) *)
            destruct (stk_split psegs m3 (ac_lo F) (sp + -96) (ac_sp F) STK4
                        ltac:(first [ (clear - ALS ALO AL FSZ SPLO; lia) | lia ])) as [_ STU4].
            eapply (stk_merge psegs m5 (ac_lo F) (sp + -96) (ac_sp F));
              [exact ST5k| | first [ (clear - ALS ALO AL FSZ SPLO; lia) | lia ]].
            eapply stk_transport_disjoint; [exact STU4| exact MU5| exact WM5|]. cbn [disjoint_from].
            split; [clear - VT ALO ALS SPLO; lia| split; [first [ (clear - FSZ SPLO; lia) | lia ]| exact I]].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO4| exact MU5| exact WM5| |];
              cbn [disjoint_from]; repeat split; clear - VIM LOA; lia.
          - unfold stk_shz0, shz0 in SZ04 |- *. unfold ARM_STACK_A in SZ04 |- *.
            eapply (KW3 m3 m5); [exact SZ04| exact MU5| clear - ALS ALO AL; lia| | unfold SHB; clear - VBAND; lia
                                | unfold SHB; clear - LOA; lia].
            rewrite repeat_length. apply wd_shadow_end_band; clear - ALS ALO AL AAB AB47; lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
              [exact SCR4| exact K5t| exact MU5| exact WM5| | | | | ];
              try (cbn [disjoint_from]; split; [clear - VIM; lia| split; [clear - VIM LOA; lia| exact I]]).
            intros b [<-|Hb]; cbn [disjoint_from]; (split; [| split; [| exact I]]).
            + unfold ab3_addr, ab3_size. cbn [fst snd]. clear - VQ. lia.
            + unfold ab3_addr, ab3_size. cbn [fst snd]. first [ (clear - BK BN0 BTOP B16 ALS ALO AL FSZ SPLO; lia) | lia ].
            + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & O2 & _). clear - O2. lia.
            + pose proof (OB b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & _ & _ & O4).
              clear - O4 ALO ALS SPLO. lia. }
        (* the same invariant at the library's header map before the grant (A_pendCloseA's input) *)
        pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TRA & TRC & TRB & TRT).
        assert (LX5 : librepAx srep_defA srep_infA trepA tfpA m5 d5 (pws (A_wdwalkA.wdA_v5 c2)) ((p, A, 16 + 112) :: LA) LBL HAo).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_arenaA srep_defA srep_infA trepA tfpA TRA).
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m5 d1 d5);
            [exact LXo5| rewrite K5h; reflexivity| rewrite K5t; reflexivity| rewrite K5b; reflexivity]. }
        assert (MO5h : MemInvAo (librepAH srep_defA srep_infA trepA tfpA HAo) hp AI glob_shzA F RNG2 d5 s2 m5
                         (A_wdwalkA.wdA_v5 c2) ((p, A, 16 + 112) :: LA) LBL errv)
          by (eapply wd_minvo_swap; [exact MO5| exact LX5]).
        pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_TICKS_MAX in RM2.
        assert (ESP : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; clear - SPLO ALS ALO AL FSZ AAB AB47; lia).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
        { (* r2: the binders are named only once the statement is unfolded *)
          pose proof D2W as D2Wu. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA in D2Wu.
          eapply D2Wu with (L := ac_L F) (RNG := RNG2) (d := d5) (s := s2) (LB := ac_lb F ++ (p, A, 16 + 112) :: LA)
                          (LBL := LBL) (FK := ac_fk F) (m := m5) (lo := ac_lo F) (pv := q);
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.ZSTRM_SIZE_A; rewrite ?ESP.
          (* the heap, the hooks' statics, the D-state *)
          - rewrite <- app_assoc. exact HP5.
          - exact RSV.
          - exact HOOK_CI.
          - exact LBR5.
          - exact AEF5.
          - exact (vw_sched32 _ WF5').
          - exact (proj1 (vw_alloc_n _ WF5')).
          - rewrite AN5. clear - RM2. lia.
          - exact (vw_cfg _ WF5').
          - exact IDS5.
          (* the machine, the stack *)
          - exact MI5.
          - exact RT5.
          - exact ST5.
          - exact ALO.
          - unfold HIGHMEM_LO. clear - AL ALO. lia.
          - clear - SPLO ALS. lia.
          - clear - TOP FSZ. lia.
          - clear - SP16. lia.
          - exact SZ5.
          - reflexivity.
          - vm_compute. reflexivity.
          - exact FRM0.
          (* the unwinder's traces *)
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA. exact HTR.
          - exact UZ1.
          - exact FTR.
          (* the version string *)
          - exact VB5.
          - exact VS5.
          (* the z_stream *)
          - exact ZS5.
          - unfold q. clear - B16. lia.
          - unfold q. clear - BK. lia.
          - exact SZQ5.
          - unfold amem_rng, q, SHB, HIGHMEM_LO. clear - BK BTOP AH. lia.
          - unfold q. clear - BK. lia.
          - left. unfold q. clear - BTOP ALO. lia.
          - exists (p, A, 16 + 112). split; [apply in_or_app; right; left; reflexivity| unfold ab3_addr, ab3_size, q; cbn; lia].
          (* the footprint *)
          - rngkx FPLE2 FSTK.
          - rngkx FPLE2 FSTKS.
          - rngkx FPLE2 FIMG.
          - rngkx FPLE2 FIMGS.
          - exact RQ.
          - exact RQS5.
          (* the four ints *)
          - clear - RLV. lia.
          - clear - RWB. lia.
          - clear - RML. lia.
          - clear - RST. lia. }
        (* ==== after deflateInit2_ ==== *)
        cbv beta. intros [[os zr] d6] s3 RNG3 ms6 POST6. cbv beta iota in POST6.
        destruct POST6 as (FPLEI & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FRI & fcI & mI & nb & NL
                           & -> & FRM0I & EDI & DAN & NBI & NBD & LBRI & HPI & SOI & AEFI & MII & RTI & STI & SZI & KEEPI & RCR
                           & RES).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS in DAN.
        cbv beta iota delta [fst snd].
        fptr_as FPLE2 FPLEI FPLEt.
        rewrite ESP in STI, SZI.
        (* what the call keeps for want_def: the stack at and above its sp *)
        assert (KST : forall a, sp + -96 <= a < 2^47 ->
                  mI (wa a) = m5 (wa a) /\ (wview psegs m5 (wa a) <> None -> wview psegs mI (wa a) <> None)).
        { intros a Ha. apply KEEPI; [clear - Ha SPLO ALS ALO AL; lia| left; rewrite ESP; exact Ha|].
          intros [X|X].
          - unfold fp_strmA, q in X. clear - X Ha BK ALO AL SPLO ALS. lia.
          - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
            clear - X Ha SPLO ALS ALO AL. lia. }
        assert (FRWI : rw_cells psegs mI (sp + -96)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
        { assert (F5 : rw_cells psegs m5 (sp + -96)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
          { eapply rw_cells_transport; [exact FRW3| exact MU35| exact WM35|].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA. cbn [disjoint_from cells_size csize Nat.add].
            unfold q. clear - BK VT ALO AL SPLO ALS. repeat split; lia. }
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact F5|]. intros x Hx.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA in Hx. cbn [cells_size csize Nat.add] in Hx.
          destruct (KST x ltac:(clear - Hx FSZ SPLO ALS AAB AB47; lia)) as [E W].
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq; assumption. }
        (* ==== s7 = rc; dsl_note(V, "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n", ..) (A_wdsegAW.wdA_c2) ==== *)
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegAW.wdA_c2.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
        set (LV := A_wdwalkA.wdA_lv c2 (to_bytes (d_prog d2))) in *.
        set (WB := A_wdwalkA.wdA_wb c2 (to_bytes (d_prog d2))) in *.
        set (ML := A_wdwalkA.wdA_ml c2 (to_bytes (d_prog d2))) in *.
        set (ST := A_wdwalkA.wdA_st c2 (to_bytes (d_prog d2))) in *.
        fold (wd_lineW LV WB ML ST (zr_rc zr)).
        (* ---- the arm-level preservation and the callers' writability through the hooks, the reads and the call ---- *)
        assert (NXA : forall a, (A <= a < A + (16 + 112) \/ V_A F <= a < V_A F + 648
                                 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
                       ~ aclientA AI F (winVA F) a).
        { intros a XA HC. unfold aclientA in HC.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in XA.
          destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - clear - XA H1 BK VT ALO AL ALS. lia.
          - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (O1 & O2 & O3 & _).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in O3. clear - XA Hr O1 O2 O3. lia.
          - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
              as (B0 & _ & BB).
            assert (NE : bq <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A (16 + 112)).
            { intros ->. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP3) as ND.
              unfold LBa in ND. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA; [exact ND| | exact Hb].
              apply in_map_iff. exists (p, A, 16 + 112). split; [reflexivity|].
              apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP3 INb INQ NE)
              as [DJ|DJ]; cbn in DJ;
              unfold winVA, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in NWa, B0;
              clear - XA Hr DJ NWa B0; lia.
          - destruct Hi as (iv & Hiv & Hr).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI.
            unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA. clear - XA Hr HI NA BK VIM. lia.
          - assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                            (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              Z.div_mod_to_equations. lia. }
            unfold SHB in SB. clear - XA SB BK VBAND. lia. }
        (* the both image: dsl_u8's frame below want_def's is no client address either (NXA's cases, for the stack) *)
        assert (NXS : forall a, sp + -96 - 16 <= a < sp + -96 -> ~ aclientA AI F (winVA F) a).
        { intros a XA HC. unfold aclientA in HC.
          destruct HC as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - clear - H1 XA FSZ. lia.   (*      (         ): 2.8 s u over the whole context *)
          - pose proof (OB bq ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & O4).
            clear - XA Hr O4 ALO ALS SPLO. lia.
          - assert (INb : In bq (LBa F ((p, A, 16 + 112) :: LA) LBL)) by (apply in_or_app; right; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3 INb)
              as (B0 & _ & BB).
            clear - XA Hr BB ALO ALS SPLO. lia.
          - destruct Hi as (iv & Hiv & Hr).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HI. clear - XA Hr HI LOA. lia.
          - assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct Ha' as [X|(bq & Hb & Hr)]; [clear - X ALO AL ALS; lia|].
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP3
                            (in_or_app _ _ _ (or_intror Hb))) as (HB0 & _ & HB).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HB0. clear - Hr HB0 HB AH. lia. }
            assert (SB : SHB <= shadow_of a' < SHB + 2 ^ 44).
            { clear - A47. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              Z.div_mod_to_equations. lia. }
            unfold SHB in SB. clear - XA SB LOA. lia. }
        assert (PR35 : presFA AI F (winVA F) m3 m5).
        { intros a Ha HC. split; [| apply WM35]. apply MU35. rewrite wa_unsigned by lia. cbn [outside].
          assert (N1 : ~ (A <= a < A + (16 + 112))) by (intros X; exact (NXA a (or_introl X) HC)).
          assert (N2 : ~ (V_A F <= a < V_A F + 648)) by (intros X; exact (NXA a (or_intror (or_introl X)) HC)).
          assert (N3 : ~ (sp + -96 - 16 <= a < sp + -96)) by (intros X; exact (NXS a X HC)).
          unfold q. clear - N1 N2 N3. repeat split; lia. }
        assert (PRI5 : presFA AI F (winVA F) m5 mI).
        { intros a Ha HC.
          assert (NXa : ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.d2wX q a).
          { intros [X|X].
            - unfold fp_strmA, q in X. assert (XA : A <= a < A + (16 + 112)) by (clear - X; lia).
              exact (NXA a (or_introl XA) HC).
            - exact (NXA a (or_intror (or_intror X)) HC). }
          pose proof HC as HC'. unfold aclientA in HC'.
          destruct HC' as [[H1 H2]|[(bq & Hb & Hr)|[(bq & Hb & Hr & NWa)|[[Hi NA]|(a' & Ha' & NWa & ->)]]]].
          - apply KEEPI; [exact Ha| left; rewrite ESP; clear - H1 SPLO ALS FSZ; lia| exact NXa].
          - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists (to_ablock bq). split.
            + apply in_or_app; left; apply in_map. apply in_or_app; left; apply in_or_app; left; exact Hb.
            + destruct bq as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
          - apply KEEPI; [exact Ha| | exact NXa]. right; right; left. exists bq. split; [apply in_or_app; right; exact Hb| exact Hr].
          - apply KEEPI; [exact Ha| right; left; exact Hi| exact NXa].
          - destruct Ha' as [X|(bq & Hb & Hr)].
            + apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
              split; [left; clear - X ALO AL ALS; lia| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of].
            + destruct bq as [[pq|cl] bA bn]; cbn in Hr.
              * destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pq bA bn a' HP5
                            (in_or_app _ _ _ (or_intror Hb)) HPI (in_or_app _ _ _ (or_intror Hb)) Hr) as [E W].
                split; [exact E| intros _; exact W].
              * apply KEEPI; [exact Ha| | exact NXa]. right; right; right. exists a'.
                split; [right; right; exists cl, bA, bn; split; [apply in_or_app; right; exact Hb| exact Hr]|].
                symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of. }
        assert (WR0I : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                         wview psegs mI (wa a) <> None).
        { intros a Ha HB W. apply (WR03 a Ha HB) in W. apply WM35 in W.
          destruct HB as (b & Hb & Hr).
          assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
          pose proof (OB b Hb') as (O1 & _ & O3 & _).
          refine (proj2 (KEEPI a Ha _ _) W).
          - right; right; left. exists (to_ablock b). split.
            + apply in_or_app; left; apply in_map. apply in_or_app; left.
              apply in_app_or in Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb| apply in_or_app; right; right; exact Hb].
            + destruct b as [[pb0 Ab0] kb0]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. cbn. exact Hr.
          - intros [X|X].
            + unfold fp_strmA, q in X. clear - X Hr O1. lia.
            + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in O3. clear - X Hr O3. lia. }
        (* ---- the D-state: a read, the grant, five reads (grade 0), the call's ticks ---- *)
        assert (MF05 : mfA 0 d d5).
        { pose proof (vw_cur _ WF1) as (_ & PCa & _).
          assert (MFa : mfA 0 d d1) by (rewrite ED1; apply wd_mfA_u8_0; exact PCFE).
          assert (MFb : mfA 0 d1 d2) by (apply wd_mfA_zgrant; exact PCa).
          change (mfA (0 + (0 + 0)) d d5).
          eapply wd_mfA_transW; [exact MFa| eapply wd_mfA_transW; [exact MFb| exact MF5| zcst| zcst]| zcst| zcst]. }
        assert (OB5 : d_out_bytes d5 = d_out_bytes d).
        { pose proof MF05 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O _ _ _ _]. clear - O. lia. }
        assert (AN5x : 0 <= d_alloc_n d5 /\ d_alloc_n d5 + 5 < 2^31).
        { pose proof (vw_alloc_n _ W5) as AN. rewrite AN5 in AN |- *. clear - AN RM2. lia. }
        pose proof (vw_cur _ W5) as (_ & PC5 & _).
        assert (LVM : forall HA m0 (e e' : DS) ps LA0 LBL0, librepAx srep_defA srep_infA trepA tfpA m0 e ps LA0 LBL0 HA ->
                  d_h e' = d_h e -> d_t e' = d_t e -> d_blocks e' = d_blocks e -> d_arena e' = d_arena e ->
                  librepAx srep_defA srep_infA trepA tfpA m0 e' ps LA0 LBL0 HA).
        { intros HA0 m0 e e' ps LA0 LBL0 H Eh Et Eb _.
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.lrx_vmA srep_defA srep_infA trepA tfpA m0 e e' ps LA0 LBL0 HA0
                   H Eh Et Eb). }
        destruct os as [ds|].
        2: {
          (* ======== deflateInit2_ failed: the note at the library, return 0 ======== *)
          exact (wd_failA F RNG d s m c LA LBL errv hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM sp FSZ S1SP RA2 ALO ALS AAB AB47 TOP VFK VIM VAB AL AH SP16 SPLO HNF FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV ZH DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE SOE3 PR03 WR03 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l ELV EWB EML EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 VQ QBAND m5 FW35 FS35 VS5 RLV RWB RML RST AN5 IDS5 OB OUT35 HAo HL4 LXo5 SDF SIF TRF TFP TRA MO5h RM1 RM2 RM3 ESP zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt KST FRWI NXA NXS PR35 PRI5 WR0I MF05 OB5 AN5x PC5 LVM).
        }
        (* ======== deflateInit2_ gave a stream: the pending representation, the note, dsl_hput ======== *)
        exact (wd_okA F RNG d s m c LA LBL errv hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 AOK FP IB2 SF0 SF3 PLP ROOM sp FSZ S1SP RA2 ALO ALS AAB AB47 TOP VFK VIM VAB FSTK FSTKS AL AH SP16 SPLO HNF FSTKk d1 EG KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT VIMA PLP' ZV ZH DJF ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO LOA ED1 PCFE VBAND j2 s2 RNG2 m3 p A LIVE SOE3 PR03 WR03 R5 W5 D5 K5p K5c K5f K5h K5t K5a K5b K5s K5n K5o K5w K5g K5r K5l ELV EWB EML EST BK BN0 BTOP B16 PLP2 VIMA3 PLP3 VQ QBAND m5 FW35 FS35 VS5 RLV RWB RML RST AN5 IDS5 OB OUT35 HAo HL4 LXo5 TFP TRA MO5h RM1 RM2 RM3 ESP ds zr d6 s3 RNG3 FPLEI u0 u1 u2 b7 u3 u4 u5 u6 FRI fcI mI nb NL FRM0I EDI DAN NBI NBD LBRI HPI SOI AEFI MII RTI STI KEEPI RCR RES FPLEt KST FRWI NXA NXS PR35 PRI5 WR0I MF05 OB5 AN5x PC5 LVM).
  Qed.


  (** ED.3 (additive, the            ): the statement with the hn-shadow conjunct; ED.2's follows by          's lemma *)
  Theorem want_def_siteA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_def_siteA_r2_stmt3.
    intros F RNG d s m c LA LBL errv hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SF0 SF3 HTR FTR PLP ROOM RSV S1SP SZW SWW HNS RA2 FRM0.
    (* r2: the call's sp is ac_sp F; the 11-15 proof's name sp is kept for it (FSZ) *)
    remember (ac_sp F) as sp eqn:FSZ.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.WD_STACK_A in *. unfold ARM_STACK_A, KILL_STACK_A in *.
    (* r2: the 11-15 premises sp mod 16 = 0 and ac_sp F - ARM_STACK_A + WD_STACK_A <= sp, from actx_siteA *)
    assert (SP16 : sp mod 16 = 0) by (rewrite FSZ; clear - A32; Z.div_mod_to_equations; lia).
    assert (SPLO : ac_sp F - 131072 + (96 + 64 + 32768) <= sp) by (rewrite FSZ; lia).
    (* r2: hn = NULL, or the scratch word above sp with its cell, its shadow byte and its bounds.       stated under a
       unit binder so that no lia of this proof case-splits on it (a bare disjunction with a mod fact made the shadow-band
       lias of the create path 5-32 s u); destructed as (HNF tt) at the exits *)
    assert (HNF : forall _ : unit, hn = 0 \/ (hn <> 0 /\ sp <= hn /\ hn + 8 <= ac_ab F
                             /\ hn + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) /\ hn mod 8 = 0
                             /\ (exists w0, rw_cells psegs m hn [C8 w0]) /\ u8ro psegs m (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0])).
    { intros _. destruct HNS as [HN0|(HNe & HC & HSZ & HTP & HAB)]; [left; exact HN0| right].
      rewrite S1SP in HNe. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in HNe.
      assert (H8 : hn mod 8 = 0) by (rewrite HNe; clear - A32 FSZ; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|]. split; [exact HAB|]. split; [exact HTP|]. split; [exact H8|]. split; [exact HC|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_sh_ofA; [lia| exact H8| exact HSZ]. }
    clear HNS A32 FR32.   (*       the two mod facts of actx_siteA are not read below *)
    (* the stack below the arm's frame, and its footprint *)
    destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL _].
    assert (FSTKk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
    (* ==== the model's dsl_hget ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.want_defA, ZArmsGen.want_def.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_run_bind RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget Lz K_DEF)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_DEF));
      [intros s0; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.dsl_hget_runA|].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hget_sim hp (ac_pay F) (ac_cfg F) K_DEF d c REL WF) as HG.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA K_DEF d) as [g d1] eqn:EG. cbn [fst snd] in *.
    destruct HG as (REL1 & WF1 & KP1 & HG).
    (* V in target_run's fake frame, below ATOP *)
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG d s m c AOK
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO0))) PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RVA & RPA & VIMA & PLP').
    (* the walk's two word facts, once (the later calls of A_wdwalkA find them by assumption) *)
    assert (ZV : zu64 (V_A F))
      by first [ (unfold zu64; lia) | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) ].
    assert (ZH : zu64 hn) by (unfold zu64; destruct (HNF tt) as [-> | (_ & X1 & X2 & _)]; lia).
    (* ==== want_def's prologue (A_wdwalkAW.wd_enterA), to dsl_hget's entry ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_enterA RNG x1 (wz (ac_gp F)) (wz RATP_A)
              x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
    all: lazymatch goal with
         | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
         | |- _ => first [ assumption | (unfold zu64; lia) | lia | (unfold V_A, A_V_OFF, VSIZE in *; unfold zu64; lia) | idtac ]
         end.
    intros m1 MU1 WM1 MI1 ST1 [j0 FR1] SHB1.
    (* the facts dsl_hget reads, at m1: the prologue wrote only want_def's frame *)
    assert (DJF : forall A n, A + n <= sp - 96 \/ sp <= A -> disjoint_from [(sp + -96, sp)] A n)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    unfold VSIZE in *.
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|]. rewrite vcells_size. apply DJF.
      unfold VSIZE. lia. }
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv).
    (* the payload lies in the input buffer, a heap block below ATOP *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as BBUF.
    pose proof REL as (E1 & E2 & _).
    assert (PBLO : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, E2; lia).
    assert (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))).
    { eapply u8ro_transport; [exact PB| exact MU1|]. apply DJF. left.
      unfold to_bytes. rewrite length_map. rewrite E1, E2 in PBLO. unfold zlength in PBLO. lia. }
    (* the shadow facts: the shadow band lies below the run's floor *)
    assert (LOA : 0x7fff7f800000 <= sp + -96) by lia.
    assert (SZV1 : shz0 psegs m1 (V_A F) 648).
    { unfold shz0 in *. eapply wd_u8ro_shadow_keep; [exact SZV0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA. lia.
      - rewrite repeat_length. apply wd_nshz_small; unfold amem_rng, SHB, HIGHMEM_LO, A_V_SIZE in RVA; lia. }
    assert (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)).
    { destruct SZP0 as (r0 & LAST0 & SZU0). exists r0. split; [exact LAST0|].
      eapply wd_u8ro_shadow_keep; [exact SZU0| exact MU1| | | exact LOA].
      - unfold amem_rng, SHB, HIGHMEM_LO in RPA. lia.
      - unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (wd_nshz_small (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia)
                      ltac:(unfold amem_rng, SHB, HIGHMEM_LO in RPA; lia)) as NS. lia. }
    assert (SZOA : shz0 psegs m1 (sp + -88) 8).
    { unfold stk_shz0 in SZ0.
      assert (SZ0' : shz0 psegs m1 (ac_sp F - 131072) 131072).
      { unfold shz0 in *. eapply wd_u8ro_shadow_keep; [exact SZ0| exact MU1| lia| | exact LOA].
        rewrite repeat_length. apply wd_nshz_small; lia. }
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072); try lia.
      exact SZ0'. }
    assert (NC1 : rw_cells psegs m1 (sp + -88) [C8 (wz 0)])
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_frame_n; exact FR1).
    (* the payload's footprint and its shadow's: a slice of the input buffer's heap block (A_ksiteA.blk_factsK) *)
    assert (BUFF : exists pb Ab kb, ac_buf F = (pb, Ab, kb)) by (destruct (ac_buf F) as [[pb Ab] kb]; eauto).
    destruct BUFF as (pb & Ab & kb & EBUF).
    assert (INHb : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab kb) (LBa F LA LBL)).
    { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, kb). split; [reflexivity|].
      apply in_or_app. left. rewrite <- EBUF. exact INB. }
    rewrite EBUF in IB1, IB3. unfold ab3_addr, ab3_size in IB1, IB3. cbn [fst snd] in IB1, IB3.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m
                pb Ab kb (mv_prog c) (mv_prog_len c) HP INHb) as (_ & _ & RPG & WPG).
    { rewrite E1. unfold zlength in *. lia. }
    { rewrite E1, E2. lia. }
    { exact PLP'. }
    assert (RPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                    (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPG.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPG| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB, nshz in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite ?Z2Nat.id by (unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia);
        unfold amem_rng, HIGHMEM_LO in RPA; Z.div_mod_to_equations; lia. }
    (* the stack slot's footprint and its shadow byte's *)
    assert (RSS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (sp + -88)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ==== dsl_hget(V, K_DEF, &n) (A_hgetA.dsl_hget_specA) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetAW.dsl_hget_specA RNG (sp + -96) (V_A F) (sp + -88) (wz 0) c
                (to_bytes (d_prog d)) K_DEF (ac_lo F) m1 FR fc).
      all: first [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact NC1 | exact SHB1 | exact SZP1 | exact SZOA
                 | (unfold VSIZE; exact SZV1) | exact RVA | exact RPA | exact VIMA | exact FIMG | exact FV | exact FVS
                 | exact FP | exact ST1 | exact RPG | exact RPS | exact RSS | idtac ].
      all: first [ (unfold K_DEF; lia) | (unfold VSIZE; lia) | (unfold amem_rng, HIGHMEM_LO; lia) | lia
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia])
                 | idtac ]. }
    cbv beta. intros ms2 POST2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hgetA.dsl_hget_postR in POST2.
    destruct POST2 as (y11 & y12 & y13 & y14 & y15 & y16 & y17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & NC2
                       & SHB2 & SZV2 & SZP2 & SZOA2).
    (* the model's D-state after the hget: one dsl_u8 read *)
    assert (ED1 : d1 = snd (u8DA d)).
    { pose proof (f_equal snd EG) as ES.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.hgetDA,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.choiceDA in ES.
      destruct (u8DA d) as [b0 d0]. cbn [snd] in ES |- *. symmetry. exact ES. }
    pose proof (vw_cur _ WF) as (_ & PCFE & _).
    assert (DI1 : dinv d1) by (rewrite ED1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA; exact DI).
    assert (MF1 : mfA 1 d d1) by (rewrite ED1; apply wd_mfA_u8; exact PCFE).
    (* memory so far: want_def's frame and dsl_hget's below it, V's pc word *)
    assert (MU02 : munch [(sp - 160, sp); (V_A F + 16, V_A F + 24)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; cbn [outside]; intros; lia. }
    assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    (* V's fake frame lies in a client window below the shadow band or above it *)
    assert (VBAND : V_A F + 648 <= 0x7fff7000 \/ 0x10007fff8000 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* the arm stack's zero shadow rides through writes to the stack and V's pc word *)
    assert (SZ0K : forall m', munch [(sp - 160, sp); (V_A F + 16, V_A F + 24)] m m' -> stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
    { intros m' MU'. unfold ARM_STACK_A. unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU'|].
      rewrite repeat_length. cbn [disjoint_from]. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct VBAND as [VB|VB]; Z.div_mod_to_equations; repeat split; lia. }
    (* the arena blocks: heap blocks below ATOP, apart from V's fake frame *)
    assert (LAD : forall b, In b LA -> disjoint_from [(sp - 160, sp); (V_A F + 16, V_A F + 24)] (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m s LA LBL b HP INb) as BB.
      destruct VFK as (cf & INF & VSZ).
      assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
        by (apply in_or_app; right; exact INF).
      assert (INb' : In (to_ablock b) (LBa F LA LBL)) by (apply in_or_app; left; apply in_map; exact INb).
      destruct b as [[pb' Ab'] kb'].
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb' INF'
                  ltac:(discriminate)) as [DJ|DJ];
        cbn in DJ; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; cbn [disjoint_from];
        unfold V_A, A_V_OFF, A_V_SIZE in *; repeat split; lia. }
    (* want_def's frame at m2: the local n as dsl_hget left it, the saved registers untouched *)
    assert (FR2 : forall nw, rw_cells psegs m2 (sp + -88) [C8 nw] ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_frameW x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 sp m2 nw).
    { intros nw NW. exists j0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA in *.
      change (CB 8 j0 :: C8 (wz 0) :: ?r) with ([CB 8 j0] ++ [C8 (wz 0)] ++ r) in FR1.
      change (CB 8 j0 :: C8 nw :: ?r) with ([CB 8 j0] ++ [C8 nw] ++ r).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [FJ FR1].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app in FR1. destruct FR1 as [_ FRr].
      cbn [cells_size csize Nat.add] in FRr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app. split.
      - eapply rw_cells_transport; [exact FJ| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
        cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia.
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app. cbn [cells_size csize Nat.add].
        replace (sp + -96 + Z.of_nat 8) with (sp + -88) by lia. split; [exact NW|].
        replace (sp + -88 + Z.of_nat 8) with (sp + -96 + Z.of_nat 8 + Z.of_nat 8) by lia.
        eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add].
        cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    destruct g as [[slot e]|].
    - (* ======== hit: a live K_DEF stream in [slot] ======== *)
      destruct HG as (Ee & SLT & HK & pv & HRES & HPP & PVR & PW).
      rewrite HRES in NC2. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_n] in NC2 |- *. rewrite HRES. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p].
      (* the slot holds a K_DEF stream (the library's kinds law) *)
      pose proof (vw_h_len _ WF) as HL16.
      assert (INE : In e (d_h d)).
      { rewrite Ee. rewrite nthN_nth. apply nth_In. lia. }
      destruct (ll_kindsA _ _ LAWS m d (pws c) LA LBL e LR INE) as ((KD & _) & _).
      destruct (KD HK) as (z & ds & EP).
      pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) e INE) as (_ & HNR). cbn beta in HNR.
      assert (PV0 : 0 < pv) by (rewrite EP in HPP; exact (ll_hp_nzA _ _ LAWS _ _ HPP)).
      (* r2: the arm's stack at m2 (want_def's frame released), the invariant closed there, the arm-level
         preservation; both exits below start from them *)
      pose proof (FR2 _ NC2) as [j2h FRW2h].
      assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m2 (ac_lo F) (sp + -96) _ ST2 FRW2h ltac:(lia)) as X.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA in X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -96 + Z.of_nat 96) with sp in X by lia.
        rewrite <- FSZ. exact X. }
      assert (WA : warmA F [(sp - 160, sp); (V_A F + 16, V_A F + 24)] []).
      { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
        right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
      assert (SI : scr_ivsA LA []) by (intros iv []).
      destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
      assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c))).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.minvc_close_armA LIB hp AI glob_shzA);
          [exact (ll_frameA _ _ LAWS)| exact (ll_vmA _ _ LAWS)| exact GS_FRAME| exact ACI_FILE| exact ACI_BUF
          | exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| | reflexivity| | | exact V2
          | exact REL1| exact WF1| reflexivity| reflexivity| exact KAr| exact KH| exact KT| exact KBl| exact KPg| exact KCf
          | exact KSc| exact KAn].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
        - exact (SZ0K m2 MU02).
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
      assert (PR02 : presFA AI F (winVA F) m m2).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
      destruct (HNF tt) as [HN0|(HNZ & HL & HAB & HTP & H8 & (w0 & HC0) & HS0)].
      + (* hn = NULL: return pv (A_wdwalkAW.wd_hit0A) *)
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_hit0A RNG x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2 | idtac ]
             end.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
        rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.wdA_postA3. rewrite <- FSZ.
        exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m2, (set_pc c (u8_pc c)), pv.
        split; [reflexivity|]. split; [exact FRM0|].
        split; [exact MC2|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken; [exact PR02| intros a X; left; exact X]|].
        split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|].
        split; [intros a _ _ W; apply WM02; exact W|].
        split; [intros X; exfalso; exact (X HN0)|].
        split; [intros X; exfalso; exact (X HN0)|].   (* ED.3: hn's shadow byte *)
        split; [lia|]. split; [exact SLT|]. split; [lia|].
        split.
        { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k0 p0 n0] eqn:EN.
          cbn in HK, EP |- *. subst k0 p0. reflexivity. }
        rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
      + (* r2: hn = the scratch word s1 + 504 above sp: *hn = n, return pv (A_wdwalkAW.wd_hitNA) *)
        assert (H8u : forall _ : unit, hn mod 8 = 0) by (intros _; exact H8). clear H8.   (*       no mod fact for lia *)
        assert (HC2 : rw_cells psegs m2 hn [C8 w0])
          by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI); [exact AOK| exact PR02| lia| lia| exact HC0]).
        assert (SZH2 : u8ro psegs m2 (Z.shiftr hn 3 + SHB) [Z_to_bv 8 0])
          by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_sh_keepA AI); [exact AOK| exact PR02| lia| lia| exact HS0]).
        assert (RHN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG hn 8)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
        assert (RHS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr hn 3 + SHB) 1).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTKS| |];
            clear - HL HTP H8u ALS FSZ AL ALO; specialize (H8u tt);
            unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_hitNA RNG x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- forall m' : word -> option byte, munch _ _ _ -> _ => idtac
             | |- rw_cells _ _ _ _ => exact HC2
             | |- _ mod 8 = 0 => exact (H8u tt)
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST2 | exact (FR2 _ NC2) | exact MI2 | idtac ]
             end.
        intros m3 MU3 WM3 MI3 HC3.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta.
        rewrite EP. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
        split; [fprf|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.wdA_postA3. rewrite <- FSZ.
        exists x5, x6, x7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m3, (set_pc c (u8_pc c)), pv.
        split; [reflexivity|]. split; [exact FRM0|].
        (* the store closed by A_hnslotA: the invariant, presFA over hnWinA *)
        split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvc_hnA LIB hp AI glob_shzA (ll_frameA _ _ LAWS) GS_FRAME);
                  [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| lia| lia]|].
        split.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans;
            [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken; [exact PR02| intros a X; left; exact X]|].
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA AI F RNG s LA LBL m m2 m3 hn AOK HP MU3 WM3
                   ltac:(lia) ltac:(lia)). }
        split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|].
        split; [intros a _ _ W; apply WM3; apply WM02; exact W|].
        split; [intros _; exists (wz (h_n e)); split; [exact HC3| reflexivity]|].
        (* ED.3: hn's shadow byte, kept from m to m2 (presFA over winVA) and by the store *)
        split.
        { intros _. eapply wd_hnsh_trans;
            [ eapply wd_hnsh_storeA; [exact MU3| exact WM3| unfold HIGHMEM_LO; clear - HL FSZ ALS ALO AL; lia
                                     | clear - HAB AB47; lia]
            | eapply wd_hnsh_presA; [exact AOK| exact PR02| clear - HL FSZ; lia| clear - HAB AB47; lia] ]. }
        split; [lia|]. split; [exact SLT|]. split; [lia|].
        split.
        { rewrite KH. subst e. destruct (nthN slot (d_h d) h_empty) as [k1 p1 n1] eqn:EN.
          cbn in HK, EP |- *. subst k1 p1. reflexivity. }
        rewrite nthN_nth. unfold pws. cbn [mv_h set_pc]. rewrite PW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM1A.pword.
        exact (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)).
    - (* ======== miss: create one ======== *)
      rewrite HG in NC2. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_n] in NC2 |- *. rewrite HG. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_p].
      destruct KP1 as (KPg & KCf & KFe & KH & KT & KAr & KBl & KSc & KAn & KOb & KOw & KDg & KTe & KLv & _).
      (* the opened invariant at dsl_zalloc's call: memory m2, the D-state d1, V's cells after the read *)
      pose proof (FR2 _ NC2) as FRW2. destruct FRW2 as [j2 FRW2].
      (* r2: the arm's stack at m2: want_def's frame released; above it the stack at sp = ac_sp F itself *)
      assert (STA2 : stk psegs m2 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m2 (ac_lo F) (sp + -96) _ ST2 FRW2 ltac:(lia)) as X.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA in X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -96 + Z.of_nat 96) with sp in X by lia.
        rewrite <- FSZ. exact X. }
      assert (WA : warmA F [(sp - 160, sp); (V_A F + 16, V_A F + 24)] []).
      { apply warmA_cons_stk; [lia| lia|]. constructor; [| apply warmA_nil].
        right; right; left. cbn [fst snd]. unfold A_V_SIZE. lia. }
      assert (SI : scr_ivsA LA []) by (intros iv []).
      assert (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 (set_pc c (u8_pc c)) LA LBL errv).
      { eapply minvo_closeWD; [exact MO0| exact AOK| exact MU02| exact WM02| exact WA| exact SI| exact MI2| exact STA2| |
                               exact (SZ0K m2 MU02)| | exact V2| exact REL1| exact WF1| reflexivity| reflexivity| exact KAr
                             | exact KH| exact KT| exact KBl| exact KPg| exact KCf| exact KSc| exact KAn].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU02| exact WM02| |];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| exact KT| exact MU02| exact WM02| | | | | exact LAD];
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia. }
      (* ==== not found: new_stream(V) (A_wdwalkAW.wd_missA, then        's A_newstreamSA.new_stream_siteA: the both
         code calls new_stream where the ASan code calls dsl_zalloc(V, 112) and stores the three hooks inline) ==== *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_missA RNG x1 (wz (ac_gp F)) (wz RATP_A)
                x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
      all: lazymatch goal with
           | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ _ => idtac
           | |- _ => first [ assumption | (unfold zu64; lia) | lia | (exists j2; exact FRW2) ]
           end.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { (* r2: the AU site statement (Section hypothesis NEWS), its 11-15 Section hypotheses as premises *)
        eapply NEWS.
        all: first [ exact MSETF | exact (ll_frameA _ _ LAWS) | exact (ll_arenaA _ _ LAWS) | exact (ll_fa_readyA _ _ LAWS)
                   | exact GS_FRAME
                   | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE
                   | exact ACI_BUF | exact AOK | exact FP | exact MO2 | exact RSV | exact ST2 | idtac ].
        all: unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *.
        all: first [ lia | idtac ].
        pose proof (SZ0K m2 MU02) as S2. unfold stk_shz0, ARM_STACK_A in *.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (ac_sp F - 131072) 131072); try lia.
        exact S2. }
      cbv beta. intros [ok d2] s2 RNG2 ms3 [FPLE2 PO2].
      destruct PO2 as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m3 & -> & ZC & VH3 & CASE).
      pose proof ZC as (MI3 & STA3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & UP3 & RT3 & SZ3 & SW3 & SZV3 & GS3
                        & FRK3 & PR23 & ZP3).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & (PEN2m & PEN2r)).
      (* want_def's frame rides through the allocator (it lies at or above its call's sp) *)
      assert (FRW3 : rw_cells psegs m3 (sp + -96)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA j2 (wz 0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24)).
      { apply (FRK3 _ _ FRW2).
        - lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsegA.wd_frameA. cbn [cells_size csize Nat.add]. lia. }
      destruct (stk_split psegs m3 (ac_lo F) (sp + -96) (ac_sp F) STA3 ltac:(lia)) as [ST3 _].
      (* the arm-level preservation and the callers' writability up to here *)
      assert (PR03 : presFA AI F (winVA F) m m3).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [| exact PR23].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU02 | exact WM02 | exact WA | exact SI ]. }
      assert (WR03 : forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None ->
                       wview psegs m3 (wa a) <> None).
      { intros a Ha (b & Hb & Hr) W. apply WM02 in W.
        apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.zraw_blk AI F RNG s LA LBL (sp + -96) m2 m3
                        AOK HP2 ZP3 b a ltac:(rewrite app_assoc; apply in_or_app; left; exact Hb) Hr)).
        exact W. }
      destruct ok; cbn [negb].
      + (* ======== granted: the create path ======== *)
        exact (wd_grantA F RNG d s m c LA LBL errv hn x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab kb IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN DI SF0 SF3 HTR FTR PLP ROOM RSV sp FSZ S1SP SZW SWW RA2 FRM0 MO0 ALO ALS AAB AB47 INB TOP FKR FKA VFK UZ2 UZ1 RV VIM VAB FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS AL AH SP16 SPLO HNF STL FSTKk d1 EG REL1 WF1 KPg KCf KFe KH KT KAr KBl KSc KAn KOb KOw KDg KTe KLv HG VT WFC PRE PB SHB0 SZV0 SZP0 RVA RPA VIMA PLP' ZV ZH m1 MU1 WM1 MI1 ST1 j0 FR1 SHB1 DJF V1 WFc ALv VPv VBv PLv PCFEv FEPLv PPv SEPv BBUF E1 E2 PBLO PB1 LOA SZV1 SZP1 SZOA NC1 EBUF INHb RPG WPG RPS RSS y11 y12 y13 y14 y15 y16 y17 m2 MU2 WM2 MI2 V2 PB2 ST2 NC2 SHB2 SZV2 SZP2 SZOA2 ED1 PCFE DI1 MF1 MU02 WM02 VBAND SZ0K LAD FR2 j2 FRW2 STA2 WA SI MO2 d2 s2 RNG2 FPLE2 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m3 ZC VH3 CASE MI3 STA3 ERR3 AUX3 SOE3 AEF3 SO3 PAY3 CFG3 UP3 RT3 SZ3 SW3 SZV3 GS3 FRK3 PR23 ZP3 HP2 PEN2m PEN2r FRW3 ST3 PR03 WR03).
      + (* ======== refused: return 0 (A_wdwalkAW.wd_nullA) ======== *)
        destruct CASE as (-> & -> & V3 & CH3 & SCR3 & HP3 & LR3).
        cbv beta iota delta [negb].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_retD'.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkAW.wd_nullA RNG2 x1 (wz (ac_gp F)) (wz RATP_A)
                  x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (V_A F) hn (ac_lo F)).
        all: lazymatch goal with
             | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA] => idtac
             | |- _ => first [ assumption | (unfold zu64; lia) | lia | exact ST3 | (exists j2; exact FRW3) | exact MI3
                             | (rngkx FPLE2 FSTKk)
                             | idtac ]
             end.
        all: try (clear - ALS SPLO; lia).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdwalkA.wd_retA. intros STF. cbv beta. cbn [snd].
        split; [exact FPLE2|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.wdA_postA3. rewrite <- FSZ.
        exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m3, (set_pc c (u8_pc c)), 0.
        split; [reflexivity|]. split; [exact FRM0|].
        split.
        { exists LA, LBL, errv.
          split; [exact V3|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH3|]. split; [exact SCR3|].
          split; [exact HP3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|].
          split; [exact PAY3|]. split; [exact CFG3|].
          rewrite KPg, KCf, EBUF. unfold ab3_addr, ab3_size. cbn [fst snd].
          split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
          split; [exact ERR3|]. split; [exact UP3|]. split; [exact MI3|]. split; [exact STA3|]. split; [exact AUX3|].
          split; [exact RT3|]. split; [exact SZ3|]. split; [exact SW3|]. split; [exact SZV3|]. split; [exact GS3|].
          split; [exact VH3|].
          split.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA.
            all: first [ exact AOK | exact ZP3 | exact HP2 | exact HP3 | exact PEN2m | exact ACI_SSP | exact ACI_BUFH
                       | exact ACI_RSEG | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV | exact ACI_FILE | exact ACI_BUF
                       | exact ACI_DSLC | exact ACI_ERRNO ].
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.penvA_rng_mono; [exact FPLE2| exact PEN2r]. }
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken; [exact PR03| intros a X; left; exact X]|].
        split; [exact DI1|]. split; [exact (wd_mfA_mono 1 6 d d1 MF1 ltac:(lia))|]. split; [exact WR03|].
        (* r2: hn's word as the arm left it, carried by presFA over winVA *)
        split.
        { intros HNZ. destruct (HNF tt) as [HN0|(_ & HL & HAB & HTP & H8 & (w0 & HC0) & _)]; [exfalso; exact (HNZ HN0)|].
          exists w0. split; [| exact I].
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.hn_cell_keepA AI);
            [exact AOK| exact PR03| clear - HL FSZ; lia| clear - HAB AB47; lia| exact HC0]. }
        (* ED.3: hn's shadow byte, kept by presFA over winVA *)
        split.
        { intros HNZ. destruct (HNF tt) as [HN0|(_ & HL & HAB & _)]; [exfalso; exact (HNZ HN0)|].
          eapply wd_hnsh_presA; [exact AOK| exact PR03| clear - HL FSZ; lia| clear - HAB AB47; lia]. }
        reflexivity.
  Qed.
End WdsiteA.
