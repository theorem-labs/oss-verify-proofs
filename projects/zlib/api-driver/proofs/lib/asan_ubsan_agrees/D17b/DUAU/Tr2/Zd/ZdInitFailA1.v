(*                        (                                    ;            row Zd/ZdInitFailA1:            , handed over by
                     ,                       /          ): EDITION 1 of D17b/DUAU/Tr2/Zd/ZdInitFailA1.v =         's Both-route port
   (port_r4 +             + retarget_r5,           ; retarget_r5 changed six uses of one value, z_errmsg[6]'s word -> AddrAU.
   d_zutil____str__6 (reviewed by         );     decscan 0 hits) of the 11-15 Both text: that port copy
   (md5                                 ) with this comment prepended and TWO edits (           ):
   E1 the SEVENTH use, assert MSG7's cell value, is AddrAU.d_zutil____str__6 as at the other six (retarget_r5 left the 11-15
      value there;         's       d2wp3b failed on it,            the AU cell holds .str.6's AU address);
   E2 the        header below no longer cites the two absolute addresses of that word (both image / template): no
      absolute address in text.
   Every other byte is unchanged. RELABEL DATA CHECK (           ), two image-data values: (a) z_errmsg[6]'s word
   (AddrAU.d_z_errmsg + 48) = AddrAU.d_zutil____str__6 at all seven uses: the AU image's raw word there is .str.6's
   address, and .str.6 holds "insufficient memory" (ERR_MSG(Z_MEM_ERROR)) and its NUL (           , objdump of the AU
   pin); (b) the .got slot AddrAU.a_deflateInit2__2 holds AddrAU.d_z_errmsg (its AddrAU datum comment, little-endian;
           's REVIEW-GOT line); the proof reads both from the AU image (ZE5 / ZM5 / ZM0: ExitA.ro_cells_relroA, the RELRO
   words by vm_compute). Every
   other numeric
   literal is a code / layout value (z_stream offsets 48 / 56 / 112, deflate_state offsets 96 / 112 / 120 / 5888 /
   5896 and size 5968, the frame 176, the stack 8192, FINISH_STATE 666), held to the AU code by the AU walk and
   statement texts it applies. The port's own headers follow. *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                   3 border Require(s) re-pointed at the twin's D17b/ texts, 28 line(s) changed; nothing else differs *)
(*        (                ), seat of              (lent by             ),             the BOTH twin of                      
   (template md5                                 ; rule 4c): the Require lines and the whole-path names of bound texts
   are re-bound to their Both twins. ONE head changes, as the laid both walk contract forces (Both/DUA/Zd/A_diStmt):
   [fail_tailA]'s machine state at pending_buf's zalloc return has the both code's registers: s3 = the shadow address
   of the state's +5896 and s8 = that of +120 (the template: the other way round), and s5 is a free word y21 (the
   template: the state's +96): the same three registers as ZdInitOkA3.ok_tailA. No premise changes.
   Inside the proof, as the both ZdInitEndA2.dend_owalkA's post reads: [ofrees] is named at its home
   (Both/DUA/Zd/ZdInitEndDefsA); the post's witnesses have no junk bytes j; the frame predicate has eight saved words.
   ONE NUMBER inside the proof (seven uses): the image word z_errmsg[6] holds (the address of zutil.c's .str.6; the
   both image and the template differ in it). The template's head follows. *)
(* reloc14 21cb333add177138e6cf29453ecaa36f *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): THE FAILURE TAIL. At pending_buf's zalloc
   return with some array denied (U's ZdInit2U failure branch): A_di6F.adiA_fail (status := FINISH, msg :=
   ERR_MSG(Z_MEM_ERROR)), deflateEnd frees what was granted and the state (ZdInitEndA2.dend_owalkA, the replay of the
   model's frees, then A_de2F.adeA_ret), A_di6F.adiA_fret returns Z_MEM_ERROR; A_d2wStmt.d2w_postA's None branch. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2
  DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dikitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_di6F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_deStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_de2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitFailU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).

(** what deflateEnd reads, from the failure stores: strm->state .. opaque, the struct's status and four pointers; and
    strm->msg *)
Lemma ade_of_failA : forall (m : mem) pv S emsg opq body st wr wb9 ml W P H B,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm emsg S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZALLOC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE opq) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s5 body pv st wr wb9 ml W P H B) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdEndA4.ade_cellsA m pv S opq st B H P W /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 emsg)].
Proof.
  intros m pv S emsg opq body st wr wb9 ml W P H B ZS DS0.
  split; [| exact (ZdInitLibA.cells_takeA m _ _ 1 _ ZS eq_refl)].
  unfold ZdEndA4.ade_cellsA.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - pose proof (ZdInitLibA.cells_dropA m _ _ 1 8 _ ZS eq_refl eq_refl) as X.
    replace (pv + 48 + 8) with (pv + 56) in X by lia. exact X.
  - exact (ZdInitLibA.cells_takeA m _ _ 2 _ DS0 eq_refl).
  - exact (ZdInitLibA.cell_nthA m _ _ 3 16 _ _ DS0 eq_refl eq_refl).
  - exact (ZdInitLibA.cell_nthA m _ _ 16 96 _ _ DS0 eq_refl eq_refl).
  - exact (ZdInitLibA.cell_nthA m _ _ 18 112 _ _ DS0 eq_refl eq_refl).
  - exact (ZdInitLibA.cell_nthA m _ _ 19 120 _ _ DS0 eq_refl eq_refl).
Qed.

Section FailTail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).

  Theorem fail_tailA : forall (L : alayout) (RNG0 RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m5 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (p0 : aptrA) (A0 : Z) (ow op oh ob : option (aptrA * Z * list byte))
      (body : list byte) (bz : ablk3) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word),
    (* the model: accepted parameters, the state granted, some array denied *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad level OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED wb ml strat = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ow ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA op ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA oh ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ob ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ow || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA op || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA oh || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ob)%bool = true ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    (* the frame and the call's geometry; free's unwinder traces;          's statics *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_fp RNG5 sp pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sgeo sp lo pv (A0 + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sfp RNG5 (A0 + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG5 ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    (* the state at pending_buf's zalloc return *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps0 ->
    AHEAPa L RNG5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps5)
      (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.nl5A ow op oh ob p0 A0 (32 + WSx wb * 2) (32 + HSx ml * 2) (32 + LBSx ml * 4)
                      ++ LB ++ LBL) ++ FK) m5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 lo (sp - 176) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_bframe sp (A0 + 32) strat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) pv m5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 (A0 + 32) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0 + 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s4 body pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA ow) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA op) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA oh)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0 + 32) 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 48) 8 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) sp a ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.d2wX pv a ->
       m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))]))
             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.nb5A ow op oh ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) p0 (32 + WSx wb * 2) (32 + HSx ml * 2)
                                       (32 + LBSx ml * 4) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.d2w_postA AI ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK lo
         pv wb m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 176)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 y8 y9 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA ob)) y11 y12 y13 y14 y15 y16 y17
               (wz (A0 + 32)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 5896))) y20 y21 (wz (A0 + 32 + 112))
               (wz (A0 + 32 + 5888)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 120))) (wz (A0 + 32 + 5896)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.A_DI_RA_B) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat p0 A0 ow op oh ob body bz y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31
      DB B0 B1 B2 B3 B4 ANY AN0 AN1 IDS LREL GEO FP SGEO SFP LOA LOH LOS SPT FRM0 FSTK FIMGS LE5 TRS HCI IZ Z1 Z2
      SO5 HP5 AEF5 MI5 RT5 ST5 SZ5 FR5 ZSW SHZ5 DS5 SHS5 SHE5 KEEP5.
    unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP5)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    destruct (A_dikitF.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    pose proof SGEO as (S0 & S8 & SAM & SST & SPV & SIH).
    set (n := d_alloc_n d) in *.
    set (WS := WSx wb) in *. set (HS := HSx ml) in *. set (LBS := LBSx ml) in *.
    assert (WSR : 512 <= WS <= 2 ^ 15).
    { unfold WS. rewrite Z.shiftl_1_l. assert (9 <= Deflate.di_wb9 wb <= 15)
        by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
      split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia. }
    assert (HSR : 256 <= HS <= 2 ^ 16)
      by (unfold HS; rewrite Z.shiftl_1_l; split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia).
    assert (LBR : 128 <= LBS <= 2 ^ 15)
      by (unfold LBS; rewrite Z.shiftl_1_l; split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia).
    set (NLl := ZdInitLibA.nl5A ow op oh ob p0 A0 (32 + WS * 2) (32 + HS * 2) (32 + LBS * 4)) in *.
    set (NBl := ZdInitLibA.nb5A ow op oh ob n p0 (32 + WS * 2) (32 + HS * 2) (32 + LBS * 4)) in *.
    set (LH0 := map to_ablock (NLl ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NLl ++ LB ++ LBL) -> In (to_ablock b) LH0)
      by (intros b Hb; unfold LH0; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ZdInitLibA.in_nl5A ow op oh ob p0 A0 (32 + WS * 2) (32 + HS * 2) (32 + LBS * 4))
      as (INS & INW & INP & INH & INB).
    fold NLl in INS, INW, INP, INH, INB.
    (* the state's block; the outcomes' values *)
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p0, A0, 32 + 1 * 5968) HP5 (INL _ (in_or_app _ _ _ (or_introl INS))))
      as (KS & _ & TS & MS & _ & _ & _).
    unfold ab3_addr, ab3_size in KS, TS, MS. cbn [fst snd] in KS, TS, MS.
    assert (IB : forall A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A k -> AddrAU.img_hi <= A)
      by (intros A k X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X;
          lia).
    apply IB in KS.
    assert (OVR : forall (o : option (aptrA * Z * list byte)) sz, 32 <= sz ->
              (forall p A b, o = Some (p, A, b) -> In (p, A, sz) NLl) -> 0 <= ZdInitLibA.ovalA o < 2^64).
    { intros [[[p A] b]|] sz S32 IN; cbn [ZdInitLibA.ovalA]; [| lia].
      destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p, A, sz) HP5 (INL _ (in_or_app _ _ _ (or_introl (IN p A b eq_refl)))))
        as (K & _ & T & _).
      unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T. apply IB in K. lia. }
    pose proof (OVR ow (32 + WS * 2) ltac:(lia) INW) as OVW. pose proof (OVR op (32 + WS * 2) ltac:(lia) INP) as OVP.
    pose proof (OVR oh (32 + HS * 2) ltac:(lia) INH) as OVH. pose proof (OVR ob (32 + LBS * 4) ltac:(lia) INB) as OVB.
    clear OVR.
    (* the disjunctions the geometry carries, out of lia's sight until read *)
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (A0 + 32 + 5968 <= lo \/ sp <= A0 + 32)) in SST.
    change (id (pv + 112 <= A0 + 32 \/ A0 + 32 + 5968 <= pv)) in SPV.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    assert (ASP : ATOP <= sp) by lia.
    (* ===== the model: deflateEnd's frees, then Z_MEM_ERROR ===== *)
    rewrite B1, B2, B3, B4.
    rewrite (ZdInitLibA.frees5A ow op oh ob n (32 + WS * 2) (32 + HS * 2) (32 + LBS * 4)).
    (* di_res's branches by rewriting alone, never `cbn [orb]` (ZdInitOkA3's kernel trap) *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res. rewrite B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd. rewrite B1, B2, B3, B4, ANY.
    (* the image words the failure stores read *)
    assert (HR5 : DeflPremA.relro_noneA m5) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP5).
    assert (ZE5 : ro_cells psegs m5 AddrAU.a_deflateInit2__2 [C8 (wz AddrAU.d_z_errmsg)]).
    { apply ExitA.ro_cells_relroA; [exact HR5| | | cbn; tauto| vm_compute; reflexivity];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
        cbn; lia. }
    assert (ZM5 : ro_cells psegs m5 (AddrAU.d_z_errmsg + 48) [C8 (wz AddrAU.d_zutil____str__6)]).
    { apply ExitA.ro_cells_relroA; [exact HR5| | | cbn; tauto| vm_compute; reflexivity];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
        cbn; lia. }
    assert (ZM0 : ro_cells psegs (fun _ => None) (AddrAU.d_z_errmsg + 48) [C8 (wz AddrAU.d_zutil____str__6)]).
    { apply ExitA.ro_cells_relroA; [intros i _; reflexivity| | | cbn; tauto| vm_compute; reflexivity];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI;
        cbn; lia. }
    assert (RNE : rng RNG5 (shadow_of (AddrAU.d_z_errmsg + 48)) 1).
    { eapply ITreeAU2.rng_fp_le; [exact LE5|].
      eapply rng_sub; [exact FIMGS| |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; vm_compute; congruence. }
    (* ===== deflateInit2_'s failure stores, on to deflateEnd ===== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A_di6F.adiA_fail_ok RNG5 FR fc sp lo pv (A0 + 32) _ m5 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0
              (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) (ZdInitLibA.ovalA ow)
              (ZdInitLibA.ovalA op) (ZdInitLibA.ovalA oh) (ZdInitLibA.ovalA ob) AddrAU.d_zutil____str__6 body
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact GEO| exact FP| exact SGEO| exact SFP| exact ST5| exact MI5| exact RT5| exact FR5| exact ZSW| exact SHZ5
      | exact DS5| exact SHS5| exact ZE5| exact ZM5| lia| exact SHE5| exact RNE| exact MLR
      | lia| lia| lia| lia| exact (ZdInitLibA.nul_ofA ow op oh ob ANY)| ].
    (* both: the laid adiA_fail's continuation has one more scratch word (a7) *)
    intros mF a1 a2 a3 a4 a5 a6 a7 MUF WMF MIF RTF STF BFF ZSF SHZF DSF SHSF.
    apply evtF_done. cbv beta.
    (* the stores' intervals: the state's two fields and strm->msg *)
    assert (FWF : Forall (ZdInitOkA2.kiv NLl pv sp) [(A0 + 32 + 8, A0 + 32 + 12); (A0 + 32 + 16, A0 + 32 + 32);
                                                      (pv + 48, pv + 56)]).
    { unfold ZdInitOkA2.kiv.
      apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
      apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
      apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil]. }
    assert (HPF : AHEAPa L RNG5 (psa_m ps5) LH0 mF).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 mF _ HP5 MUF WMF _).
      apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (p0, A0, 32 + 1 * 5968));
        (split; [apply INL; apply in_or_app; left; exact INS|]); cbn; lia|].
      apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (p0, A0, 32 + 1 * 5968));
        (split; [apply INL; apply in_or_app; left; exact INS|]); cbn; lia|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bz).
      split; [apply INL; apply in_or_app; right; apply in_or_app; left; exact IZ|].
      destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia. }
    assert (HPF' : AHEAPa L RNG5 (psa_m ps5) (map to_ablock (LB ++ NLl ++ LBL) ++ FK) mF).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HPF).
      unfold LH0. rewrite !map_app. apply Permutation_app_tail. apply Permutation_app_swap_app. }
    destruct (ade_of_failA mF pv (A0 + 32) AddrAU.d_zutil____str__6 0 body 666 _ _ _ _ _ _ _ ZSF DSF) as [CELLS MSGF].
    assert (STOK : A_drkStmt.drk_status_ok 666)
      by (unfold A_drkStmt.drk_status_ok; right; right; right; right; right; right; right; left; reflexivity).
    assert (INSL : In (p0, A0, 32 + 1 * 5968) (NLl ++ LBL)) by (apply in_or_app; left; exact INS).
    destruct (ZdEndA5.ade_geo_fpA AI L RNG5 (psa_m ps5) LB (NLl ++ LBL) FK mF bz (p0, A0, 32 + 1 * 5968) (sp - 176) lo pv
                HPF' IZ INSL Z1 Z2 PV8 ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia) LOA ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia)
                ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia) (ITreeAU2.rng_fp_le _ _ _ _ LE5 FSTK)
                (proj1 FP))
      as (GEOd & FPd & _ & _ & _ & _ & _ & _).
    unfold ab3_addr in GEOd, FPd. cbn [fst snd] in GEOd, FPd.
    destruct (ZdInitLibA.oslots5A ow op oh ob n p0 A0 (32 + WS * 2) (32 + HS * 2) (32 + LBS * 4) (d_blocks d) LBL AN0
                ltac:(lia)) as (OSB & OSH & OSP & OSW & OSS).
    fold NBl NLl in OSB, OSH, OSP, OSW, OSS.
    assert (NDN : List.NoDup (map fst (NBl ++ d_blocks d)))
      by exact (ZdInitLibA.nodup_nb5A ow op oh ob n p0 _ _ _ (d_blocks d) AN0 ltac:(lia) IDS).
    assert (NDF : List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees
                                (ZdInitLibA.oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) (32 + LBS * 4))
                                (ZdInitLibA.oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) (32 + HS * 2))
                                (ZdInitLibA.oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) (32 + WS * 2))
                                (ZdInitLibA.oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) (32 + WS * 2)) (Z.to_N n))).
    { rewrite (ZdInitLibA.ofrees_nb5A ow op oh ob n p0). fold NBl.
      pose proof (ZdInitLibA.nodup_nb5A ow op oh ob n p0 (32 + WS * 2) (32 + HS * 2) (32 + LBS * 4) [] AN0 ltac:(lia)
                    (ArmSpecA.ids_ok_nil n)) as X.
      rewrite app_nil_r in X. exact X. }
    (* ===== deflateEnd's frees: the replay, to zfree(opaque, state)'s return ===== *)
    eapply (A_hookF.implMDA_bindD RNG5).
    { eapply (ZdInitEndA2.dend_owalkA AI RESV L RNG5 _ ps5 LB (NLl ++ LBL) FK mF
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (sp - 176) lo pv 0 666 bz
                (p0, A0, 32 + 1 * 5968) (Z.to_N n) (ZdInitLibA.oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) (32 + LBS * 4))
                (ZdInitLibA.oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) (32 + HS * 2))
                (ZdInitLibA.oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) (32 + WS * 2))
                (ZdInitLibA.oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) (32 + WS * 2))).
      - exact HPF'.
      - rewrite ZdEndA4.d_blocks_sdA. exact (ZdInitLibA.lbl_rel_nb5A ow op oh ob n p0 A0 _ _ _ _ _ LREL).
      - rewrite ZdEndA4.d_blocks_sdA. exact NDN.
      - exact MIF.
      - exact STF.
      - exact RTF.
      - exact LOA.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia.
      - clear - SP16; Z.div_mod_to_equations; lia.
      - lia.
      - exact (ITreeAU2.rng_fp_le _ _ _ _ LE5 FSTK).
      - exact (proj1 FP).
      - exact TRS.
      - exact IZ.
      - exact Z1.
      - exact Z2.
      - exact PV8.
      - lia.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSS.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSB.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSH.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSP.
      - rewrite ZdEndA4.d_blocks_sdA. exact OSW.
      - exact NDF.
      - unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - rewrite !ZdInitLibA.oval_entA. exact CELLS.
      - exact STOK. }
    (* ===== back at zfree(opaque, state)'s return: the table and the block list as before the call ===== *)
    intros [] D5 st5 RNG6 ms5 (ED5 & LE6 & m1 & m6 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                & u28 & u29 & u30 & u31 & EMS & MU1 & WM1 & FR1 & HA6 & SO6 & MI6 & ST6 & RT6 & KP6
                                & ZC6 & SZ6).
    cbn [snd] in ED5. subst D5 ms5.
    rewrite ZdEndA4.d_blocks_sdA, (ZdInitLibA.ofrees_nb5A ow op oh ob n p0) in HA6, KP6.
    fold NBl in HA6, KP6.
    destruct (ZdInitLibA.front_remsA NBl NLl (d_blocks d) LBL (ZdInitLibA.lbl_rel_nb5A0 ow op oh ob n p0 A0 _ _ _))
      as [EB EL].
    rewrite EL in HA6, KP6.
    apply A_zallocA.implMDA_modify_ret.
    (* the frames across the frees *)
    match type of FR1 with A_deStmt.adeA_frame ?a _ ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 =>
      assert (FR6 : A_deStmt.adeA_frame a m6 c1 c2 c3 c4 c5 c6 c7 c8)
        by (unfold A_deStmt.adeA_frame in *; eapply (ZdEndA2.rw_cells_pres_stkA AI); [exact KP6| exact FR1| lia| lia
                                                                                      | cbn; lia]) end.
    (* deflateEnd's return, then deflateInit2_'s epilogue *)
    eapply evtF_cut; cycle 1. { intros ms' HX. exact HX. }
    (* release path: the frees' fpk; the z_stream's block is still listed at RNG6, the state is not *)
    lazymatch type of HA6 with AHEAPa _ _ _ (map to_ablock (LB ++ ?L6) ++ FK) _ =>
      pose proof (ZdEndA5.In_LO_heapA LB L6 FK bz IZ) as IZ6 end.
    pose proof GEOd as (_ & _ & _ & SPLd & _).
    eapply A_de2F.adeA_ret_ok; [exact GEOd| exact (ZdEndA6.adeA_fpz_fpkA AI L RNG5 RNG6 _ _ m6 bz (sp - 176) pv _ LE6 HA6 IZ6
                                                     Z1 Z2 PV8 SPLd FPd)
                               | exact ST6| exact MI6| exact RT6| exact FR6| exact ZC6| exact SZ6| exact STOK| ].
    intros m7 b1 MU7 WM7 MI7 RT7 ST7 ZS7 SZ7. cbv beta.
    rewrite (ret_pc_even A_diStmt.A_DI_RA_E) by (unfold A_diStmt.A_DI_RA_E; lia).
    assert (FP6 : A_diStmt.adiA_fp RNG6 sp pv).
    { destruct FP as (F1 & F2 & _).
      pose proof GEO as (_ & _ & _ & G4 & _).
      destruct (ZdEndA2.ablk3_rngA AI _ _ _ _ _ bz pv 112 14 HA6 IZ6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                        Z.div_mod_to_equations; lia)) as (R3 & R4).
      refine (conj _ (conj _ (conj R3 R4))).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F1|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F2|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm. unfold HIGHMEM_LO in G4. lia. }
    unfold A_diStmt.adiA_bframe in BFF.
    match type of BFF with A_diStmt.adiA_frame _ _ ?c0 ?c8 ?c16 ?c24 ?c32 ?c40 ?c48 ?c56 ?c64
                             ?x1 ?x8 ?x9 ?x18 ?x19 ?x20 ?x21 ?x22 ?x23 ?x24 ?x25 ?x26 ?x27 =>
      assert (BF7 : A_diStmt.adiA_frame sp m7 c0 c8 c16 c24 c32 c40 c48 c56 c64
                      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) end.
    { unfold A_diStmt.adiA_frame in *.
      pose proof (rw_cells_transport psegs _ mF m1 _ _ BFF MU1 WM1
                    ltac:(cbn [disjoint_from cells_size csize]; repeat split; lia)) as X1.
      pose proof (ZdEndA2.rw_cells_pres_stkA AI _ _ m1 m6 _ _ KP6 X1 ltac:(lia) ltac:(lia) ltac:(cbn; lia)) as X6.
      exact (rw_cells_transport psegs _ m6 m7 _ _ X6 MU7 WM7
               ltac:(unfold id in PVS; cbn [disjoint_from cells_size csize]; repeat split; lia)). }
    eapply (A_di6F.adiA_fret_ok RNG6 FR fc sp lo pv); [exact GEO| exact FP6| exact ST7| exact MI7| exact BF7| ].
    intros ST8.
    (* ===== the post's facts at m7 ===== *)
    assert (HP7 : AHEAPa L RNG6 (psa_m st5) (map to_ablock (LB ++ LBL) ++ FK) m7).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m6 m7 _ HA6 MU7 WM7 _).
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bz).
      split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact IZ|].
      destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia. }
    assert (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
    { eapply (ZdInitOkA2.aef_cells_munchI _ m6 m7 _); [| exact MU7| exact WM7|].
      2: { intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      eapply (ZdInitOkA2.aef_cells_presO AI _ _ m1 m6 _); [| exact HCI| exact KP6].
      eapply (ZdInitOkA2.aef_cells_munchI _ mF m1 _); [| exact MU1| exact WM1|].
      2: { intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      eapply (ZdInitOkA2.aef_cells_munchI _ m5 mF _); [exact AEF5| exact MUF| exact WMF|].
      intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
    assert (SZ7' : stk_shz0 psegs m7 sp 8192).
    { unfold stk_shz0 in *.
      assert (BF : forall x, SHB <= x < HIGHMEM_LO ->
                     outside [(A0 + 32 + 8, A0 + 32 + 12); (A0 + 32 + 16, A0 + 32 + 32); (pv + 48, pv + 56)] x).
      { intros x Hx. pose proof SAM as SAM'. pose proof PVR as PVR'. cbn [outside].
        unfold amem_rng, A_diStmt.DI_SIZE, SHB, HIGHMEM_LO in SAM', PVR', Hx. repeat split; try exact I; lia. }
      pose proof (A_u32.shz0_munch psegs _ m5 mF (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia) BF SZ5 MUF) as SZF.
      pose proof (A_u32.shz0_munch psegs [(sp - 176 - 64, sp - 176)] mF m1 (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(intros x Hx; cbn [outside]; split; [lia| exact I]) SZF MU1) as SZ1.
      assert (SZ6' : shz0 psegs m6 (sp - 8192) 8192).
      { eapply ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZ1|].
        intros a Ha.
        exact (proj1 (KP6 (shadow_of a)
                        ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
                        (ZdInitOkA2.shadow_client2A AI _ _ a ltac:(lia)))). }
      exact (A_u32.shz0_munch psegs [(pv + 56, pv + 64)] m6 m7 (sp - 8192) 8192 ltac:(lia) ltac:(lia) ltac:(lia)
               ltac:(intros x Hx; pose proof PVR as PVR'; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in PVR', Hx;
                     split; [lia| exact I]) SZ6' MU7). }
    assert (MSG7 : rw_cells psegs m7 (pv + 48) [C8 (wz AddrAU.d_zutil____str__6)]).
    { destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2.
      pose proof (rw_cells_transport psegs _ mF m1 _ _ MSGF MU1 WM1
                    ltac:(unfold id in PVS; cbn [disjoint_from cells_size csize]; repeat split; lia)) as X1.
      pose proof (ZdEndA2.rw_cells_pres_blkA AI _ _ m1 m6 _ _ (to_ablock (pz, Az, nz)) KP6 X1
                    (in_or_app _ _ _ (or_introl (in_map _ _ _ (in_or_app _ _ _ (or_introl IZ)))))
                    ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia)
                    ltac:(pose proof PVR as PVR2; unfold amem_rng, SHB in PVR2; cbn; lia)) as X6.
      exact (rw_cells_transport psegs _ m6 m7 _ _ X6 MU7 WM7
               ltac:(cbn [disjoint_from cells_size csize]; repeat split; lia)). }
    assert (KEEP7 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) sp a ->
              ~ A_d2wStmt.d2wX pv a ->
              m7 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m7 (wa a) <> None)).
    { intros a Ha HC NX. destruct (KEEP5 a Ha HC NX) as [E5 W5].
      assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
      destruct (KP6 a Ha (ZdInitOkA2.aclient_lower2A AI _ sp (sp - 176 - 64) a ltac:(lia) HC)) as [E6 W6].
      split; [| intros X; apply WM7, W6, WM1, WMF, W5, X].
      rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m6 m7 _ sp pv a HP5 ASP MU7
                 ltac:(unfold ZdInitOkA2.kiv; apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil])
                 Ha HC NP).
      rewrite E6.
      rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 mF m1 _ sp pv a HP5 ASP MU1
                 ltac:(unfold ZdInitOkA2.kiv; apply Forall_cons; [right; right; cbn [fst snd]; lia| apply Forall_nil])
                 Ha HC NP).
      rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m5 mF _ sp pv a HP5 ASP MUF FWF
                 Ha HC NP).
      exact E5. }
    (* ===== d2w_postA's None branch ===== *)
    unfold A_d2wStmt.d2w_postA. cbv beta iota zeta. unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A.
    rewrite USP.
    rewrite ZdEndA4.d_blocks_sdA, (ZdInitLibA.ofrees_nb5A ow op oh ob n p0). fold NBl.
    rewrite EB, ZdEndA4.sd_blocks_sdA.
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE5 LE6)|].
    do 14 eexists. exists FR, fc, m7, (@nil (N * (aptrA * Z))), (@nil ablk3).
    split; [reflexivity|].
    split; [exact FRM0|].
    split; [reflexivity|].
    split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK5; change (d_alloc_n d) with n; lia|].
    split; [intros b []|]. split; [constructor|]. split; [exact I|].
    split; [exact HP7|].
    split; [rewrite SO6; exact SO5|].
    split; [exact AEF7|].
    split; [exact MI7|]. split; [exact RT7|]. split; [exact ST8|]. split; [exact SZ7'|].
    split; [exact KEEP7|].
    split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR]; lia|].
    split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR Z_OK]; lia|].
    split; [reflexivity|]. split; [reflexivity|].
    split.
    { exists AddrAU.d_zutil____str__6. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitFailU.sfail_msg. split; [| exact MSG7].
      right. exists Z_MEM_ERROR. split; [reflexivity|]. split; [cbv [Z_MEM_ERROR]; lia|].
      pose proof (CellBridge.ro_cells_C8_cell psegs (fun _ => None) (AddrAU.d_z_errmsg + 48) (wz AddrAU.d_zutil____str__6) ZM0) as C.
      rewrite unsigned_lit in C by lia. exact C. }
    right. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitFailU.sfail_msg.
  Qed.
End FailTail.
