(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           , D2W share (                                 ; owner         ): the WRITER of
   this AU text (                       row Zd/ZdInitOkA[1-3]). Base:         's port copy                                 
   (port_r4 +            , retarget_r5). PROOF-ONLY speed edit for      (the port: 7 s, one sentence 2.7 s): the lemma
   cbsz4096A (the size of one CB 4096 cell, by reflexivity) is rewritten where a `cbn` computed Z.of_nat of the unary 4096.
   Statements, Definitions and Section binders are unchanged against that copy (                    0 differences;
   cbsz4096A is the only addition);                            *)
(*                             (      ): over                                                                 6 border Require(s) re-pointed at the twin's D17b/ texts, 17 line(s) changed; nothing else differs *)
(*        (                ), seat of              (lent by             ),             the BOTH twin of                    
   (template md5                                 ; rule 4c): the Require lines and the whole-path names of bound texts
   are re-bound to their Both twins; every head is the template's word for word. The template's head follows. *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): the success tail (U's ZdInit2U, all four buffers
   granted). At pending_buf's zalloc return with every grant made: A_di5F.adiA_ok (deflateInit2_'s last stores, the
   epilogue, the tail jump), deflateReset on the twin (ZdInitRsA4.dr_walkI from ZdInitOkA1.ok_repA), and
   A_d2wStmt.d2w_postA's Some branch: the model's state is DeflInitLib.sLM over G0 (ZdInitOkU.di_s5_ok), the memory
   holds sLM over the grants' bytes (ZdInitOkU.reset_twin, ZdReset2U.dr_ok), the two are DEQs (ZdDeqInitU.sLM_deqs),
   and the DEF facts are A_deffInitU.def_hdr_ok_init's of the model's run (ZdInitModelU.dinit_run). Section NewBlk: the
   grants are no client addresses of the caller's heap, so the stores into them keep the caller's (munch_keep_newA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2
  DeflateLz Trees Api14.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_di5F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitOkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitCellU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqInitU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetU.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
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

(**                the extension block's size, once (a `cbn` of Z.of_nat over the unary 4096 cost 2.7 s). 4096 is the code's own buffer constant (one CB 4096 cell), not an image datum. *)
Lemma cbsz4096A : forall l, Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 4096 l]) = 4096.
Proof. intros l. reflexivity. Qed.

(**          's cells across a store that misses them (                       , restated: that file's cone is large) *)
Lemma aef_cells_munchI : forall W (m m' : word -> option byte) (d : DS),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
  (forall X n, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK <= X /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK + 24) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT <= X /\ X + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT + 4096) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from W X n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d.
Proof.
  intros W m m' d (A1 & A2 & A3 & (rest & RL & A4)) MU WM DJ.
  split; [eapply rw_cells_transport; [exact A1| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A2| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  split; [eapply rw_cells_transport; [exact A3| exact MU| exact WM| apply DJ; left; cbn; lia]|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact A4| exact MU| exact WM| apply DJ; right; rewrite cbsz4096A; lia].
Qed.

(** srep_defA_at with gzhead 0 holds for any gzhead table (ZdInitOkU.srep_at_HA) *)
Lemma srep_at_HAA : forall za zf hdr m L HA HA' pv z ds S p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA' pv z ds S p 0.
Proof.
  intros za zf hdr m L HA HA' pv z ds S p G (ZS & PS & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj SH (conj _ R)))))). rewrite G. unfold ZRepA.gzh_addrA. reflexivity.
Qed.

(** the twin after deflateReset is sLM over the grants' bytes *)
Lemma lm_twinA : forall body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B, 0 <= wr <= 2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.lm_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0)
                                       wr wb9 ml lv st0 B) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0))
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInitLib.sLM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bW) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bH)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bB) b0 bw bp bh bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0) wr wb9 ml lv st0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED.
Proof.
  intros body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdReset2U.dr_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0)
                                 wr wb9 ml lv st0 B) zstrm0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.twin_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as E1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.reset_twin body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw) as E2.
  change (mkZCall [] 0 zstrm0) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0 in E1.
  rewrite E1 in E2.
  (* the pair's first components, with no conversion (the kernel would unfold lm_init against fst) *)
  exact (proj1 (proj1 (pair_equal_spec _ _ _ _) E2)).
Qed.

(** zlib 1.4 (                 ): the same of the 1.4 walk's end state. deflateInit2_ closes on the 1.4 deflateReset
    (ZdInitRsA4.dr_walkI: Api14.lm_init14 of ZdResetU.rk_end); on the twin (gzhead 0) the 1.4 row is the 1.3.1 row,
    which the statement's deflateInit2_m runs (s2's ZdReset2U.dr14_eq, as in DU/Zd/ZdInit2U) *)
Lemma lm_twin14A : forall body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B, 0 <= wr <= 2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.lm_init14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0)
                                      wr wb9 ml lv st0 B) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInitLib.sLM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bW) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bH)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bB) b0 bw bp bh bb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0) wr wb9 ml lv st0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED.
Proof.
  intros body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdReset2U.dr14_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0)
                                   wr wb9 ml lv st0 B) zstrm0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.twin_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) as E1.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdReset2U.dr14_eq (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb (Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0)
                                wr wb9 ml lv st0 B) zstrm0 eq_refl) in E1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.reset_twin body bW bP bH bB b0 bw bp bh bb wr wb9 ml lv st0 B Hw) as E2.
  change (mkZCall [] 0 zstrm0) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0 in E1.
  rewrite E1 in E2.
  exact (proj1 (proj1 (pair_equal_spec _ _ _ _) E2)).
Qed.

Lemma nodup_app_notinA {X : Type} : forall (l1 l2 : list X) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND H1 H2)].
Qed.

(** the grants and the caller's client addresses: the new blocks [NL] sit in front of the caller's [OB] *)
Section NewBlk.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI).

  Lemma in_oldA : forall (NL OB : list ablk3) (FK : list ablock) b,
    In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) -> In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK).
  Proof. intros NL OB FK b Hb. rewrite map_app, <- app_assoc. apply in_or_app. right. exact Hb. Qed.

  (** a heap block lies off the shadow band *)
  Lemma blk_bandA : forall L RNG st LB (m : mem) (blk : ablk3) x, AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk).
  Proof.
    intros L RNG st LB m [[p A] k] x HP IN X R. unfold to_ablock, ab3_addr, ab3_size in IN, R. cbn [fst snd] in IN, R.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & (ABK & _) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold SHB, HIGHMEM_LO in X. lia.
  Qed.

  (** a client address of the caller's heap at SP is at or above SP, or below ATOP *)
  Lemma aclient_split2A : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (m : mem) SP a,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK) m -> aclient (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) SP a -> SP <= a \/ a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP.
  Proof.
    intros L RNG st NL OB FK m SP a HP X. pose proof (@ATOP_lo rc) as AL.
    destruct X as [X|[X|[X|X]]]; [left; lia| right| right| right].
    - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (b & Hb & R).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (in_oldA NL OB FK b Hb))
        as (_ & _ & B). lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A & n & Hin & R)]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_oldA NL OB FK _ Hin)) as (_ & _ & B).
          cbn in B. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia.
  Qed.

  (** a new block's bytes are no client address of the caller's heap *)
  Lemma newblk_not_clientA : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (m : mem) p A k SP a,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK) m -> In (p, A, k) NL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= SP -> A <= a < A + k ->
    ~ aclient (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) SP a.
  Proof.
    intros L RNG st NL OB FK m p A k SP a HP IN SPT R HC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (INB : In (to_ablock (p, A, k)) (map to_ablock (NL ++ OB) ++ FK))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact IN).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP INB)
      as (_ & (ABK & _) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB) as (_ & _ & BT).
    unfold to_ablock in BT. cbn in BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    destruct HC as [X|[X|[X|X]]].
    - lia.
    - destruct X as (iv & Hiv & R'). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
    - destruct X as (bb & Hbb & R').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (NE : to_ablock (p, A, k) <> bb).
      { intros <-. rewrite map_app, <- app_assoc in ND.
        apply (nodup_app_notinA (map to_ablock NL) (map to_ablock OB ++ FK) (to_ablock (p, A, k)) ND); [| exact Hbb].
        apply in_map. exact IN. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INB
                    (in_oldA NL OB FK bb Hbb) NE) as DJ.
      unfold to_ablock in DJ. cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      lia.
    - destruct X as (a' & Ha' & ->).
      assert (A47 : 0 <= a' < 2^47).
      { destruct Ha' as [Ha'|[(iv & Hiv & R')|(cls & A1 & n1 & Hin & R')]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                        (in_oldA NL OB FK _ Hin)) as (B0 & _ & B).
          cbn in B0, B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
      rewrite Z.shiftr_div_pow2 in R by lia. Z.div_mod_to_equations. lia.
  Qed.

  (** an interval of a store that keeps the caller's client addresses: inside a new block, inside the z_stream, or
      on the free stack *)
  Definition kiv (NL : list ablk3) (pv SP : Z) (iv : Z * Z) : Prop :=
    (exists p A k, In (p, A, k) NL /\ A <= fst iv /\ snd iv <= A + k)
    \/ (pv <= fst iv /\ snd iv <= pv + 112) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= fst iv /\ snd iv <= SP).

  (** a store into new blocks, the z_stream and the free stack keeps the caller's client addresses off the z_stream *)
  Lemma munch_keep_newA : forall L RNG st (NL OB : list ablk3) (FK : list ablock) (mh m m' : mem) W SP pv a,
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL ++ OB) ++ FK) mh -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> Forall (kiv NL pv SP) W ->
    0 <= a < 2^64 -> aclient (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock OB ++ FK) SP a -> ~ (pv <= a < pv + 112) ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a).
  Proof.
    intros L RNG st NL OB FK mh m m' W SP pv a HP SPT MU FW Ha HC NP.
    apply MU. rewrite Mem.wa_unsigned by lia. clear MU.
    pose proof (aclient_split2A L RNG st NL OB FK mh SP a HP HC) as SPL.
    induction FW as [|[l h] W' Hiv FW' IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    unfold kiv in Hiv. cbn [fst snd] in Hiv. intros R.
    destruct Hiv as [(p & A & k & IN & B1 & B2)|[(B1 & B2)|(B1 & B2)]].
    - exact (newblk_not_clientA L RNG st NL OB FK mh p A k SP a HP IN SPT ltac:(lia) HC).
    - apply NP. lia.
    - lia.
  Qed.

  (** the shadow of a stack address is a client address *)
  Lemma shadow_client2A : forall LB SP a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= a < 2^47 -> aclient LB SP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
  Proof.
    intros LB SP a Ha. right; right; right. exists a. split; [left; exact Ha|].
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
    lia.
  Qed.

  Lemma aclient_lower2A : forall LB SP SP' a, SP' <= SP -> aclient LB SP a -> aclient LB SP' a.
  Proof. intros LB SP SP' a H [X|X]; [left; lia| right; exact X]. Qed.

  (**          's cells lie in the image's client ranges (hook_ciA): a store that keeps the client addresses keeps
      them (                      , restated) *)
  Lemma aef_cells_presO : forall LB SP (m m' : mem) (d : DS),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI LB SP m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d.
  Proof.
    intros LB SP m m' d (A1 & A2 & A3 & (rest & RL & A4)) (_ & (iv1 & Hiv1 & I1 & I2) & (iv2 & Hiv2 & J1 & J2)) PR.
    assert (K : forall X cs, rw_cells psegs m X cs ->
              (forall x, X <= x < X + Z.of_nat (cells_size cs) ->
                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI x) ->
              rw_cells psegs m' X cs).
    { intros X cs H HX. pose proof H as [_ (W0 & W1 & _)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.rw_cells_keepK; [exact H|].
      intros x R. exact (proj1 (PR x ltac:(lia) (or_intror (or_introl (HX x R))))). }
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX in *.
    split; [apply K; [exact A1|]; intros x Hx; exists iv1; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat] in Hx;
            split; [exact Hiv1| lia]|].
    split; [apply K; [exact A2|]; intros x Hx; exists iv1;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; split; [exact Hiv1| lia]|].
    split; [apply K; [exact A3|]; intros x Hx; exists iv1;
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; split; [exact Hiv1| lia]|].
    exists rest. split; [exact RL|]. apply K; [exact A4|]. intros x Hx. exists iv2.
    rewrite cbsz4096A in Hx. split; [exact Hiv2| lia].
  Qed.
End NewBlk.
