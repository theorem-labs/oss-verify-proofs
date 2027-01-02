(*                      (          , row A_A16,             ; api r2         , ASan pin          =                            ,
   lps         ): D17b/DUA/Tr2/Pf/A_A16_proof.v = THE ROW A_A16 (arm 16, dsl.c OP_INF_SETDICT, inlined in target_run on
   the r2 ASan pin):                 EDITION 2 (RA-1; =       Seg/A_A16.v) A_A16_stmt := ArmBudAS.arm_stmtAxTSB .. at the
   instance (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 16. Symbol plus
   offset only.
   ROUTE:           's relabel e11 A16_setdictA (the 11-15 text below, replay-free by grep -c), the 11-15 walk A16_segA
   re-pointed to the placed r2 walk               (                                   ), then edited for r2 by hand:
   - the r2 arm_stmtA's register list (no s6 / s10);
   - sdA_s1: r2 parks nothing in the frame (11-15 stored the op index in the word 496: st496_closeA is gone); the op
     index stays in s4, the state at want_inf's entry is the arm entry's (ASpPres.presFA_refl);
   - sdA_s2 / sdA_s3: sc_dict = [[S1 + 464] + 52], the word 464 by aframe_slot464A below (ArmStmtA.aflo_cells word 58;
     11-15: the word 440);
   - the NULL stream: r2's SKIP tail + 0x2ba0 (A_A16_walk.A16_SKIP) closed by          's Sp/A_tr_skipA (arm_skipQA /
     arm_skipQ_introA / arm_skipQ_closeA; 11-15: A_tr_closeA's rc-2 entry + 0x2fa8, arm_rc2QA);
   - sdA_s6: s8 = (rc != 0), s4 = s5 = the op index, s6 = the frame word 456 (SHB); the tail entry + 0x566c
     (A_tr_closeA.arm_tailQA; 11-15: s6 = (rc != 0), the words 512 / 496, + 0x58f4);
   - THE LIFT, as          's A_A23_proof (b21962f6): setdict_AxT -> ArmStmtAS.arm_stmtAxTS_of ->
     ArmBudAS.arm_stmtAxTSB_of0 with BK16 / BKK16 -> Seg.A_A16.A_A16_stmt.
   SECTION HYPOTHESES (r2): the 11-15 list below plus BK16, BKK16.
   THE 11-15 HEADER (      's trial text over the contract set r4) follows; its offsets are the 11-15 image's.

   Orig/DUA/Sp/A16_setdictA.v: THE TOP OF ARM 16 [inf_setdict] OF THE ORIGINAL ASan IMAGE (dsl.c OP_INF_SETDICT, INLINED
   in target_run): the contract's arm_stmtA 16, WORD FOR WORD, at the concrete library representation, for the model
   ZArmsGen.op_inf_setdict; arm_stmtAx 16 and arm_stmtAxT 16 by the contract's own lifts. It restates the patched
   DUA/Sp/A_setdictA.setdict_A (       ) for the inlined arm.

   HOW IT WAS MADE: a hand merge of two texts over       's segments Orig/DUA/Sp/A_A16_walk.v fe921fbb (sdA_s1 .. sdA_s6):
   (a) THE FRAME AND THE TWO ENDS are       's top of arm 6 [def_setdict] of this image (Orig/DUA/Sp/A6_setdictA.v r0
       46912f6c): the first instruction stores the op index in the frame word 496 (closed by A38_kitA.st496_closeA);
       want_inf at sp = s1 with target_run's own frame; s == NULL -> THE rc 2 ENTRY + 0x2fa8 (      's arm_rc2QA);
       stage_bytes(V, sc_dict, 32768, K_RAW) as a Section hypothesis [STAGE] at A_stageSo's statement; the last
       segment and THE TAIL ENTRY + 0x58f4 (arm_tailQA); the walk's post is arm_tailQA \/ arm_rc2QA; no local: afkA rides
       through every site by ASpKitS.afk_keepVA.
   (b) THE INFLATE MIDDLE is the patched arm 16 top's (its mover's twin                                  , red only
       for the absent patched walk text), with the sites' context F itself in place of the pushed dsl_step frame and
       sp = s1 = ac_s1 F: inflateSetDictionary through the allocator hooks (A_irwStmt.inflateSetDictionary_stmtA, ISD;
       its leaf kept by A_zleafA for CARq / CARw), the slot re-filed (A_refileIS (G), REFILE_G), the note, note_msg
       (A_notemsgS, NMSG; the stream's msg text by MSGB_A / MSGS).
   WHAT IS NOT IN IT: no dsl_step frame, no fake frame of dsl_step, no exit through A_copyTA.exit_frameA (the patched
   top's F', HDR / TAIL / MAP facts and its laws HSM, FREL, RTMS, AFLAG, ACI_DSLC .. ACI_RSEG, LAWS, TFP .. LVM, AMC are
   gone); the stream representation is the concrete one, so SREP_IA is gone.
   SECTION HYPOTHESES: Z16, GS_ACI, ACI_FILE, ACI_BUF, HCI, WSITE, STAGE, ISD, REFILE_G, NOTE, NMSG, MSGB_A, MSGS.
   THE FRAME-TOP CONJUNCT is used in its weak form only (TOPW; marked "USES THE FRAME-TOP CONJUNCT").
   WHAT THE CALLS OWE OVER THE SET (the rows note's section 4, "CALLERS OWE"):
   - (ii) THE OUT-SLOT FORM, ONE MORE BULLET: WSITE (A_wisiteS.want_inf_siteA_stmt): `sp + Z.of_nat (cells_size flo) + 8
     <= ac_sp F - 32`, closed from FLO (= 568) and ESPn by `clear - FLO ESPn; lia`;
   - (iii) STRONGER BY 32, NO NEW BULLET: NOTE (A_nsiteS.note_siteA_stmt), STAGE (A_stageSo.stage_siteAo_stmt), NMSG
     (A_notemsgS.note_msg_siteAo_stmt), and the hook-pre of ISD (A_ipushHA's form): each is closed from ESPn as before;
   - (iv) ISD's library-call line `.. <= al_top`: from TOPW and ESPn (the marked line); REFILE_G is not a site;
   - (v) the frame's footprint at the two ends goes through A38_kitA.endR38.
   STAGE and NMSG are Section hypotheses at the set's statements: their proof texts (A_stageA, A_notemsgA) are not built
   over the set.
   The body passed a draft-check over the old contract at a scratch name (edition c3         , tag s2e3); against it this
   text differs in: this header, the Require sentence of the kits (A8_axA, never used by name, is gone), FLO and the one
   new bullet at WSITE, and comments. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarDef ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_nsiteS A_nsiteSo A_notemsgS A_copyTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteS A_ksiteA ArmKitM1A ArmKitM2A A_stageSo A_refileIS MsgsTopA.
(* zlib 1.4 (LibRepA revision 8): the call's leaf, and the CARq / CARw steps *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zleafA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
(*       's,       's,       's,       's kits and the segments *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA A_tr_tailA A_tr_closeA AFrameWA ASpPres AFpZoneA ATopKitA ASpKitS A4_ubA A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.   (* r2: the arm's walk (11-15: Sp/A16_segA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_skipA.   (* r2: the SKIP close (11-15: A_tr_closeA's rc-2 family) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (* the footprint tactics *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the lift (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A16.   (* the row's statement, edition 2 (RA-1) *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Ltac zlenS := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(* ===================================================================== *)
(** ** the note's line and note_msg's (U_setdict's / A_infoA's image-free facts, restated: no arm file is Required) *)
(* ===================================================================== *)
Lemma udigits_aux_lengthSD : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_lengthSD : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_lengthSD 23 (v / 10)). lia.
Qed.
Lemma sdecZ_lengthSD : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_lengthSD (- v)). pose proof (udecZ_lengthSD v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_lengthSD : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_lengthSD : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lengthSD. reflexivity. Qed.

(** dsl.c:1283  "inf_setdict n=%lu rc=%d\n" *)
Lemma setdict_line_lenSD : forall n r,
  1 <= zlength (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl) <= 239.
Proof.
  intros n r. unfold zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_lengthSD n) as L1. pose proof (sdecZ_lengthSD r) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (udecZ n). generalize dependent (sdecZ r). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma setdict_line_bytesSD : forall n r,
  Forall (fun ch => 0 <= ch < 256) (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ r ++ DslZlib.nl).
Proof.
  intros n r. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
Module SDLineA.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zconvs.
  Lemma zline_inf_setdictSD : forall n rc, 0 <= n < 2^64 -> -2^31 <= rc < 2^31 ->
    renders ZF_inf_setdict_n [PA_lu n; PA_i rc]
      (DslBytes.s "inf_setdict n="%string ++ udecZ n ++ DslBytes.s " rc="%string ++ sdecZ rc ++ [10]).
  Proof. intros. pp_zline. Qed.
End SDLineA.

(** dsl_report's line is short (A_infoA.report_line_lenA); note_msg's line is one such line or "  msg none" *)
Lemma report_line_lenSD : forall what rc p, (length what <= 64)%nat -> 1 <= zlength (report_line what rc p) <= 239.
Proof.
  intros what rc p H. unfold report_line, zlength. rewrite !length_app. cbn [length DslBytes.s String.length Ascii.N_of_ascii].
  pose proof (sdecZ_lengthSD rc). pose proof (udecZ_lengthSD (Z.of_N (lengthN p))). unfold udecN. rewrite hex16_lengthSD. lia.
Qed.
Lemma nm_line_lenSD : forall z, zlength (A_notemsgS.nm_lineA z) <= 239.
Proof.
  intros z. unfold A_notemsgS.nm_lineA. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - exact (proj2 (report_line_lenSD (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z))
                    ltac:(apply Nat.leb_le; vm_compute; reflexivity))).
Qed.

(** the meter across inflateSetDictionary: the table grown, one tick at most (U_reset2.mf_hookR, restated) *)
Lemma mf_isdA : forall (d : DS) bl n, d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + 1 ->
  mf 1 d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros d bl n Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** s->msg's shadow byte: the z_stream's shadow is zero over its 112 bytes (ZiRepA's isk_shA) *)
Lemma shz0_at48A : forall (m : word -> option byte) pv, pv mod 8 = 0 -> 0 <= pv ->
  shz0 psegs m pv 112 -> u8ro psegs m (shadow_of (pv + 48)) [Z_to_bv 8 0].
Proof.
  intros m pv P8 P0 Z. unfold shz0 in Z.
  assert (N14 : nshz pv 112 = 14%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((pv + 112 - 1) / 8 - pv / 8 + 1) with 14 by (clear - P8 P0; Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N14 in Z. change (repeat (Z_to_bv 8 0) 14) with (repeat (Z_to_bv 8 0) 6 ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 7)
    in Z.
  pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) Z)) as ZR.
  pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) ZR)) as ZM.
  rewrite repeat_length in ZM. cbn [Z.of_nat Pos.of_succ_nat] in ZM.
  replace (shadow_of (pv + 48)) with (shadow_of pv + 6); [exact ZM|].
  rewrite !shadow_of_div. clear - P8 P0. Z.div_mod_to_equations. lia.
Qed.

(** r2: the frame word 464 (ArmStmtA.aflo_cells word 58; ASpKitW.slots_scA's 464) holds AddrA.p_target_run__524, the
    base A_A16_walk's sdA_s2 / sdA_s3 read sc_dict through (11-15: the word 440 of A38_kitA.aframe_slots38A) *)
Lemma aframe_slot464A : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
  rw_cells psegs m (ac_s1 F + 464) [C8 (wz A_A16_walk.A16_P524)].
Proof.
  intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
  pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegs m (ac_s1 F)
                              (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)) as H0.
  exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 58 H0)).
Qed.

Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

Section SetDict16A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (proved for LibRepFullA:       's A_libfullA), as arm 6's top *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.

  (** the arm family has op_inf_setdict at index 16: THE SAME MODEL as the patched arm's *)
  Hypothesis Z16 : zstepD 16%N = ZArmsGen.op_inf_setdict (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the allocator hooks' image ranges (inflateSetDictionary may allocate its window through fa_zalloc_hook) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the sites: want_inf, the stage (stage_bytes), the note, note_msg *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis NMSG : A_notemsgS.note_msg_siteAo_stmt LIB hp AI glob_shzA.
  (** inflateSetDictionary's whole call (through the hooks); the slot re-filed after it *)
  Hypothesis ISD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.inflateSetDictionary_stmtA AI RESV.
  Hypothesis REFILE_G : A_refileIS.refile_infGA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  (** strm->msg of an inflate stream is NULL or one of inflate's texts; what note_msg needs of such a text (the patched
      top's two hypotheses, word for word at the Orig module paths) *)
  Hypothesis MSGB_A : forall m msg p, mem_inv psegs m -> 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA.

  (** THE STATEMENT: the contract's arm_stmtA at k = 6, word for word *)
  Theorem setdict_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 16%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn stw h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the tail entry or to the rc 2 entry, then       's closes ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (fun p s' RNG' ms' =>
                 A_tr_closeA.arm_tailQA LIB hp AI glob_shzA F RNG 16%N d m T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0
                   p s' RNG' ms'
                 \/ A_tr_skipA.arm_skipQA LIB hp AI glob_shzA F RNG 16%N d m T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0
                      p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ. destruct HQ as [HQ|HQ].
         - eapply (A_tr_closeA.arm_tailQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
             [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ].
         - eapply (A_tr_skipA.arm_skipQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF);
             [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    (* THE FRAME-TOP CONJUNCT of actx_okA (its 8th: `ac_sp F - 32 <= al_top (ac_L F)` at ArmStmtA r4) is named TOPW
       here and TOP is CLEARED: no line of this proof uses more than `ac_sp F - 32 <= al_top`, by name or through lia. *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    assert (TOPW : ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) by (clear - TOP; lia).
    clear TOP.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ---- where target_run's fake frame and its real frame lie ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; lia).
    clear FWIN FKF.
    assert (S1R : ac_lo F + (ARM_STACK_A - A_TRF_SIZE) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F
                  /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A, A_TRF_SIZE in *; clear - ALO ALS AAB AB47 ESPn AL; lia).
    unfold ARM_STACK_A, A_TRF_SIZE in S1R.
    assert (VLO : V_A F + 568 <= ac_lo F) by (unfold V_A, A_V_OFF; clear - FBL S1R; lia).
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 16%N d) with (zstepD 16%N d).
    rewrite Z16. unfold ZArmsGen.op_inf_setdict.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo0 & RIMG0).
    (* ==== sdA_s1 (r2): a0 = V ; a1 = NULL ; jal want_inf. r2 parks nothing in the frame (11-15 stored the op index in
            the slot 496): the op index stays in s4, the memory and the frame are the entry's ==== *)
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 16%N) with A_A16_walk.A16_ENTRY.
    apply (A_A16_walk.sdA_s1 FR fc (ac_s1 F) (V_A F)).
    (* ---- the state at want_inf's entry, under the 11-15 proof's names ---- *)
    pose proof MC as MC1. pose proof AF as AF1. pose proof AK as AK1.
    pose proof (ASpPres.presFA_refl AI F (winVA F) m) as P01.
    set (XK := X) in *. set (m1 := m) in *.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF1 as AF1c. unfold aframeA, aframe_cells in AF1c.
    set (flo := aflo_cells (ac_fr F) T XK) in *.
    set (fhi := afhi_cells sn stw h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T XK w sn stw h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (unfold flo; rewrite aflo_cells_size; reflexivity).
    (* ==== w <- want_inf (WSITE, hn = 0): no free-trace premise (want_def's), one more: the out slot is a word ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    (* SITE CALL (A_wisiteS, the out-slot form, CALLERS OWE (ii)): ONE MORE BULLET after the frame's equation:
       `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32` (the out slot at s1 + 568 lies below the frame's last 32 bytes) *)
    { eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | exact PLP | exact ROOM | exact ARS | exact AF1c
        | rewrite (FSZw hv); lia
        | clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A; lia
        | left; reflexivity
        | unfold flo; rewrite aflo_cells_size; reflexivity
        | unfold A_A16_walk.A16_RET_WI; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (HV0 : hv' = hv) by (destruct w as [[[[slot hnv] z] st]|];
                                 [destruct WR as (_ & _ & _ & _ & _ & Xh); cbn [Z.eqb] in Xh; exact Xh
                                 | destruct WR as (_ & Xh); exact (Xh eq_refl)]).
    subst hv'.
    (* ---- at m3: the frame, the locals (the site keeps the callers' frames), the preservation ---- *)
    assert (AF3 : aframeA F T XK hv sn stw h2 fsv m3) by exact FRC3.
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    assert (PR03 : presFA AI F (winVA F) m m3) by exact (ASpPres.presFA_trans AI F _ _ _ _ P01 PR13).
    pose proof (aframe_slot464A F T XK hv sn stw h2 fsv m3 AF3) as C464_3.
    (* ==== t <- zget ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    (* the sc_dict cell at m3 *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & SPC3
                       & MI3 & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GLOB3 & VH3 & PEN3).
    fold (LBa F LA3 LBL3) in HP3.
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA3
                        & C13 & C23 & C33 & C43 & J13 & J23 & J33).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA3 ++ LBL3)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA3; apply in_or_app; right; cbn; tauto. }
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 _ HP3 IN3L) as (Y1 & _ & Y3).
    unfold ab3_addr, ab3_size in Y1, Y3. cbn [fst snd] in Y1, Y3.
    assert (B3L : AddrA.img_hi <= A3 /\ A3 + 32784 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in Y1. clear - Y1 Y3. lia. }
    clear Y1 Y3.
    destruct w as [[[[slot hnv] z] st]|].
    2: { (* ======== no stream: SKIP, by the rc 2 entry (the frame word 496 holds the op index) ======== *)
      destruct WR as (-> & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A16_walk.sdA_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 0 (A3 + 16));
        [ lia | clear - B3L AH; lia | clear - S1R; lia | clear - S1R; lia | exact C464_3 | exact C33
        | exact (RSo1 464 ltac:(lia) ltac:(lia)) | exact RIMG1 | intros _ | intros X0; exfalso; apply X0; reflexivity ].
      apply evt_done. cbv beta. right.
      eapply (A_tr_skipA.arm_skipQ_introA LIB hp AI glob_shzA F RNG RNG1 16%N d d1 s1' T XK hv sn stw h2 fsv m m3).
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG1 d d1 s1' m m3 c1 T XK hv sn stw h2 fsv 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the dictionary's buffer is staged ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & _).
    rewrite T33. cbn [negb]. cbv beta iota.
    apply im_prefix.
    eapply (A_A16_walk.sdA_s2 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv (A3 + 16));
      [ lia | clear - B3L AH; lia | clear - S1R; lia | clear - S1R; lia | exact C464_3 | exact C33
      | exact (RSo1 464 ltac:(lia) ltac:(lia)) | exact RIMG1 | intros X0; exfalso; clear - X0 PVR; lia | intros _ ].
    apply evt_done.
    (* ==== d <- stage SC_DICT K_RAW (STAGE, at sp = s1) ==== *)
    assert (PLP1 : 0 < zlength (d_prog d1)) by (rewrite (mfa_prog _ _ _ MF1); exact PLP).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    (* SITE CALL (A_stageSo, CALLERS OWE (iii)): no new bullet; the line `sp <= ac_sp F - 32` is the `clear - ESPn; lia` below *)
    { eapply (STAGE F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 2%nat (A3 + 16) K_RAW (ac_s1 F));
        [ exact AOKs | exact FP1 | exact MO3 | exact DI1 | exact PLP1 | lia
        | exact C33 | clear - B3L AH; lia | left; reflexivity
        | unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A; clear - ESPn; lia
        | clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold A_A16_walk.A16_RET_STAGE; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM1 ]. }
    cbv beta. intros [inb d2] s2' RNG2 ms2 (FPLE2 & ES2 & PO2). subst s2'.
    unfold A_stageSo.stage_postAo in PO2.
    destruct PO2 as (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & FR2 & fc2 & m4 & c2 & -> & FRM2
                     & MO4 & EH4 & EA4 & DK4 & MF24 & DI2 & ILEN & IBY & DICTB4 & PR34 & MU4 & WM4).
    cbn [fst snd]. cbv beta.
    change (Z.of_N (A_stageSo.scr_capA 2)) with 32768 in ILEN, MU4.
    unfold A_stageSo.STAGE_STACK_A in MU4.
    pose proof DK4 as (KP4 & KC4 & KF4 & KH4 & KT4 & KA4 & KB4 & KS4 & KN4 & _).
    assert (FPK12 : fpk (ac_L F) RNG1 RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) RNG1 RNG2 FPLE2).
    assert (FPLE02 : fpk (ac_L F) RNG RNG2)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPK12]).
    assert (FP2 : fpA F RNG2)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG2 RNG _ _ m AOKs HP FPK12 FP1).
    destruct (A38_kitA.frame_rngs38A F RNG2 AOK ESP FP2) as (RSo2 & RIMG2).
    (* ---- the stage's writes: V's two words, sc_dict's payload, its stack window below s1; apart from the frame and
            sc_dict's cell ---- *)
    match type of MU4 with munch ?W0 _ _ => set (W4 := W0) in MU4 end.
    assert (DW4 : forall A0 n0, (A0 + n0 <= V_A F + 16 \/ V_A F + 176 <= A0) ->
                    (A0 + n0 <= A3 + 16 \/ A3 + 16 + 32768 <= A0) ->
                    (A0 + n0 <= ac_s1 F - 4144 \/ ac_s1 F <= A0) -> disjoint_from W4 A0 n0).
    { intros A0 n0 H1 H2 H3. subst W4. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (C34 : rw_cells psegs m4 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
    { eapply rw_cells_transport; [exact C33| exact MU4| exact WM4|].
      change (Z.of_nat (cells_size [C8 (wz (A3 + 16))])) with 8.
      apply DW4; unfold V_A, A_V_OFF; clear - B3L FBL S1R AL; lia. }
    assert (AF4 : aframeA F T XK hv sn stw h2 fsv m4).
    { apply (A4_ubA.aframe_keep4A F T XK hv sn stw h2 fsv W4 m3 m4 FSV AF3 MU4 WM4).
      apply DW4; clear - VLO B3L S1R; lia. }
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK PR34 AK3).
    pose proof (aframe_slot464A F T XK hv sn stw h2 fsv m4 AF4) as C464_4.
    (* ---- the invariant at m4, the slot's stream ---- *)
    pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & SPC4
                       & MI4 & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GLOB4 & VH4 & PEN4).
    fold (LBa F LA3 LBL3) in HP4.
    destruct LR4 as (HA & LX4).
    pose proof LX4 as (_ & (_ & SLR4) & LRL4 & _).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |})
      by (rewrite KH4; exact NTH1).
    assert (PWS2 : nthN slot (pws c2) 0 = pv) by (unfold pws; rewrite EH4; exact PWS1).
    pose proof (SLR4 (N.to_nat slot) SLT') as SL4.
    rewrite <- !nthN_nth, PWS2, NTH2 in SL4.
    unfold slot_repA in SL4. cbn [h_kind h_p h_n] in SL4. destruct SL4 as (_ & _ & ILA4 & SREP4).
    destruct ILA4 as (sblk & INsblk & EPV & SBSZ).
    assert (INsL : In sblk (ac_lb F ++ LA3 ++ LBL3)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m4 _ HP4 INsL) as (SB1 & _ & SB3).
    assert (SB10 : AddrA.img_hi <= ab3_addr sblk).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in SB1. clear - SB1. lia. }
    clear SB1.
    destruct (stk_split psegs m4 (ac_lo F) (ac_s1 F) (ac_sp F) STK4 ltac:(unfold ARM_STACK_A in *; lia))
      as [STL4 STH4].
    assert (SZW4 : stk_shz0 psegs m4 (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ISDW_STACK_A).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZS4];
        unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ISDW_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia. }
    (* the scratch interval sc_dict's payload, apart from every other block of the list *)
    assert (TLE3 : scr_tailA LA3 = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tailA. rewrite ELA3, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    set (S3 := [(A3 + 16, A3 + 16 + 32768)]).
    assert (SI3 : scr_ivsA LA3 S3).
    { intros iv [<-|[]]. exists (p3, A3, 32784). split; [rewrite TLE3; cbn; tauto|]. unfold ab3_addr, ab3_size; cbn [fst snd]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA3 LBL3 m4 S3 HP4 SI3) as SF3.
    assert (IN3B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p3) A3 32784) (LBa F LA3 LBL3)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p3) A3 32784)
        with (to_ablock (p3, A3, 32784)). apply In_LBa_l. exact IN3L. }
    (* ==== S2: s1 = n ; inflateSetDictionary(s, sc_dict, n) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & _).
    eapply (A_A16_walk.sdA_s3 FR2 fc2 (ac_s1 F) (V_A F) _ RNG2 m4 pv (zlength inb) (A3 + 16));
      [ zlenS; lia | clear - B3L AH; lia | clear - S1R; lia | clear - S1R; lia | exact C464_4 | exact C34
      | exact (RSo2 464 ltac:(lia) ltac:(lia)) | exact RIMG2 | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { (* LibRepA revision 8 (zlib 1.4): the call's LEAF is kept (A_zleafA), for CARq / CARw across inflateSetDictionary *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply ISD with (L := ac_L F) (RNG := RNG2) (d := d2) (s := s1') (LB := ac_lb F ++ LA3) (LBL := LBL3) (FK := ac_fk F)
                      (HA := HA) (lo := ac_lo F).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_hook_preA.
        rewrite (unsigned_lit (ac_s1 F)) by (unfold ARM_STACK_A in *; lia).
        repeat match goal with |- _ /\ _ => split end;
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP4
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
          | |- LibRepA.lbl_relA _ _ => exact LRL4
          | |- aef_cells _ _ _ _ _ => exact AEF4
          | |- 0 <= d_sched32 _ => exact (proj1 (vw_sched32 _ (di_wf _ DI2)))
          | |- d_sched32 _ < _ => exact (proj2 (vw_sched32 _ (di_wf _ DI2)))
          | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ (di_wf _ DI2)); lia
          | |- d_alloc_n _ + 1 < _ =>
              rewrite KN4; pose proof (mf_alloc_n _ _ _ MF1'); unfold ARM_TICKS_MAX in *; lia
          | |- Forall _ (d_cfg _) => exact (vw_cfg _ (di_wf _ DI2))
          | |- ids_ok _ _ => exact (di_ids _ DI2)
          | |- mem_inv _ _ => exact MI4
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT4
          | |- stk _ _ _ _ => exact STL4
          | |- ATOP + 4096 <= _ => exact ALO
          | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
          | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ISDW_STACK_A <= _ =>
              unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.ISDW_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia
          (* USES THE FRAME-TOP CONJUNCT, IN ITS WEAK FORM ONLY: the call's sp = s1 = ac_sp F - 704 lies below al_top *)
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top _ => clear - TOPW ESPn; lia
          | |- _ mod 16 = 0 => clear - A32 ESPn; Z.div_mod_to_equations; lia
          | |- stk_shz0 _ _ _ _ => exact SZW4
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 =>
              unfold A_A16_walk.A16_RET_SET; rewrite unsigned_lit by (cbn; lia); reflexivity
          | |- frm0 _ => exact FRM2
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
              first [exact FSTK2| exact FSTKS2| exact FIMG2| exact FIMGS2]
          | |- ?g => idtac "UNM" g; fail "UNMATCHED"
          end.
      - apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      - exact UZ1.
      - exact SREP4.
      - exists sblk. split; [| unfold ab3_addr, ab3_size in *; lia].
        apply in_or_app; left; apply in_or_app; right. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk.
      - (* the stream lies below the arm's stack *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
        constructor; [right; cbn [snd]; unfold ab3_addr, ab3_size in *; lia|].
        apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
        destruct (bmapA (d_blocks d2) LBL3 b) as [blk|] eqn:EB; [| destruct Hiv].
        destruct Hiv as [<-|[]]. right. cbn [fst snd].
        assert (INBk : In blk (ac_lb F ++ LA3 ++ LBL3)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA3 LBL3 m4 _ HP4 INBk) as (_ & _ & BT). lia.
      - (* the stream's footprint: its z_stream and its blocks, slices of live heap blocks *)
        split.
        + intros P' n' H1 H2 H3.
          destruct sblk as [[ps As] ns]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns P' n' HP4); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps) As ns)
            with (to_ablock (ps, As, ns)). apply In_LBa_l. exact INsL.
        + intros b blk Hb EB P' n' H1 H2 H3.
          assert (INBk : In blk (ac_lb F ++ LA3 ++ LBL3)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          destruct blk as [[pb' Ab'] nb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb' Ab' nb' P' n' HP4); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb') Ab' nb')
            with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk.
      - exact DICTB4.
      - exact IBY.
      - zlenS; lia.
      - lia.
      - exists (p3, A3, 32784). split; [apply in_or_app; left; apply in_or_app; right; rewrite ELA3; apply in_or_app;
                                        right; cbn; tauto|].
        unfold ab3_addr, ab3_size; cbn [fst snd]. zlenS; lia.
      - left. zlenS. lia.
      - (* the dictionary (sc_dict's payload) lies apart from the stream *)
        intros a Ha. pose proof (sfa_blk _ _ _ _ SF3) as SFB.
        split.
        + intros Hs. unfold fp_strmA in Hs.
          destruct (SFB (A3 + 16, A3 + 16 + 32768) sblk (or_introl eq_refl)
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply LibRepAP.pay_arenaA_sub; exact INsblk))
            as [Xq|Xq]; cbn [fst snd] in Xq; unfold ab3_addr, ab3_size in *; zlenS; lia.
        + intros (b & blk & Hb & EB & Hr).
          destruct (SFB (A3 + 16, A3 + 16 + 32768) blk (or_introl eq_refl)
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ EB)))
            as [Xq|Xq]; cbn [fst snd] in Xq; zlenS; lia.
      - (* the dictionary's slice of sc_dict's block *)
        intros P' n' H1 H2 H3.
        apply (A_ksiteA.blk_factsK AI _ _ _ _ _ p3 A3 32784 P' n' HP4 IN3B); zlenS; lia.
      - (* A_irwStmt r2: the slot's carrier, the table invariant's INF_CAR *)
        pose proof LX4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI4 & _).
        pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
        apply (ICAR {| h_kind := K_INF; h_p := Some (ZO_inf z st); h_n := hnv |} z st); [| reflexivity].
        rewrite <- NTH2, nthN_nth. apply nth_In. rewrite (vw_h_len _ (di_wf _ DI2)). exact SLT'. }
    cbv beta. intros [[ist' zr] d3] s3' RNG3 ms3 [PO3 LEAF3].
    (* the model's row at the call's leaf: CARq and CARw kept (DU/ZtKeepQ.isetdict_carq / isetdict_carw) *)
    assert (CQW3 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq st ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist')
                   /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw st ->
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw ist')).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF3) as (g3 & EZL3).
      cbv beta in EZL3. cbn [fst] in EZL3.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.isetdict_carq _ _ _ _ _ _ _ _ _ EZL3)
             | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.isetdict_carw _ _ _ _ _ _ _ _ _ EZL3)]. }
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.isdw_postA] in PO3.
    destruct PO3 as (FPLE3 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR3 & fc3 & m5 & nb & NL
                     & -> & FRM3 & ED3 & AN3 & NBF & NBND & LRN & HP5 & SOE5 & AEF5 & MI5 & RT5 & STK5 & SZS5 & FRK5 & RCR
                     & PERM5 & SREP5 & CARK & HEADK).
    cbn [fst snd]. cbv beta iota.
    rewrite (unsigned_lit (ac_s1 F)) in STK5, FRK5 by (unfold ARM_STACK_A in *; lia).
    fptr_as FPLE02 FPLE3 FPLE03.
    (* ---- what inflateSetDictionary may write lies below ATOP: the stream, its blocks, the hook's two counters ---- *)
    assert (XLO : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.isdX (bmapA (d_blocks d2) LBL3) pv st a -> a < ATOP).
    { intros a [Xq|[(b & blk & Hb & EB & Hr)|Xq]].
      - unfold fp_strmA in Xq. unfold ab3_addr, ab3_size in *. lia.
      - assert (INBk : In blk (ac_lb F ++ LA3 ++ LBL3)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA3 LBL3 m4 _ HP4 INBk) as (_ & _ & BT). lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Xq. lia. }
    assert (K45 : forall a, ac_s1 F <= a < ac_sp F -> m5 (Mem.wa a) = m4 (Mem.wa a)).
    { intros a Ha. refine (proj1 (FRK5 a _ _ _)); [unfold ARM_STACK_A in *; lia| left; unfold ARM_STACK_A in *; lia|].
      intros Xq. pose proof (XLO a Xq). unfold ARM_STACK_A in *. lia. }
    (* ==== hstore slot K_INF (zr_strm zr, st') hn: the slot re-filed (A_refileIS (G)) ==== *)
    pose proof (REFILE_G F RNG2 RNG3 d2 d3 s1' s3' m4 m5 c2 LA3 LBL3 NL errv3 HA slot z (zr_strm zr) st ist' hnv pv
                  (ac_s1 F) nb AOKs MO4 LX4 DI2 SLT NTH2 PWS2
                  ltac:(clear - S1R; lia)
                  ltac:(clear - ESPn; lia) FPLE3
                  ltac:(intros a H1 H2 H3; apply FRK5; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2
                                                       | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.isdX,
                                                           A_refileIS.strm_XIA in *; tauto])
                  ED3 AN3 ltac:(pose proof (mf_alloc_n _ _ _ MF1'); unfold ARM_TICKS_MAX in *; lia) NBF NBND LRN
                  ltac:(unfold LBa; rewrite <- app_assoc in HP5; exact HP5) SOE5 AEF5 MI5 RT5 STK5
                  SREP5 PERM5 (LibRepA.cars_step _ _ CARK (proj1 CQW3) (proj2 CQW3))
                  (or_intror HEADK)) as (MO5 & PR45 & DIR & LXR).
    set (dR := A_refileIS.refile_iA d3 slot (zr_strm zr) ist' hnv) in *.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG3 _ s3' m5 c2)
                  (ex_intro _ LA3 (ex_intro _ (NL ++ LBL3) (ex_intro _ errv3 MO5)))) as MCR.
    (* ---- the meter ---- *)
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF24) as MF12.
    assert (MF23 : mf 1 d2 d3).
    { rewrite ED3. apply mf_isdA; [| exact AN3].
      pose proof (mf_pc _ _ _ MF1') as P1. pose proof (mf_fe _ _ _ MF1') as E1.
      pose proof (mf_pc _ _ _ MF12) as P2. pose proof (mf_fe _ _ _ MF12) as E2. lia. }
    assert (MF0R : mf 2 d dR).
    { replace 2 with (1 + 0 + 1 + 0) by reflexivity.
      eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF1'| exact MF12| lia| lia]| exact MF23| lia| lia]
                       | exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF23)| lia| lia]. }
    assert (PCR : d_pc dR <= d_fe dR) by (pose proof (mf_pc _ _ _ MF0R); pose proof (mf_fe _ _ _ MF0R); lia).
    assert (OBR : d_out_bytes dR + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF0R); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
    assert (FP3 : fpA F RNG3) by (fpAk FPLE03; [ exact FP]).
    (* ==== S3: the note "inf_setdict n=%lu rc=%d" (      's site) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A16_walk.sdA_s4 FR3 fc3 (ac_s1 F) (V_A F) _ RNG3 m5 (wz (zr_rc zr)) (wz (zlength inb))).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    (* SITE CALL (A_nsiteS, CALLERS OWE (iii)): no new bullet; the line `sp + 8 * zlength stw <= ac_sp F - 32` (stw = []) is the zlength bullet below *)
    { eapply (NOTE F RNG3 dR s3' m5 c2 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_setdict_n _
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr)]
                A_A16_walk.A_FMT_inf_setdictA (ac_s1 F) []);
        [ exact AOKs | exact FP3 | exact MCR | exact SMF0 | exact SMF3
        | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; unfold ARM_STACK_A in *; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]; rewrite !Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
          rewrite A_copyTA.mod64_mod32CT;
          split; [split; [zlenS; lia| apply Z.mod_small; try change (bv_modulus 64) with (2^64); zlenS; lia]|];
          split; [split; [exact RCR| reflexivity]| exact I]
        | unfold DslZlib.nl; apply SDLineA.zline_inf_setdictSD; [zlenS; lia| exact RCR]
        | vm_compute; reflexivity
        | apply setdict_line_lenSD | apply setdict_line_bytesSD | exact OBR | exact FRM3 ]. }
    cbv beta. intros [[] d6] s6' RNG6 ms6 (FPLE6 & PO6).
    destruct PO6 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6 & -> & FRM6
                     & Ed6 & MC6 & PR56 & MU6 & WM6 & KP6).
    cbn [snd] in Ed6. subst d6. cbn [fst snd]. cbv beta.
    match type of MC6 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
    change (A_nsiteS.vnote_dA true l1 dR) with (vnote_d true l1 dR) in *.
    match type of MC6 with MemInvAc _ _ _ _ _ _ _ _ _ ?c => set (c6 := c) in * end.
    pose proof (ArmKitM1A.vnote_d_pcfe true l1 dR) as (P6 & F6e & O6).
    assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply setdict_line_lenSD).
    assert (DI6 : dinv (vnote_d true l1 dR)) by (apply vnote_d_dinv; [lia| exact OBR| exact DIR]).
    assert (MF06 : mf 3 d (vnote_d true l1 dR)).
    { replace 3 with (2 + 1) by reflexivity. eapply mf_trans; [exact MF0R| apply vnote_d_mf; [lia| exact PCR]| lia| lia]. }
    assert (OB6 : d_out_bytes (vnote_d true l1 dR) + 239 < 2^63)
      by (rewrite O6; pose proof (mf_out_bytes _ _ _ MF0R); unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia).
    fptr_as FPLE03 FPLE6 FPLE06.
    assert (FP6 : fpA F RNG6) by (fpAk FPLE06; [ exact FP]).
    (* ---- the stream's msg cell at m6: the slot's representation in the reopened invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG6 _ s6' m6 _) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & LR6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _ & _ & _ & _ & _ & _
                       & GLOB6 & _ & _).
    fold (LBa F LA6 LBL6) in HP6.
    destruct LR6 as (HA6 & LX6).
    pose proof LX6 as (_ & (_ & SLR6) & _).
    pose proof (ArmKitM2A.vnote_d_same true l1 dR) as (_ & EH6 & _).
    assert (EH3 : d_h d3 = d_h d2) by (rewrite ED3; reflexivity).
    assert (NTHR : nthN slot (d_h dR) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
    { subst dR. unfold A_refileIS.refile_iA.
      transitivity (nthN slot (set_nthN slot (d_h d3) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})
                      h_empty); [reflexivity|].
      apply A_hsiteA.nthN_set_nthN_sameA. rewrite EH3, (vw_h_len _ (di_wf _ DI2)). exact SLT'. }
    assert (PWS6 : nthN slot (pws c6) 0 = pv) by exact PWS2.
    pose proof (SLR6 (N.to_nat slot) SLT') as SL6.
    rewrite <- !nthN_nth, PWS6, EH6, NTHR in SL6.
    unfold slot_repA in SL6. cbn [h_kind h_p h_n] in SL6. destruct SL6 as (_ & _ & ILA6 & SREP6).
    destruct ILA6 as ([[ps6 As6] ns6] & INsblk6 & EPV6 & SBSZ6).
    unfold ab3_addr, ab3_size in EPV6, SBSZ6. cbn [fst snd] in EPV6, SBSZ6.
    assert (INs6 : In (ps6, As6, ns6) (ac_lb F ++ LA6 ++ LBL6)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk6. }
    pose proof (blkA_range AI _ _ _ F LA6 LBL6 m6 _ HP6 INs6) as (_ & _ & SB63).
    unfold ab3_addr, ab3_size in SB63. cbn [fst snd] in SB63.
    assert (IN6B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps6) As6 ns6) (LBa F LA6 LBL6)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap ps6) As6 ns6)
        with (to_ablock (ps6, As6, ns6)). apply In_LBa_l. exact INs6. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA_at_hz
      in SREP6.
    destruct SREP6 as (st6 & _ & S6 & W6 & h6 & ZS6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SHZ6 & _ & _)).
    destruct ZS6 as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MSG6) & _ & _ & _ & _ & _ & PV0 & PV8 & _).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ ps6 As6 ns6 (pv + 48) 8 HP6 IN6B ltac:(lia) ltac:(lia) ltac:(lia))
      as (_ & _ & RQ48 & RQS48).
    assert (RS48 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG6 (shadow_of (pv + 48)) 1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS48.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RQS48| |];
        unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0 PV8;
        Z.div_mod_to_equations; lia. }
    assert (MSGN : zs_msg (zr_strm zr) = MSG_NULL -> ma = 0).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.zmsg_infA in ZM. rewrite E in ZM.
      destruct ZM as [[_ ->]|[R _]]; [reflexivity| unfold MSG_NULL in R; lia]. }
    assert (MSGT : zs_msg (zr_strm zr) <> MSG_NULL -> 0 < ma /\ A_notemsgS.msg_strA m6 ma (ZApiMisc.zmsg (zs_msg (zr_strm zr)))).
    { intros E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.zmsg_infA in ZM.
      destruct ZM as [[Xq _]|[R IN]]; [contradiction|].
      destruct (MSGB_A m6 _ ma MI6 R IN) as (P0 & K).
      destruct (MSGS m6 MI6 GLOB6 _ ma R IN) as (SZ & AW).
      split; [exact P0| exact (K SZ AW)]. }
    (* ==== S4: note_msg(V, s) (       's site) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A16_walk.sdA_s5 FR6 fc6 (ac_s1 F) (V_A F) _ RNG6 m6 pv).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    (* SITE CALL (A_notemsgS.note_msg_siteAo_stmt, CALLERS OWE (iii)): no new bullet; the line `sp <= ac_sp F - 32` is the `lia` below *)
    { eapply (NMSG F RNG6 (vnote_d true l1 dR) s6' m6 c6 LA6 LBL6 errv6 (zr_strm zr) pv ma (ac_s1 F));
        [ exact AOKs | exact FP6 | exact MO6 | exact SMF0 | exact SMF3
        | unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia
        | lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | exact MSG6 | clear - PV8; Z.div_mod_to_equations; lia | lia
        | left; lia | lia
        | exact (shz0_at48A m6 pv PV8 ltac:(lia) SHZ6)
        | exact RQ48 | exact RS48
        | exact MSGN | exact MSGT
        | exact OB6 | exact FRM6 ]. }
    cbv beta. intros [[] d7] s7' RNG7 ms7 (FPLE7 & PO7).
    unfold A_nsiteSo.note_postAo in PO7.
    destruct PO7 as (k0 & k1 & k2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & k3 & k4 & k5 & k6 & FR7 & fc7 & m7 & -> & FRM7
                     & Ed7 & MO7 & PR67 & MU7 & WM7 & KP7).
    cbn [snd] in Ed7. subst d7. cbn [fst snd]. cbv beta.
    set (l2 := A_notemsgS.nm_lineA (zr_strm zr)) in *.
    change (A_nsiteS.vnote_dA true l2 (vnote_d true l1 dR)) with (vnote_d true l2 (vnote_d true l1 dR)) in *.
    assert (LL2 : zlength l2 <= 239) by (subst l2; apply nm_line_lenSD).
    assert (DI7 : dinv (vnote_d true l2 (vnote_d true l1 dR))) by (apply vnote_d_dinv; [exact LL2| exact OB6| exact DI6]).
    assert (MF07 : mf 4 d (vnote_d true l2 (vnote_d true l1 dR))).
    { replace 4 with (3 + 1) by reflexivity.
      eapply mf_trans; [exact MF06| apply vnote_d_mf; [exact LL2| rewrite P6, F6e; exact PCR]| lia| lia]. }
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG7 _ s7' m7 _)
                  (ex_intro _ LA6 (ex_intro _ LBL6 (ex_intro _ errv6 MO7)))) as MC7.
    fptr_as FPLE06 FPLE7 FPLE07.
    (* ---- at m5, m6, m7: target_run's frame (the call keeps [s1, sp): K45; the notes keep what lies at or above
            their sp = s1), the locals (each site and the re-file preserve outside V's window), the preservation ---- *)
    assert (AF5 : aframeA F T XK hv sn stw h2 fsv m5).
    { pose proof AF4 as AF4c. unfold aframeA in AF4c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF4c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T XK hv sn stw h2 fsv FSV) in Ha. apply K45. clear - Ha ESPn. lia. }
    assert (AF6 : aframeA F T XK hv sn stw h2 fsv m6).
    { pose proof AF5 as AF5c. unfold aframeA in AF5c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF5c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T XK hv sn stw h2 fsv FSV) in Ha. apply KP6. clear - Ha S1R. lia. }
    assert (AF7 : aframeA F T XK hv sn stw h2 fsv m7).
    { pose proof AF6 as AF6c. unfold aframeA in AF6c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF6c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T XK hv sn stw h2 fsv FSV) in Ha. apply KP7. clear - Ha S1R. lia. }
    assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR45 AK4).
    assert (AK6 : afkA F m6) by exact (ASpKitS.afk_keepVA AI F m5 m6 AOK PR56 AK5).
    assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m6 m7 AOK PR67 AK6).
    destruct (A38_kitA.aframe_slots38A F T XK hv sn stw h2 fsv m7 AF7) as (C456_7 & _).
    assert (PR07 : presFA AI F (winVA F) m m7).
    { eapply (ASpPres.presFA_trans AI F); [exact PR03|].
      eapply (ASpPres.presFA_trans AI F); [exact PR34|].
      eapply (ASpPres.presFA_trans AI F); [exact PR45|].
      eapply (ASpPres.presFA_trans AI F); [exact PR56| exact PR67]. }
    assert (FP7 : fpA F RNG7) by (fpAk FPLE07; [ exact FP]).
    destruct (A38_kitA.frame_rngs38A F RNG7 AOK ESP FP7) as (RSo7 & RIMG7).
    assert (RCV : 0 <= rc_okZ (zr_rc zr) <= 2)
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); lia).
    (* ==== ret (rc_okZ rc): sdA_s6 (r2: s8 = (rc != 0) ; s4 = s5 = the op index ; s6 = the frame word 456 = SHB) and
            the tail entry + 0x566c (11-15: s6 = (rc != 0), s8 / s5 from the frame words 512 / 496, the tail + 0x58f4) ==== *)
    apply A_hsiteA.implMDA_retD'.
    eapply (A_A16_walk.sdA_s6 FR7 fc7 (ac_s1 F) (V_A F) _ RNG7 m7 (zr_rc zr) (wz SHB) (wz (Z.of_N 16)));
      [ exact RCR | clear - S1R; lia | clear - S1R; lia | exact C456_7
      | exact (RSo7 456 ltac:(lia) ltac:(lia)) | ].
    replace (wz (if zr_rc zr =? 0 then 0 else 1)) with (wz (rc_okZ (zr_rc zr)))
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
    apply evt_done. cbv beta. left.
    eapply (A_tr_closeA.arm_tailQ_introA LIB hp AI glob_shzA F RNG RNG7 16%N (rc_okZ (zr_rc zr)) d
              (vnote_d true l2 (vnote_d true l1 dR)) s7' T XK hv sn stw h2 fsv m m7);
      [ exact RCV | ].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG7 d (vnote_d true l2 (vnote_d true l1 dR)) s7' m m7 _ T XK hv sn stw h2 fsv 4);
      [ exact FPLE07 | exact FP7 | exact ESP | exact AOK | exact MC7 | exact AF7 | exact AK7
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR07| exact WVA]
      | exact DI7 | exact MF07 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM7 ].
  Qed.

  (** the two forms the machine record asks, by the contract's own lifts *)
  Theorem setdict_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 16%N.
  Proof. apply arm_stmtAx_of. exact setdict_A. Qed.
  Theorem setdict_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 16%N.
  Proof. apply arm_stmtAxT_of. exact setdict_Ax. Qed.

  (** ===== THE RA-1 INSTANCE (                edition 2) AND THE BUDGET LIFT (   ), as          's A_A23_proof: this
      Section is already at the instance (LIB, hp), so the lift needs only the two pure model facts for op 16 ===== *)
  (** the budget lift's two pure model facts for op 16 (   ; the composition discharges them,    ) *)
  Hypothesis BK16 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.
  Hypothesis BKK16 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 16%N.

  (**                 edition 2's A_A16_stmt, its body word for word *)
  Theorem A_A16_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 16%N.
  Proof.
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK16| exact BKK16].
    exact (ArmStmtAS.arm_stmtAxTS_of RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 16%N
             setdict_AxT).
  Qed.

                                           
  Theorem A_A16_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A16.A_A16_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A16.A_A16_stmt. exact A_A16_body. Qed.
End SetDict16A.
