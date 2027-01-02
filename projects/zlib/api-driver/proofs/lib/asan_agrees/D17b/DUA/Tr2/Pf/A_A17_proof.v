(*                      (            ;    ,     ;        RA-1, RA-2): THE PROOF OF ROW A_A17 (ASan arm 17, dsl.c
   OP_INF_GETDICT, inlined in target_run of the r2 ASan pin         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A17_proof.
   Statement:                 EDITION 2 (placed in       as                       ): Theorem A_A17_proof :
   Seg.A_A17.A_A17_stmt closes the row (Section A17Inst at the end).
   Route (                 ): the 11-15         D17b/DUA/Sp/A17_getdictA.v (replay-free), through           's relabel
   edition e12, then the counted edits of                                      , then the hand edits it lists.
   r2 changes:
   (a) the machine walk is MY placed                            (        ): the 11-15 A17_segA names it carries
       (A_GI_ENTRY / _RET_WI / _RET_GET / _RET_KEEP, A_FMT_inf_getdictA, A_W_dictIA, giA_s1 .. giA_t98, giA_t94);
   (b) arm 7's helper lemmas (cs8_7, cs8192_7, cs16384_7, CB2_merge7, munch_w1, slice_any7, gd_endR7) come from the
       placed r2 port                             (         ), a re-point (   ), not a second copy;
   (c) the note line (getdict_line, _len, _bytes) and mod64_mod32_gd are local copies of the 11-15 D17b/DU/Sp/U_getdict
       lemmas under their own names (   ; U_getdict is not in      , neither is a Tr2 twin; image-free), as the placed
       U_A17_proof and A_A07_proof copy theirs (the digit lengths are the placed A_copyTA's);
   (d)            l.377 (the stack room of S1R) is written (131072 - 704) = ARM_STACK_A - 704 (          's tip).
   (e) r2 frame and registers (my placed walk's header; ArmStmtA.aflo_cells / arm_regsA): &dlen = FB + 240 sits in the
       frame slot 216(s1) = aflo_cells' word 27 (11-15: 200, word 25); the slot 464(s1) = word 58 holds sc_dict's auipc
       base AddrA.p_target_run__524 (11-15: 440, word 55, __518); the sc_dict cell is rw_cells (the walk's giA_s2b / s5 /
       s6 take it so); V in s10, the arm's result in s8 (11-15: s11, s6); arm_regsA fixes s6 .. s11, so arm_stmtA has no
       s6 / s10 binders and arm_clampQA / arm_clampQ_closeA no s10 argument (as          's A_A07_proof); the clamp
       entry is the shared tail's target_run + 0x5660; the report path keeps s4 (the op index) in s5.
   The 11-15 header follows. *)
(* r0 (      ,                 ,           ; the ASan ORIGINAL image, the tops of arms 17 and 16). UNREAD.
   A trial text of my tree F/trial/tm2/tree over THE CONTRACT SET r4 (ArmStmtA         , A_tr_closeA          and the
   site texts of       's rows note e8df6630). Nothing here is called proved.

   Orig/DUA/Sp/A17_getdictA.v: THE TOP OF ARM 17 [inf_getdict] OF THE ORIGINAL ASan IMAGE (dsl.c OP_INF_GETDICT, INLINED
   in target_run): the contract's arm_stmtA 17, WORD FOR WORD, for the model ZArmsGen.op_inf_getdict; arm_stmtAx 17 and
   arm_stmtAxT 17 follow by the contract's own lifts. It restates the patched DUA/Sp/A17_getdictA.getdict17_A (      ,
             ) for the inlined arm.

   HOW IT WAS MADE:       's top of arm 7 [def_getdict] of this image (Orig/DUA/Sp/A_A07_proof.v r2 f9058397, built)
   is the deflate twin of this arm; the patched arm 17 top is the patched arm 7 top with one delta (deflate -> inflate:
   281 lines in, 327 out). This text is       's arm 7 top with THAT delta applied by hand, over       's segments
   Orig/DUA/Sp/A_A17_walk.v r3 d7e81e51 (giA_s1 .. giA_t98, giA_t94) in place of A7_segA's:
   - want_inf (A_wisiteS, WSITE; one more premise than want_def's: the out slot is a word; no free traces; mfA 1);
   - the arm's one local dlen is ac_fr F + 240 (arm 7: + 160), its shadow byte shadow + 30 (arm 7: + 20), its address
     in the frame word 200(s1) = aflo_cells' word 25 (arm 7: 96(s1), word 12); in       's A_inllwA the split is at
     (208, 4, 26) (arm 7: (128, 4, 16)); the arm reads the frame word 200 TWICE (giA_s2a and giA_s2b);
   - inflateGetDictionary(s, sc_dict, &dlen) (Orig/DUA/Zi/A_igdwStmt, IGD) at ZiRepA.srep_infA, with its CAR premise
     from the slot's carrier (LibRepA.zt_slot_okA through ZtInvU.ztinv; LibRepA.cars_car);
   - NO patch-13 test in the model (op_inf_getdict has none), so arm 7's dead-branch step (ZdNoGuardU) is gone;
   - the note line is Orig/DU/Sp/getdict_line (render: DU/Sp/U_zlines.zline_inf_getdict).
   THE PATH: the split of arm_actA (      's A_tr_closeA.implMDA_bindDA) with the walk's post A_tr_closeA.arm_clampQA;
     giA_s1, want_inf(V, NULL) at sp = s1 with target_run's own frame; giA_s2a (dlen's scope starts: its shadow byte
     := 4, dlen := 0): NULL -> the clamp entry with s6 = 2 (SKIP); giA_s2b, inflateGetDictionary, the invariant closed
     over the call's whole write set at once (A_minvA.minvc_close_armLA); giA_s3, the note; giA_s5: rc <> 0 -> s6 = 1;
     rc = 0 -> dsl_report "  dict", giA_s6, keep(V, K_RAW, sc_dict, n); giA_t94 / giA_t98 (dlen's scope ends: its
     shadow byte := f8), the clamp entry target_run + 0x58e8; then       's close A_tr_closeA.arm_clampQ_closeA.

   SECTION HYPOTHESES: arm 7's with the inflate ones in place of the deflate ones: Z17, LR_FRAMEc, LR_VM, GS_ACI,
   ACI_FILE, ACI_BUF, WSITE (want_inf), NOTE, REPORT, KEEP, IGD, SREP_IA, HEAPFK. No local statement.

   CITED FROM       's TOP OF ARM 7 (            's answer of        through             's block 2011):
   "Require A7_getdictA", TO BE RE-POINTED TO A38_kitA: cs8_7, cs8192_7, cs16384_7, CB2_merge7, munch_w1, slice_any7,
   gd_endR7. Two more of arm 7's helpers are cited from       's ATopKitA r4 under their kit names: amem_of_ablkTA,
   C8_detTA. Arm 17's own (the inflate / + 240 forms of arm 7's): blk_ivls_below17, getdict_err_nil17, afk_join17,
   gi_shmap17, gi_slots17, dlen_slice17, gi_slot17, gi_rngs17.
   THE FRAME-TOP CONJUNCT is used in its weak form only (TOPW; two places marked "USES THE FRAME-TOP CONJUNCT": the
   lemma gi_rngs17 needs `ac_s1 F + 448 <= al_top` for the frame words 200(s1) and 440(s1) in fpA's stack footprint).
   WHAT THE CALLS OWE OVER THE SET (the rows note's section 4, "CALLERS OWE"):
   - (ii) THE OUT-SLOT FORM, ONE MORE BULLET: WSITE (A_wisiteS.want_inf_siteA_stmt): `sp + Z.of_nat (cells_size flo) + 8
     <= ac_sp F - 32`, closed from FLO (= 568) and ESPn by `clear - FLO ESPn; lia`;
   - (i) ONE MORE BULLET after the frame's equation: KEEP (A_ksiteS.keep_siteA_stmt): `sp <= ac_sp F - 32`, by
     `clear - ESPn; lia` (sp = ac_s1 F = ac_sp F - 704);
   - (iii) STRONGER BY 32, NO NEW BULLET: NOTE (A_nsiteS.note_siteA_stmt), REPORT (A_rsiteS.report_siteA_stmt);
   - IGD is the library call's statement, not a site.
   The body passed a draft-check over the old contract at a scratch name (edition c2         , tag s2d2); against it this
   text differs in: this header, FLO and the one new bullet at WSITE, the one new bullet at KEEP, and comments. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS A_hsiteA A_zallocA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_nsiteS A_rsiteS A_rsiteA A_ksiteS A_ksiteA A_wisiteS LibRepAP ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpPres AFpZoneA A_tr_tailA A_tr_closeA A_inllwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA.   (*       's r4: mf_of_mfA, amem_of_ablkTA, C8_detTA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA.   (*       's: ztinv_slotA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A17_walk.   (*           (a): the placed walk *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A07_proof.   (*           (b): arm 7's helpers, the placed r2 port *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_irwStmt A_igdwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
(*           (c): the 11-15 D17b.DU.Sp.U_getdict's note-line lemmas are local copies below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlines.          (* the line's render, image-free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A17.   (*            the row's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS ZtRepA.   (* the RA-1 instance and the lift *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (* RA-2's LAWS bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
(* the two zlength definitions in scope (Prelim's, the model's ZIface's), both unfolded for lia *)
Ltac zl7 := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

(**           (c),      the 11-15 D17b/DU/Sp/U_getdict note line and its facts, local copies under their own names
    (image-free; the digit lengths are the placed A_copyTA's udecZ_lengthCT / sdecZ_lengthCT) *)
Definition getdict_line (rc n : Z) : list Z :=
  DslBytes.s "inf_getdict rc="%string ++ sdecZ rc ++ DslBytes.s " n="%string ++ udecZ n ++ DslZlib.nl.
Lemma getdict_line_len : forall r n, 1 <= zlength (getdict_line r n) <= 239.
Proof.
  intros r n. unfold getdict_line, zlength, DslZlib.nl.
  pose proof (A_copyTA.sdecZ_lengthCT r) as L1. pose proof (A_copyTA.udecZ_lengthCT n) as L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma getdict_line_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (getdict_line r n).
Proof.
  intros r n. unfold getdict_line, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma mod64_mod32_gd : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** a hypothesis hidden from lia (its disjunctions multiply lia's cases in a large context); unfolded where used *)
Definition box7 (P : Prop) : Prop := P.
Ltac box7 H := let T := type of H in change (box7 T) in H.

Section Help17.
  Context {rc : runConstT}.

  (** the stream's block intervals end below [lo] when every mapped block does (arm 7's blk_ivls_below7, at
      A_irwStmt.blk_ivlsIA; the patched blk_ivls_below17) *)
  Lemma blk_ivls_below17 : forall (L : N -> option ablk3) ids lo, (forall b blk, L b = Some blk -> snd (fst blk) + snd blk <= lo) ->
    Forall (fun iv : Z * Z => snd iv <= lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA L ids).
  Proof.
    intros L ids lo H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.blk_ivlsIA.
    induction ids as [|b ids IH]; cbn [flat_map]; [constructor|].
    destruct (L b) as [blk|] eqn:E; cbn [app]; [constructor; [cbn; exact (H b blk E)| exact IH]| exact IH].
  Qed.

  (** the model's error branch returns no dictionary (the patched getdict_err_nil17) *)
  Lemma getdict_err_nil17 : forall st rcv dd, InflateApi2.inflateGetDictionary_m st = (rcv, dd) -> rcv <> Z_OK -> dd = [].
  Proof.
    intros st rcv dd E NE. unfold InflateApi2.inflateGetDictionary_m in E.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate.inflateStateCheck st); [inversion E; reflexivity|].
    destruct (is_whave st =? 0); inversion E; subst; exfalso; apply NE; reflexivity.
  Qed.

  (** dlen and its shadow byte joined back into the contract's afkA:       's A_inllwA.afk_joinA at (208, 4, 26),
      the addresses in the arm's own form (arm 7's afk_join7 at (128, 4, 16)) *)
  Lemma afk_join17 : forall (F : actxA) (m : mem) (w : word),
    A_inllwA.loc_restA (ac_fr F) 208 4 26 m -> rw_cells psegs m (ac_fr F + 240) [C4 w] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 (-8))] -> afkA F m.
  Proof.
    intros F m w R DL S30.
    apply (A_inllwA.afk_joinA F m 208 4 26 (-8) [C4 w]);
      [ unfold A_FK_LOCSZ; lia | reflexivity | reflexivity | exact R
      | replace (ac_fr F + A_FK_LOC + Z.of_nat 208) with (ac_fr F + 240) by (unfold A_FK_LOC; lia); exact DL
      | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 26) with (shadow_of (ac_fr F) + 30) by lia; exact S30 ].
  Qed.

  (** the shadow bytes of dlen's 64-byte window are mapped: they are locals' shadow cells (arm 7's gd_shmap7; the
      window of FB + 240 starts at FB + 192 or FB + 224, so its shadow lies in [shadow + 24, shadow + 36)) *)
  Lemma gi_shmap17 : forall FB (m : mem) (b : byte), AddrA.img_hi <= shadow_of FB + 4 ->
    A_inllwA.loc_restA FB 208 4 26 m -> rw_cells psegs m (shadow_of FB + 30) [C1 b] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 24) 12.
  Proof.
    intros FB m b HI (_ & _ & SA & SB) S30 x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ SA HI) as M1.
    pose proof (A_zallocA.cells_mapped m _ _ S30 ltac:(lia)) as M2.
    pose proof (A_zallocA.cells_mapped m _ _ SB ltac:(lia)) as M3.
    change (Z.of_nat (cells_size (firstn 26 fkloc_shcells))) with 26 in M1.
    change (Z.of_nat (cells_size [C1 b])) with 1 in M2.
    change (Z.of_nat (cells_size (skipn 27 fkloc_shcells))) with 29 in M3.
    destruct (Z.lt_ge_cases (bv_unsigned x) (shadow_of FB + 30)) as [L|G]; [apply M1; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 30)) as [E|NE]; [apply M2; lia| apply M3; lia].
  Qed.

  (** the two frame words the arm reads. r2: 216 = &dlen, 464 = the auipc base of sc_dict (AddrA.p_target_run__524)
      (ArmStmtA.aflo_cells, words 27, 58; 11-15: slots 200, 440, words 25, 55) *)
  Lemma gi_slots17 : forall (m : mem) S1 FB T X (w : word) fhi,
    rw_cells psegs m S1 (aflo_cells FB T X ++ C8 w :: fhi) ->
    rw_cells psegs m (S1 + 216) [C8 (wz (FB + 240))] /\ rw_cells psegs m (S1 + 464) [C8 (wz AddrA.p_target_run__524)].
  Proof.
    intros m S1 FB T X w fhi H.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m S1
                                (aflo_cells FB T X) (C8 w :: fhi)) H)) as H0.
    split.
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 27 H0)).
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 58 H0)).
  Qed.

  (** dlen (FB + 240, 4 bytes) as inflateGetDictionary's length slice: its shadow byte 4 (giA_s2a unpoisoned it), the
      shadow of its 64-byte window mapped, its footprint (arm 7's dlen_slice7 at + 240; the patched dlen_slice17; the
      original's fake frame is 32-aligned, not 64-aligned, so the window is stated by its floor) *)
  Lemma dlen_slice17 : forall RNG (m : mem) FB,
    FB mod 32 = 0 -> amem_rng FB 512 ->
    u8ro psegs m (shadow_of FB + 30) [Z_to_bv 8 4] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 24) 12 ->
    rngF RNG (FB + 240) 4 -> rngF RNG (shadow_of FB) 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA RNG m (FB + 240) 4.
  Proof.
    intros RNG m FB F32 AMB U30 MAP RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA.
    intros P n H1 H2 H3.
    assert (F47 : 0 <= FB /\ FB + 512 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
    assert (SP : shadow_of P = shadow_of FB + 30) by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 4. split.
      + unfold shz_last_ok. right. split; [lia|]. clear - H1 H2 H3 F32. Z.div_mod_to_equations. lia.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U30.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
      assert (RB : exists R, R = 64 * ((FB + 240) / 64)) by (eexists; reflexivity).
      destruct RB as (R & RE).
      assert (RB : FB + 192 <= R <= FB + 240 /\ R mod 64 = 0) by (subst R; clear - F32 F47; Z.div_mod_to_equations; lia).
      clear RE.
      exists R, (R + 64).
      split; [exact (proj2 RB)|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold shw. replace (R + 64 - R) with 64 by lia.
      assert (NS : Z.of_nat (nshz R 64) = 8).
      { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
      rewrite NS.
      assert (SR : shadow_of FB + 24 <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 36)
        by (rewrite !shadow_of_div; clear - RB F32 F47; Z.div_mod_to_equations; lia).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      assert (SFR : 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2 ^ 60)
        by (rewrite shadow_of_div; unfold SHB; clear - F47; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|].
      intros i Hi. unfold wview. destruct (m (Mem.wa (shadow_of R + i))) eqn:E; [discriminate|].
      exfalso. refine (MAP (Mem.wa (shadow_of R + i)) _ E).
      rewrite Mem.wa_unsigned; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RD| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47; Z.div_mod_to_equations; lia.
  Qed.
End Help17.

Section Arm17A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).

  (** the arm-family equation (the patched Z17), at the ASan allocator and stdout: the same model *)
  Hypothesis Z17 : zstepD 17%N = ZArmsGen.op_inf_getdict (amallocD RESV) afreeD psa_so set_so_psa.
  (** the laws A_minvA's closes and       's close read *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites, at the Orig twins of their statements: want_inf, the note, the report, keep *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB hp AI glob_shzA.
  (** inflateGetDictionary's whole call; the library's inflate streams are ZiRepA's *)
  Hypothesis IGD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.inflateGetDictionary_stmtA.
  Hypothesis SREP_IA : forall m L HA pv z st,
    srep_infA m L HA pv z st <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st.
  (** an allocator law (the patched top's, word for word; arm 7's): a live heap block lies apart from the fake region.
      The note's write set names the whole fake region, so without it the dictionary's bytes in sc_dict would not survive
      the note before dsl_report and keep *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** the slot's stream: its z_stream block in the payload arena, its representation as ZiRepA's, and its carrier
      (the slot agrees with the table: ZtInvU.ztinv, LibRepA.zt_slot_okA; the patched top read it in the proof) *)
  Lemma gi_slot17 : forall (m : mem) (d : DS) ps LA LBL slot hnv z ist pv,
    LIB m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} -> nthN slot ps 0 = pv ->
    exists HA zb, In zb (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr zb + 16 /\ 16 + 112 <= ab3_size zb
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepA.srep_infA m (bmapA (d_blocks d) LBL) HA pv z ist
                  /\ InflateCarDef.CAR ist.
  Proof.
    intros m d ps LA LBL slot hnv z ist pv LR SLT NTH PWS.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & _ & _ & _ & _ & H16 & _ & _ & ZI & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & _ & (zb & INzb & EPV & ZSZ) & SRC).
    pose proof (A_copyTA.ztinv_slotA d (N.to_nat slot) ZI ltac:(rewrite H16; lia)) as OK.
    rewrite <- nthN_nth, NTH in OK. unfold zt_slot_okA in OK. cbn [h_p] in OK. destruct OK as (_ & CARs).
    exists HA, zb. split; [exact INzb|]. split; [exact EPV|]. split; [exact ZSZ|].
    split; [exact (proj1 (SREP_IA _ _ _ _ _ _) SRC)| exact (LibRepA.cars_car _ CARs)].
  Qed.

  (** the footprint facts the arm's segments ask, at any footprint with fpA *)
  Lemma gi_rngs17 : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    rngF RNG (ac_fr F + 240) 4 /\ rngF RNG (shadow_of (ac_fr F) + 30) 1
    /\ rngF RNG (ac_s1 F + 216) 8 /\ rngF RNG (ac_s1 F + 464) 8
    /\ rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rngF RNG (shadow_of (ac_fr F)) 64.
  Proof.
    intros F RNG AOK ESP FP. unfold A_TRF_SIZE in ESP.
    (* USES THE FRAME-TOP CONJUNCT, IN ITS WEAK FORM ONLY: fpA's stack footprint is [ac_lo F, al_top (ac_L F)), so the
       two frame words 216(s1) and 464(s1) (r2; 11-15: 200, 440) are in it by `ac_s1 F + 472 <= al_top`. The conjunct (actx_okA's 8th:
       `ac_sp F - 32 <= al_top` at ArmStmtA r4) is named TOPW here and TOP is CLEARED: no line below uses more. *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    assert (TOPW : ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) by (clear - TOP; lia).
    clear TOP.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    unfold ARM_STACK_A in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [exact FIMG|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia].
  Qed.

  (** THE STATEMENT: the contract's arm_stmtA at k = 17, word for word (the patched top's name) *)
  Theorem getdict17_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 17%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 17%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 17%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    (* THE FRAME-TOP CONJUNCT of actx_okA (its 8th: `ac_sp F - 32 <= al_top (ac_L F)` at ArmStmtA r4) is named TOPW
       here and TOP is CLEARED: no line
       of this proof can use more than `ac_sp F - 32 <= al_top`, by name or through lia. No other conjunct of actx_okA
       names al_top. (The sites take actx_siteA F whole: their own statements.) *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    assert (TOPW : ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) by (clear - TOP; lia).
    clear TOP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ---- where target_run's fake frame, its locals and their shadow lie ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (AMB : amem_rng (ac_fr F) 512) by (apply (ATopKitA.amem_of_ablkTA _ _ FKF); lia).
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FWIN AL; lia).
    assert (FSH : ac_fr F + 480 <= shadow_of (ac_fr F) + 4 \/ shadow_of (ac_fr F) + 60 <= ac_fr F + 32)
      by (rewrite SHE; clear - FWIN AH; Z.div_mod_to_equations; lia).
    assert (SHR : (ShadowA.shadow_of AddrA.img_hi) <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= 17594333495296
                  /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SHE; let v := eval vm_compute in (ShadowA.shadow_of AddrA.img_hi) in
          change (ShadowA.shadow_of AddrA.img_hi) with v; clear - FBL AL AH ALO; Z.div_mod_to_equations; lia).
    (* r2 (as A_A07_proof): the relabel's ShadowA.shadow_of AddrA.img_hi, by its value for lia *)
    let v := eval vm_compute in (ShadowA.shadow_of AddrA.img_hi) in change (ShadowA.shadow_of AddrA.img_hi) with v in SHR.
    assert (S1R : ac_lo F + (131072 - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A in ALS; clear - ALO ALS AAB AB47 ESPn AL; lia).
    box7 FWIN.
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 17%N d) with (zstepD 17%N d).
    rewrite Z17. unfold ZArmsGen.op_inf_getdict.
    (* ---- target_run's frame, split at the out slot (the form the sites take) ---- *)
    unfold aframeA, aframe_cells in AF.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (unfold flo; rewrite aflo_cells_size; reflexivity).
    (* ---- the arms' locals, split at dlen and its shadow byte ---- *)
    destruct (A_inllwA.afk_splitA F m 208 4 26 (-8) ltac:(unfold A_FK_LOCSZ; lia) eq_refl AK)
      as (REST0 & (j4 & DL0) & SH0).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 208) with (ac_fr F + 240) in DL0 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 26) with (shadow_of (ac_fr F) + 30) in SH0 by lia.
    (* the two stores of giA_s2a and the one of giA_t98 as local-write pieces (A_inllwA.lw_piecesA), and as pieces
       the rest of the locals rides (A_inllwA.loc_rest_lwA) *)
    assert (FW7 : A_inllwA.lw_piecesA F
                    [(Z.shiftr (ac_fr F) 3 + SHB + 30, Z.shiftr (ac_fr F) 3 + SHB + 31); (ac_fr F + 240, ac_fr F + 244)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia|].
      apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
    assert (FW1 : A_inllwA.lw_piecesA F [(Z.shiftr (ac_fr F) 3 + SHB + 30, Z.shiftr (ac_fr F) 3 + SHB + 31)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia| apply Forall_nil]. }
    assert (LW7 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 208 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (208 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 26 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 26))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(Z.shiftr (ac_fr F) 3 + SHB + 30, Z.shiftr (ac_fr F) 3 + SHB + 31); (ac_fr F + 240, ac_fr F + 244)]).
    { change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    assert (LW1 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 208 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (208 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 26 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 26))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(Z.shiftr (ac_fr F) 3 + SHB + 30, Z.shiftr (ac_fr F) 3 + SHB + 31)]).
    { change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    (* ==== giA_s1: a0 = V ; a1 = NULL ; jal want_inf ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 17%N) with A_A17_walk.A_GI_ENTRY.
    eapply (A_A17_walk.giA_s1 FR fc (ac_s1 F) (V_A F) (ac_fr F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== w <- want_inf (WSITE, hn = 0): no free-trace premise (want_def's), one more: the out slot is a word ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    (* SITE CALL (A_wisiteS, the out-slot form, CALLERS OWE (ii)): ONE MORE BULLET after the frame's equation:
       `sp + Z.of_nat (cells_size flo) + 8 <= ac_sp F - 32` (the out slot at s1 + 568 lies below the frame's last 32 bytes) *)
    { eapply (WSITE F RNG d s m c LA LBL errv 0 (ac_s1 F) flo fhi hv);
        [ exact AOKs | exact FP | exact MO0 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | exact PLP | exact ROOM | exact ARS | exact AF
        | rewrite (FSZw hv); lia
        | clear - FLO ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wisiteS.WI_STACK_A, KILL_STACK_A; lia
        | left; reflexivity
        | unfold flo; rewrite aflo_cells_size; reflexivity
        | unfold A_A17_walk.A_GI_RET_WI; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wisiteS.wiA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR23 & DI1 & MF1 & WV23 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (gi_rngs17 F RNG1 AOK ESP FP1) as (RDL1 & RSH1 & RS216_1 & RS464_1 & RIMG1 & RFS1).
    (* ---- the locals at m3: the want_inf site keeps the callers' frames, target_run's fake frame among them ---- *)
    assert (KX03 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m3 (Mem.wa a) = m (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m m3 a AOKs PR23 Ha)).
    assert (REST3 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m3) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 208 4 26 m m3 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST0); intros a Ha; apply KX03; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
    assert (DL3 : rw_cells psegs m3 (ac_fr F + 240) [CB 4 j4]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact DL0|]. intros a Ha. apply KX03. left. cbn in Ha. lia. }
    assert (SH3 : rw_cells psegs m3 (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 (-8))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH0|]. intros a Ha. apply KX03. right. cbn in Ha. lia. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & _ & _ & _ & SCR3 & HP3 & LR3 & _ & SO3 & _ & _ & _ & _ & _ & _ & _ & MI3 & STK3 & _).
    fold (LBa F LA3 LBL3) in HP3.
    (* ---- the model: t <- zget ---- *)
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    destruct w as [[[[slot hnv] z] ist]|].
    2: { (* ======== no stream: SKIP ======== *)
      destruct WR as (-> & HV0). specialize (HV0 eq_refl). subst hv'.
      destruct (gi_slots17 m3 _ _ _ _ _ _ FRC3) as (C216 & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A17_walk.giA_s2a FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m3 0 (Z_to_bv 8 (-8)) j4);
        [ lia | exact AMB | lia | lia | exact MI3 | exact SH3 | exact DL3 | exact C216
        | left; fold (shadow_of (ac_fr F)); lia
        | exact RSH1 | exact RDL1 | exact RS216_1 | | intros m' X0; exfalso; apply X0; reflexivity ].
      intros m4 _ MU34 WM34 MI4 SH4 DL4.
      eapply (A_A17_walk.giA_t98 FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 (Z_to_bv 8 4));
        [ exact AMB | exact MI4 | exact SH4 | exact RSH1 | ].
      intros m5 MU45 WM45 MI5 SH5.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH5.
      assert (MU35 : munch [(Z.shiftr (ac_fr F) 3 + SHB + 30, Z.shiftr (ac_fr F) 3 + SHB + 31); (ac_fr F + 240, ac_fr F + 244)] m3 m5).
      { eapply munch_trans; [exact MU34|]. exact (A_A07_proof.munch_w1 m4 m5 _ _ MU45). }
      pose proof (wmono_trans psegs _ _ _ WM34 WM45) as WM35.
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG1 d1 s1' m3 m5 c1 LA3 LBL3 errv3 _ AOKs MO3 MU35 WM35 MI5 FW7) as [MC5 PR35].
      assert (FRC5 : rw_cells psegs m5 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply rw_cells_transport; [exact FRC3| exact MU35| exact WM35|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW7); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; lia. }
      assert (REST5 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m5)
        by exact (A_inllwA.loc_rest_lwA F 208 4 26 m3 m5 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU35 LW7 REST3).
      assert (DL5 : rw_cells psegs m5 (ac_fr F + 240) [C4 (wz 0)]).
      { eapply rw_cells_transport; [exact DL4| exact MU45| exact WM45|]. cbn [disjoint_from cells_size csize].
        fold (shadow_of (ac_fr F)). clear - FSH. split; [lia| exact I]. }
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 17%N DSL_SKIP d d1 s1' T X hv sn st h2 fsv m m5);
        [unfold DSL_SKIP; lia|].
      eapply A_A07_proof.gd_endR7 with (n := 1);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC5 | exact FRC5
        | exact (afk_join17 F m5 _ REST5 DL5 SH5)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR23| exact WVA]| exact PR35]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the sc_dict test (the scratch layer has it); the model has no other test ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HV). cbn [Z.eqb] in HV. subst hv'.
    pose proof SCR3 as (T1 & T2 & T3 & T4 & _). rewrite T3. cbn [negb]. cbv beta iota.
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD. cbv beta iota.
    (* ==== giA_s2a: dlen's scope starts ==== *)
    destruct (gi_slots17 m3 _ _ _ _ _ _ FRC3) as (C216 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A17_walk.giA_s2a FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m3 pv (Z_to_bv 8 (-8)) j4);
      [ lia | exact AMB | lia | lia | exact MI3 | exact SH3 | exact DL3 | exact C216
      | left; fold (shadow_of (ac_fr F)); lia
      | exact RSH1 | exact RDL1 | exact RS216_1 | intros m' X0; exfalso; lia | ].
    intros m4 PNZ MU34 WM34 MI4 SH4 DL4.
    change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH4.
    destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG1 d1 s1' m3 m4 c1 LA3 LBL3 errv3 _ AOKs MO3 MU34 WM34 MI4 FW7) as [MC4 PR34].
    assert (FRC4 : rw_cells psegs m4 (ac_s1 F) (flo ++ C8 hv :: fhi)).
    { eapply rw_cells_transport; [exact FRC3| exact MU34| exact WM34|]. rewrite FSZw.
      apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW7); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; lia. }
    assert (REST4 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m4)
      by exact (A_inllwA.loc_rest_lwA F 208 4 26 m3 m4 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU34 LW7 REST3).
    box7 FSH.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m4 c1) MC4) as (LA4 & LBL4 & errv4 & MO4).
    pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4 & SPC4
                       & MI4' & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GS4 & VH4 & PEN4).
    fold (LBa F LA4 LBL4) in HP4. clear MI4'.
    pose proof SCR4 as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCI & SCO & SCD & SCW
                        & J1 & J2 & J3).
    (* every heap block of the invariant at m4: apart from target_run's fake frame, and app memory *)
    assert (BF : forall b, In b (ac_lb F ++ LA4 ++ LBL4) ->
                 (ab3_addr b + ab3_size b <= ac_fr F
                  \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b)
                 /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                     \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LA4 LBL4 m4 _ HP4 Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in R1, R2, R3 |- *. cbn in D, R1, R2, R3 |- *. clear - D R1. split; [lia| exact R1]. }
    assert (IN3 : In (p3, A3, 32784) LA4) by (rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    assert (IN1 : In (p1, A1, 8208) LA4) by (rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (IN2 : In (p2, A2, 16400) LA4) by (rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; exact IN3).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; exact IN1).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    destruct (BF _ IN3L) as (D3F & B3K). destruct (BF _ IN1L) as (D1F & B1K). destruct (BF _ IN2L) as (D2F & B2K).
    unfold ab3_addr, ab3_size in D3F, B3K, D1F, B1K, D2F, B2K. cbn [fst snd] in D3F, B3K, D1F, B1K, D2F, B2K.
    assert (B3L : AddrA.img_hi <= A3 /\ A3 + 32784 <= ATOP) by (clear - B3K AL; lia).
    assert (B1L : AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP) by (clear - B1K AL; lia).
    assert (B2L : AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP) by (clear - B2K AL; lia).
    box7 D3F. box7 B3K. box7 D1F. box7 B1K. box7 D2F. box7 B2K.
    pose proof (In_LBa_l F LA4 LBL4 _ IN3L) as IN3B. pose proof (In_LBa_l F LA4 LBL4 _ IN1L) as IN1B.
    pose proof (In_LBa_l F LA4 LBL4 _ IN2L) as IN2B.
    unfold to_ablock in IN3B, IN1B, IN2B. cbn [fst snd] in IN3B, IN1B, IN2B.
    (* the slot's stream at m4: its z_stream block in the arena, its representation *)
    destruct (gi_slot17 m4 d1 (pws c1) LA4 LBL4 slot hnv z ist pv LR4 SLT NTH1 PWS1) as (HA & zb & INzb & EPV & ZSZ & SRZ & CAR4).
    set (L4 := bmapA (d_blocks d1) LBL4) in *.
    assert (INzbL : In zb (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left. pose proof (LibRepAP.pay_arenaA_sub LA4 zb INzb) as X0.
      rewrite (lib_scr_tailA LA4). apply in_or_app. left. exact X0. }
    destruct (BF _ INzbL) as (DZF & ZBK).
    pose proof (In_LBa_l F LA4 LBL4 zb INzbL) as INzbB.
    destruct zb as [[zp zA] zn].
    unfold ab3_addr, ab3_size in EPV, ZSZ, DZF, ZBK. cbn [fst snd] in EPV, ZSZ, DZF, ZBK.
    unfold to_ablock in INzbB. cbn [fst snd] in INzbB.
    assert (ZBL : AddrA.img_hi <= zA /\ zA + zn <= ATOP) by (clear - ZBK AL; lia).
    box7 DZF. box7 ZBK.
    (* the blocks: the stream's are live heap blocks of LBL4; sc_dict's and the z_stream's are apart from them and from
       each other; target_run's fake frame is apart from all of them *)
    assert (LBK4 : forall b blk, L4 b = Some blk -> In blk LBL4) by (intros b blk H; exact (LibRepAP.bmapA_In _ _ _ _ H)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP4) as ND4.
    assert (NE3Z : HBa zp zA zn <> HBa p3 A3 32784).
    { assert (INz0 : In (zp, zA, zn) LA0).
      { unfold A_hsiteS.pay_arenaA in INzb. rewrite ELA, length_app in INzb. cbn [length] in INzb.
        replace (length LA0 + 4 - 4)%nat with (length LA0) in INzb by lia.
        rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in INzb. exact INzb. }
      pose proof ND4 as ND4'. unfold LBa in ND4'. apply NoDup_app_remove_r in ND4'.
      rewrite ELA in ND4'. rewrite !map_app in ND4'.
      apply (nodup_app_neq (map to_ablock (ac_lb F) ++ map to_ablock LA0)
               (map to_ablock [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ++ map to_ablock LBL4)).
      - rewrite <- !app_assoc in ND4' |- *. exact ND4'.
      - apply in_or_app. right. apply (in_map to_ablock) in INz0. exact INz0.
      - apply in_or_app. left. cbn. right. left. reflexivity. }
    (* a block of the stream (in LBL4) is not sc_dict's (in LA4) *)
    assert (NB3 : forall blk, In blk LBL4 -> to_ablock blk <> to_ablock (p3, A3, 32784)).
    { intros blk Hb E. pose proof ND4 as ND4'. unfold LBa in ND4'. apply NoDup_app_remove_r in ND4'.
      rewrite !map_app in ND4'. rewrite app_assoc in ND4'.
      apply (nodup_app_neq (map to_ablock (ac_lb F) ++ map to_ablock LA4) (map to_ablock LBL4)
               (to_ablock (p3, A3, 32784)) (to_ablock blk) ND4').
      - apply in_or_app. right. apply in_map. exact IN3.
      - apply in_map. exact Hb.
      - symmetry. exact E. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4 INzbB IN3B NE3Z) as DZ3.
    assert (NE13 : HBa p1 A1 8208 <> HBa p3 A3 32784) by (intros E; injection E; lia).
    assert (NE23 : HBa p2 A2 16400 <> HBa p3 A3 32784) by (intros E; injection E; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4 IN1B IN3B NE13) as D13.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4 IN2B IN3B NE23) as D23.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in DZ3, D13, D23.
    box7 DZ3. box7 D13. box7 D23.
    assert (U20 : u8ro psegs m4 (shadow_of (ac_fr F) + 30) [Z_to_bv 8 4]).
    { pose proof SH4 as [[_ B20] _]. cbn [cells_bytes cbytes] in B20. rewrite app_nil_r in B20. exact B20. }
    pose proof (gi_shmap17 (ac_fr F) m4 _ ltac:(lia) REST4 SH4) as MAP4.
    destruct (gi_slots17 m4 _ _ _ _ _ _ FRC4) as (C216_4 & C464).
    (* the free stack for the call: [ac_lo + 4096, s1) *)
    destruct (stk_split psegs m4 (ac_lo F) (ac_s1 F) (ac_sp F) STK4 ltac:(lia)) as [STL4 STH4].
    destruct (stk_split psegs m4 (ac_lo F) (ac_lo F + 4096) (ac_s1 F) STL4 ltac:(lia)) as [STa STL4'].
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & _).
    (* ==== giA_s2b: sc_dict's pointer (nonzero), &dlen read from the frame word 216 once more,
            inflateGetDictionary(s, sc_dict, &dlen) ==== *)
    eapply (A_A17_walk.giA_s2b FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 pv (A3 + 16));
      [ lia | lia | lia | exact C464 | exact C216_4 | exact SCD | exact RS464_1 | exact RS216_1 | exact RIMG1 | ].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (IGD RNG1 m4 L4 HA FR1 fc1) with (lo := ac_lo F + 4096) (dcap := 32768) (jl := wz 0) (junk := j3).
      - exact SRZ.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact MI4|]. split; [exact RT4|]. split; [exact STL4'|]. split; [lia|].
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
        split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
        split.
        + unfold stk_shz0 in *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m4 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZS4]; unfold ARM_STACK_A in *; lia.
        + split; [unfold A_A17_walk.A_GI_RET_GET; rewrite unsigned_lit by (cbn; lia); reflexivity| exact FRM1].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.strm_ivlsIA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        constructor; [right; cbn [fst snd]; lia|].
        eapply Forall_impl; [| apply (blk_ivls_below17 L4 _ (ac_lo F + 4096))]; [intros iv X0; right; exact X0|].
        intros b blk Hb.
        destruct (BF blk ltac:(apply in_or_app; right; apply in_or_app; right; exact (LBK4 b blk Hb))) as (_ & X0).
        unfold ab3_addr, ab3_size in X0. clear - X0 S1R AL. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_fpA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.zi_strm_fpA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact RIMG1|].
        split; [exact FIMGS1|].
        split.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.IGDW_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK; lia. }
        split.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m4 zp zA zn P n HP4 INzbB); lia.
        + intros b blk Hb HL. pose proof (LBK4 b blk HL) as HbL.
          pose proof (In_LBa_l F LA4 LBL4 blk ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL)) as INBk.
          destruct blk as [[bp bA] bn]. unfold to_ablock in INBk. unfold ab3_addr, ab3_size. cbn [fst snd] in INBk |- *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m4 bp bA bn P n HP4 INBk); lia.
      - exact CAR4.
      - exact J3.
      - lia.
      - clear - B3L. lia.
      - exact DL4.
      - clear - B3L. lia.
      - clear - FBL. lia.
      - left. clear - B3L S1R. lia.
      - left. clear - FBL S1R. lia.
      - intros a Ha. split.
        + unfold fp_strmA. clear - Ha DZF DZ3 EPV ZSZ FS. unfold box7 in *. lia.
        + intros (b & blk & Hb & HL & Hr). pose proof (LBK4 b blk HL) as HbL.
          pose proof (NB3 blk HbL) as NB.
          assert (HbA : In blk (ac_lb F ++ LA4 ++ LBL4)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          pose proof (In_LBa_l F LA4 LBL4 blk HbA) as INBk.
          destruct (BF blk HbA) as (DBF & _).
          destruct blk as [[bp bA] bn]. unfold to_ablock in INBk, NB. unfold ab3_addr, ab3_size in Hr, DBF.
          cbn [fst snd] in Hr, DBF, INBk, NB.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4 INBk IN3B NB) as DB3.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in DB3.
          clear - Ha Hr DBF DB3 FS. lia.
      - clear - D3F FS. unfold box7 in *. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_irwStmt.slice_okIA. intros P n H1 H2 H3.
        eapply (A_ksiteA.blk_factsK AI _ _ _ _ m4 p3 A3 32784 P n HP4 IN3B); lia.
      - exact (dlen_slice17 RNG1 m4 (ac_fr F) FR32 AMB U20 MAP4 RDL1 RFS1). }
    cbv beta. intros ms5 PO5. rewrite EGD in PO5. cbv beta iota in PO5.
    destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc5 & m5 & -> & FRM5
                     & RCR & MU45 & WM45 & MI5 & RT5 & ST5 & SZ5 & SREP5 & LP5 & DLEN & DBYTES & junk' & DP5).
    rewrite (unsigned_lit (ac_s1 F)) in MU45, ST5, SZ5 by lia.
    cbn [app] in MU45.
    (* ---- the invariant after the call: ONE close over the call's write set (sc_dict's payload, dlen, the free
            stack), A_minvA r3's second footprint ---- *)
    set (W45 := [(A3 + 16, A3 + 16 + 32768); (ac_fr F + 240, ac_fr F + 240 + 4); (ac_lo F + 4096, ac_s1 F)]) in *.
    assert (DJ45 : forall A n, (A + n <= A3 + 16 \/ A3 + 16 + 32768 <= A) -> (A + n <= ac_fr F + 240 \/ ac_fr F + 244 <= A) ->
                     (A + n <= ac_lo F + 4096 \/ ac_s1 F <= A) -> disjoint_from W45 A n).
    { intros A n H1 H2 H3. subst W45. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (WA45 : warmLA F W45 [(A3 + 16, A3 + 16 + 32768)]).
    { subst W45. apply warmLA_cons_scr; [left; reflexivity|].
      apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_stk; [lia| lia|]. apply warmLA_nil. }
    assert (SI45 : scr_ivsA LA4 [(A3 + 16, A3 + 16 + 32768)]).
    { intros iv [<-|[]]. exists (p3, A3, 32784). split; [| unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia].
      unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia.
      cbn. left; reflexivity. }
    assert (ST5F : stk psegs m5 (ac_lo F) (ac_sp F)).
    { assert (STa' : stk psegs m5 (ac_lo F) (ac_lo F + 4096)).
      { eapply stk_transport_disjoint; [exact STa| exact MU45| exact WM45|]. apply DJ45; clear - B3L FBL S1R; lia. }
      assert (STc' : stk psegs m5 (ac_s1 F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact STH4| exact MU45| exact WM45|]. apply DJ45; clear - B3L FBL S1R ESPn; lia. }
      eapply stk_merge; [eapply stk_merge; [exact STa'| exact ST5| clear - S1R; lia]| exact STc'| clear - S1R ESPn; lia]. }
    assert (SO5 : stdout_file m5 (psa_so s1')).
    { eapply (A_hsiteA.stdout_file_munchA W45 m4 m5); [exact SO4| exact MU45| exact WM45| |];
        apply DJ45; clear - B3L FBL S1R AL; lia. }
    assert (SZ5F : stk_shz0 psegs m5 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in SZS4 |- *. eapply bytes_at_transport; [exact SZS4| exact MU45|].
      rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia). rewrite shadow_of_div.
      apply DJ45; unfold ARM_STACK_A, SHB in *; clear - B3K FWIN AL AH ALO ALS AAB AB47 A32 ESPn; unfold box7 in *;
        Z.div_mod_to_equations; lia. }
    (* the scratch layer at m5: sc_dict's payload is the call's (dd, then junk); sc_in / sc_out untouched *)
    destruct (A_A07_proof.CB2_merge7 m5 (A3 + 16) _ _ _ _ 32768 DP5) as (j3' & J3m).
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (zl7; lia).
      assert (E32 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity). rewrite E32. zl7. lia. }
    assert (SCR5 : scratch_okA m5 d1 LA4).
    { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3'. split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact SCI| exact MU45| exact WM45|]; rewrite A_A07_proof.cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact SCO| exact MU45| exact WM45|]; rewrite A_A07_proof.cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact SCD| exact MU45| exact WM45|]; rewrite A_A07_proof.cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact SCW| exact MU45| exact WM45|]; rewrite A_A07_proof.cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact J1| exact MU45| exact WM45|]; rewrite A_A07_proof.cs8192_7; apply DJ45;
              clear - D13 D1F B1L S1R FS; unfold box7 in *; lia|].
      split; [eapply rw_cells_transport; [exact J2| exact MU45| exact WM45|]; rewrite A_A07_proof.cs16384_7; apply DJ45;
              clear - D23 D2F B2L S1R FS; unfold box7 in *; lia|].
      exact J3m. }
    assert (V5 : VAT psegs m5 (V_A F) c1).
    { unfold VAT in V4 |- *. eapply rw_cells_transport; [exact V4| exact MU45| exact WM45|]. rewrite vcells_size.
      apply DJ45; unfold V_A, A_V_OFF, VSIZE; clear - D3F FS FBL S1R; unfold box7 in *; lia. }
    assert (MC5 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m5 c1).
    { apply (A_minvA.minvc_close_armLA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG1 d1 d1 s1' s1' m4 m5 W45 [(A3 + 16, A3 + 16 + 32768)] c1 c1 LA4 LBL4 errv4 MO4 AOKs MU45 WM45 WA45 SI45);
        [ exact MI5 | exact ST5F | exact SO5 | reflexivity | exact SZ5F | exact SCR5 | exact V5 | exact REL4 | exact WF4
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PR45 : presFA AI F (winArmA F) m4 m5)
      by exact (A_minvA.presF_armLA AI F RNG1 s1' LA4 LBL4 m4 m5 W45 [(A3 + 16, A3 + 16 + 32768)] HP4 AOKs MU45 WM45 WA45 SI45).
    (* ---- the cells after the call ---- *)
    assert (KX45 : forall a, (ac_fr F + 32 <= a < ac_fr F + 240 \/ ac_fr F + 244 <= a < ac_fr F + 480
                              \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> m5 (Mem.wa a) = m4 (Mem.wa a)).
    { intros a Ha. apply MU45. rewrite Mem.wa_unsigned by (clear - Ha FBL SHR AH; lia).
      subst W45. cbn [outside]. clear - Ha D3F B3K FSH FS FBL SHR S1R. unfold box7 in *. repeat split; try exact I; lia. }
    assert (REST5 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m5) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 208 4 26 m4 m5 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST4); intros a Ha; apply KX45; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
    assert (SH5 : rw_cells psegs m5 (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH4|]. intros a Ha. apply KX45. right; right. cbn in Ha. lia. }
    assert (FRC5 : rw_cells psegs m5 (ac_s1 F) (flo ++ C8 hv :: fhi)).
    { eapply rw_cells_transport; [exact FRC4| exact MU45| exact WM45|]. rewrite FSZw.
      apply DJ45; clear - B3L FBL S1R; lia. }
    assert (CD5 : rw_cells psegs m5 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
    { eapply rw_cells_transport; [exact SCD| exact MU45| exact WM45|]. rewrite A_A07_proof.cs8_7. apply DJ45; clear - B3L FBL S1R AL; lia. }
    (* dlen = |dd| on both outcomes (dd = [] on an error) *)
    assert (DL0' : 0 <= zlength dd) by (zl7; lia).
    assert (LP5' : rw_cells psegs m5 (ac_fr F + 240) [C4 (wz (zlength dd))]).
    { revert LP5. match goal with |- context [if ?cnd then _ else _] => destruct cnd eqn:E end; intros LP5; [exact LP5|].
      apply Z.eqb_neq in E. rewrite (getdict_err_nil17 _ _ _ EGD E). exact LP5. }
    pose proof (mf_out_bytes _ _ _ MF1') as OBm.
    assert (OB1 : d_out_bytes d1 + 239 < 2^63)
      by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - OBm RM3; lia).
    (* ==== giA_s3: n = dlen ; s2 = rc ; dsl_note(V, "inf_getdict rc=%d n=%u\n", rc, n) ==== *)
    eapply (A_A17_walk.giA_s3 FR1 fc5 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m5 (zlength dd) (wz rcv));
      [ zl7; lia | exact AMB | exact LP5' | exact RDL1 |].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    (* SITE CALL (A_nsiteS, CALLERS OWE (iii)): no new bullet; the line `sp + 8 * zlength stw <= ac_sp F - 32` (stw = []) is the zlength bullet below *)
    { eapply (NOTE F RNG1 d1 s1' m5 c1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_getdict_rc
                (getdict_line rcv (zlength dd))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u (zlength dd)]
                A_A17_walk.A_FMT_inf_getdictA (ac_s1 F) []);
        [ exact AOKs | exact FP1 | exact MC5 | exact SMF0 | exact SMF3
        | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app];
          refine (conj _ (conj _ I)); cbn [A_nsiteS.arg_staticA];
          [ split; [exact RCR| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
                               apply mod64_mod32_gd]
          | split; [zl7; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
                              rewrite mod64_mod32_gd;
                              apply Z.mod_small; zl7; lia] ]
        | unfold getdict_line, nl;
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines.zline_inf_getdict; [exact RCR| zl7; lia]
        | vm_compute; reflexivity
        | apply getdict_line_len
        | apply getdict_line_bytes
        | exact OB1
        | exact FRM5 ]. }
    cbv beta. intros [uN d6] sN RNG6 ms6 [FPLE6 NP6].
    destruct NP6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6
                     & -> & FRM6 & ED6 & MC6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED6, MC6 |- *. subst d6.
    set (line7 := getdict_line rcv (zlength dd)) in *.
    change (A_nsiteS.vnote_dA true line7 d1) with (vnote_d true line7 d1) in *.
    set (d6 := vnote_d true line7 d1) in *.
    pose proof (getdict_line_len rcv (zlength dd)) as LL7.
    fold line7 in LL7.
    assert (PC1 : d_pc d1 <= d_fe d1)
      by (pose proof (mf_pc _ _ _ MF1') as X1; pose proof (mf_fe _ _ _ MF1') as X2; clear - X1 X2; lia).
    assert (MF6 : mf 2 d d6).
    { replace 2 with (1 + 1) by reflexivity.
      eapply mf_trans; [exact MF1'| exact (vnote_d_mf true line7 d1 ltac:(lia) PC1)| lia| lia]. }
    assert (DI6 : dinv d6) by exact (vnote_d_dinv true line7 d1 ltac:(lia) OB1 DI1).
    assert (FPLE06 : fpk (ac_L F) RNG RNG6)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE6]).
    assert (FP6 : fpA F RNG6)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG6 RNG _ _ m AOKs HP FPLE6 FP1).
    destruct (gi_rngs17 F RNG6 AOK ESP FP6) as (RDL6 & RSH6 & RS216_6 & RS464_6 & RIMG6 & RFS6).
    (* ---- at m6: the locals (the note keeps the callers' frames), target_run's frame (at or above sp) ---- *)
    assert (KX56 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m6 (Mem.wa a) = m5 (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m5 m6 a AOKs PR56 Ha)).
    assert (REST6 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m6) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 208 4 26 m5 m6 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST5); intros a Ha; apply KX56; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
    assert (DL6 : rw_cells psegs m6 (ac_fr F + 240) [C4 (wz (zlength dd))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact LP5'|]. intros a Ha. apply KX56. left. cbn in Ha. lia. }
    assert (SH6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH5|]. intros a Ha. apply KX56. right. cbn in Ha. lia. }
    assert (FRC6 : rw_cells psegs m6 (ac_s1 F) (flo ++ C8 hv :: fhi)).
    { eapply A_hsiteA.rw_cells_agreeA; [exact FRC5|]. intros a Ha. rewrite FSZw in Ha. apply KP56. clear - Ha S1R. lia. }
    destruct (gi_slots17 m6 _ _ _ _ _ _ FRC6) as (_ & C464_6).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG6 d6 sN m6 _) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (_ & _ & _ & _ & SCR6 & HP6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    fold (LBa F LA6 LBL6) in HP6.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP4)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    (* V's place: in target_run's fake frame, apart from sc_dict's block *)
    pose proof (In_LBa_fk F LA4 LBL4 _ INF) as INVF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP4 INVF) as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in VB0, VBB.
    (* what the note's write set leaves alone in the image *)
    assert (NWD : forall A n, AddrA.img_lo <= A -> A + n <= AddrA.img_hi -> 0 <= n ->
                    A + n <= RSTDOUT \/ RSTDOUT + 232 <= A -> A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A ->
                    disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) A n).
    { intros A n H1 H2 H3 H4 H5.
      unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ.
      cbn [disjoint_from]. rewrite !shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, SHB, V_A, A_V_OFF in *.
      clear - H1 H2 H3 H4 H5 FKL1 FKL2 VB0 AL AH ALO ALS S1R. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* r2: rw_cells, the walk's giA_s5 / giA_s6 take the sc_dict cell so *)
    assert (CD6 : rw_cells psegs m6 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
    { eapply rw_cells_transport; [exact CD5| exact MU56| exact WM56|]. apply NWD; cbn; lia. }
    (* ==== giA_s5: rc != 0 -> + 0x12a4 | (rc = 0, n <= 32768) dsl_report(V, "  dict", 0, sc_dict, n) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A17_walk.giA_s5 FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 rcv (zlength dd) (A3 + 16));
      [ exact RCR | zl7; lia | clear - B3L AH; lia | exact AMB | clear - S1R; lia | clear - S1R; lia
      | exact DL6 | exact C464_6 | exact CD6 | exact RDL6 | exact RS464_6 | exact RIMG6 | | ].
    + (* ===== rc != Z_OK: no report, LIBERR; s8 = 1, dlen's scope ends, the clamp entry ===== *)
      intros R1.
      eapply (A_A17_walk.giA_t94 FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 rcv (Z_to_bv 8 4));
        [ exact RCR | exact AMB | exact MI6 | exact SH6 | exact RSH6 | ].
      intros m7 MU67 WM67 MI7 SH7.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH7.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      repeat match goal with |- context [Z.eqb rcv ?k] =>
               replace (Z.eqb rcv k) with false by (symmetry; apply Z.eqb_neq; exact R1) end.
      cbn [andb]. cbv beta iota.
      apply (A_hsiteA.implMDA_run_bind RNG6 _ (fun d0 => (tt, d0))); [intros s0''; reflexivity|]. cbn [fst snd].
      apply A_hsiteA.implMDA_retD'.
      assert (RCK : rc_okZ rcv = 1).
      { unfold rc_okZ. match goal with |- context [Z.eqb rcv ?k] => destruct (Z.eqb rcv k) eqn:ER end; [| reflexivity].
        apply Z.eqb_eq in ER. exfalso. apply R1. exact ER. }
      rewrite RCK.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG6 d6 sN m6 m7 _ LA6 LBL6 errv6 _ AOKs MO6 MU67 WM67 MI7 FW1) as [MC7 PR67].
      assert (FRC7 : rw_cells psegs m7 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply rw_cells_transport; [exact FRC6| exact MU67| exact WM67|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW1); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
      assert (REST7 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m7)
        by exact (A_inllwA.loc_rest_lwA F 208 4 26 m6 m7 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU67 LW1 REST6).
      assert (DL7 : rw_cells psegs m7 (ac_fr F + 240) [C4 (wz (zlength dd))]).
      { eapply rw_cells_transport; [exact DL6| exact MU67| exact WM67|]. cbn [disjoint_from cells_size csize].
        fold (shadow_of (ac_fr F)). clear - FSH. unfold box7 in *. split; [lia| exact I]. }
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG6 17%N 1 d d6 sN T X hv sn st h2 fsv m m7); [lia|].
      eapply A_A07_proof.gd_endR7 with (n := 2);
        [ exact FPLE06 | exact FP6 | exact ESP | exact AOK | exact MC7 | exact FRC7
        | exact (afk_join17 F m7 _ REST7 DL7 SH7)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR23| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [exact PR34|];
          eapply (ASpPres.presFA_trans AI F); [exact PR45|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR56| exact WVA]| exact PR67]
        | exact DI6 | exact MF6 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM6 ].
    + (* ===== rc = Z_OK: report "  dict", keep(V, K_RAW, sc_dict, n) ===== *)
      intros R0. subst rcv. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      replace (zlength dd <=? Z.of_N SC_DICT) with true
        by (symmetry; apply Z.leb_le; change (Z.of_N SC_DICT) with 32768; zl7; lia).
      cbn [andb Z.eqb]. cbv beta iota.
      (* dd's bytes at m6: sc_dict's block is apart from the note's writes (HEAPFK puts it outside the fake region) *)
      pose proof (HEAPFK _ _ _ _ _ _ _ _ HP4 IN3B) as FK3. cbn [fst snd] in FK3.
      box7 FK3.
      assert (DB5 : bytes_at psegs m5 (A3 + 16) (to_bytes dd)).
      { pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m5 (A3 + 16)
                             [CB (length dd) (to_bytes dd)] _) DP5) as [DPa _].
        pose proof DPa as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
      assert (DLe : Z.of_nat (length dd) <= 32768) by (zl7; lia).
      assert (NWB : disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) (A3 + 16) (Z.of_nat (length dd))).
      { unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
        cbn [disjoint_from]. rewrite !shadow_of_div.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, SHB, V_A, A_V_OFF, A_V_SIZE in *.
        clear - FK3 B3K B3L DLe D3F VB0 FKL1 FKL2 AL AH ALO ALS AAB AB47 FS S1R. unfold box7 in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (DB6 : bytes_at psegs m6 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DB5| exact MU56|]. unfold to_bytes; rewrite length_map. exact NWB. }
      (* sc_dict's block in the invariant at m6 (the note re-closed it): the same block, by its pointer cell *)
      pose proof SCR6 as (_ & _ & _ & _ & LA0' & p1' & p2' & p3' & p4' & A1' & A2' & A3' & A4' & j1' & j2' & j3'' & ELA6
                          & SCI6 & SCO6 & SCD6 & _).
      assert (IN36 : In (p3', A3', 32784) LA6) by (rewrite ELA6; apply in_or_app; right; right; left; reflexivity).
      pose proof (blkA_range AI _ _ _ F LA6 LBL6 m6 (p3', A3', 32784) HP6
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact IN36)) as (B3K' & _ & B3T').
      unfold ab3_addr, ab3_size in B3K', B3T'. cbn [fst snd] in B3K', B3T'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B3K'.
      assert (EA3 : A3' = A3).
      { pose proof (ATopKitA.C8_detTA m6 _ _ _ SCD6 (proj1 CD6)) as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - B3L B3K' B3T' AH; lia). clear - E; lia. }
      subst A3'. clear B3K'.
      pose proof (In_LBa_l F LA6 LBL6 (p3', A3, 32784) ltac:(apply in_or_app; right; apply in_or_app; left; exact IN36))
        as IN36B.
      unfold to_ablock in IN36B. cbn [fst snd] in IN36B.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p3' A3 32784 HP6 IN36B)
        as (_ & (_ & _ & _ & A316) & _).
      assert (SA1 : A3 <= A3 + 16) by lia. assert (SA2 : (A3 + 16) mod 8 = 0) by (clear - A316; Z.div_mod_to_equations; lia).
      assert (SA4 : A3 + 16 + zlength dd <= A3 + 32784) by (zl7; lia).
      assert (SA5 : A3 + 16 + 8 <= A3 + 32784) by lia.
      edestruct A_A07_proof.slice_any7 with (m := m6) (P := A3 + 16) (n := zlength dd) as (SZd & Rd & Rds);
        [ exact HP6 | exact IN36B | exact SA1 | exact SA2 | exact DL0' | exact SA4 | exact SA5 | ].
      pose proof (mf_out_bytes _ _ _ MF6) as OB6m.
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - OB6m RM3; lia).
      (* ==== dsl_report(V, "  dict", 0, sc_dict, n) (A_rsiteS, REPORT) ==== *)
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      (* SITE CALL (A_rsiteS.report_siteA_stmt, CALLERS OWE (iii)): no new bullet; the line `sp <= ac_sp F - 32` is closed from ESPn below *)
      { eapply (REPORT F RNG6 d6 sN m6 _ (DslBytes.s "  dict"%string) dd A_A17_walk.A_W_dictIA (A3 + 16) 0 (ac_s1 F) (wz 0));
          [ exact AOKs | exact FP6 | exact MC6 | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
          | clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | vm_compute; reflexivity
          | vm_compute; discriminate
          | lia
          | rewrite unsigned_lit by lia; reflexivity
          | exact DBYTES
          | exact DB6
          | exact SZd
          | clear - B3L; lia
          | zl7; clear - B3L AH DLEN; lia
          | left; zl7; clear - B3L S1R DLEN; lia
          | exact Rd
          | exact Rds
          | exact OB6
          | exact FRM6 ]. }
      cbv beta. intros [uR d7] sR RNG7 ms7 [FPLE7 NP7].
      destruct NP7 as (r0' & r1' & r2' & ra0 & ra1 & ra2 & ra3 & ra4 & ra5 & ra6 & ra7 & r3' & r4' & r5' & r6' & FR7 & fc7 & m7
                       & -> & FRM7 & ED7 & MC7 & PR67 & MU67 & WM67 & KP67).
      cbn [snd] in ED7, MC7 |- *. subst d7.
      set (line8 := report_line (DslBytes.s "  dict"%string) 0 dd) in *.
      change (A_nsiteS.vnote_dA true line8 d6) with (vnote_d true line8 d6) in *.
      set (d7 := vnote_d true line8 d6) in *.
      pose proof (A_rsiteA.rpt_line_length (DslBytes.s "  dict"%string) 0 dd ltac:(vm_compute; discriminate)) as LL8.
      fold line8 in LL8.
      assert (PC6 : d_pc d6 <= d_fe d6)
        by (pose proof (mf_pc _ _ _ MF6) as X1; pose proof (mf_fe _ _ _ MF6) as X2; clear - X1 X2; lia).
      assert (MF7 : mf 3 d d7).
      { replace 3 with (2 + 1) by reflexivity.
        eapply mf_trans; [exact MF6| exact (vnote_d_mf true line8 d6 ltac:(zl7; exact (proj2 LL8)) PC6)| lia| lia]. }
      assert (DI7 : dinv d7) by exact (vnote_d_dinv true line8 d6 ltac:(zl7; exact (proj2 LL8)) OB6 DI6).
      assert (PC7 : d_pc d7 <= d_fe d7)
        by (pose proof (mf_pc _ _ _ MF7) as X1; pose proof (mf_fe _ _ _ MF7) as X2; clear - X1 X2; lia).
      assert (PG7 : d_prog d7 = d_prog d) by exact (mf_prog _ _ _ MF7).
      assert (FPLE07 : fpk (ac_L F) RNG RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE06| exact FPLE7]).
      assert (FP7 : fpA F RNG7)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG6 RNG7 RNG _ _ m AOKs HP FPLE7 FP6).
      destruct (gi_rngs17 F RNG7 AOK ESP FP7) as (RDL7 & RSH7 & RS216_7 & RS464_7 & RIMG7 & RFS7).
      (* ---- at m7: the locals (the report's note keeps the callers' frames), the frame, sc_dict's pointer, dd ---- *)
      assert (KX67 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m7 (Mem.wa a) = m6 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m6 m7 a AOKs PR67 Ha)).
      assert (REST7 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m7) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 208 4 26 m6 m7 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST6); intros a Ha; apply KX67; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
      assert (DL7 : rw_cells psegs m7 (ac_fr F + 240) [C4 (wz (zlength dd))]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact DL6|]. intros a Ha. apply KX67. left. cbn in Ha. lia. }
      assert (SH7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH6|]. intros a Ha. apply KX67. right. cbn in Ha. lia. }
      assert (FRC7 : rw_cells psegs m7 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC6|]. intros a Ha. rewrite FSZw in Ha. apply KP67. clear - Ha S1R. lia. }
      (* r2: rw_cells, as CD6 *)
      assert (CD7 : rw_cells psegs m7 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
      { eapply rw_cells_transport; [exact SCD6| exact MU67| exact WM67|]. apply NWD; cbn; lia. }
      assert (DB7 : bytes_at psegs m7 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DB6| exact MU67|]. unfold to_bytes; rewrite length_map. exact NWB. }
      (* ==== giA_s6: keep's arguments ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A_A17_walk.giA_s6 FR7 fc7 (ac_s1 F) (V_A F) (ac_fr F) _ RNG7 m7 (zlength dd) (A3 + 16));
        [ zl7; lia | clear - B3L AH; lia | exact AMB | exact DL7 | exact CD7 | exact RDL7 | exact RIMG7 |].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      (* ==== keep(V, K_RAW, sc_dict, n) (A_ksiteS, KEEP) at the invariant re-opened at m7 ==== *)
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG7 d7 sR m7 _) MC7) as (LA7 & LBL7 & errv7 & MO7).
      pose proof MO7 as (_ & _ & _ & _ & SCR7 & HP7 & _).
      fold (LBa F LA7 LBL7) in HP7.
      pose proof SCR7 as (_ & _ & _ & _ & LA0'' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA7 & _ & _ & SCD7 & _).
      assert (IN37 : In (q3, B3, 32784) LA7) by (rewrite ELA7; apply in_or_app; right; right; left; reflexivity).
      pose proof (blkA_range AI _ _ _ F LA7 LBL7 m7 (q3, B3, 32784) HP7
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact IN37)) as (B3K'' & _ & B3T'').
      unfold ab3_addr, ab3_size in B3K'', B3T''. cbn [fst snd] in B3K'', B3T''.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B3K''.
      assert (EB3 : B3 = A3).
      { pose proof (ATopKitA.C8_detTA m7 _ _ _ SCD7 (proj1 CD7)) as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - B3L B3K'' B3T'' AH; lia). clear - E; lia. }
      subst B3. clear B3K''.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      (* SITE CALL (A_ksiteS, CALLERS OWE (i)): ONE MORE BULLET after the frame's equation: `sp <= ac_sp F - 32` (sp = ac_s1 F) *)
      { eapply (KEEP F RNG7 d7 sR m7 _ LA7 LBL7 errv7 K_RAW dd (A3 + 16) (q3, A3, 32784) (ac_s1 F) (flo ++ C8 hv :: fhi));
          [ exact AOKs | exact FP7 | exact MO7 | exact DI7
          | rewrite PG7; exact PLP | exact PC7 | exact ARS | exact FRC7
          | rewrite FSZw; clear - ESPn; lia
          | clear - ESPn; lia
          | clear - A32 ESPn; Z.div_mod_to_equations; lia
          | unfold KILL_STACK_A, ARM_STACK_A in *; lia
          | left; reflexivity
          | exact DBYTES
          | zl7; clear - DLEN; lia
          | exact DB7
          | apply in_or_app; right; apply in_or_app; left; exact IN37
          | unfold ab3_addr; cbn [fst snd]; lia
          | unfold ab3_addr, ab3_size; cbn [fst snd]; zl7; clear - DLEN; lia
          | unfold A_A17_walk.A_GI_RET_KEEP; rewrite unsigned_lit by (cbn; lia); reflexivity
          | exact FRM7 ]. }
      cbv beta. intros [[] d8] sK RNG8 ms8 [FPLE8 KP8]. cbv beta iota delta [A_ksiteS.keepA_postA] in KP8.
      destruct KP8 as (ra8 & t08 & t18 & t28 & a08 & a18 & a28 & a38 & a48 & a58 & a68 & a78 & t38 & t48 & t58 & t68 & FR8 & fc8
                       & m8 & c8 & -> & FRM8 & MC8 & FRC8 & PR78 & DI8 & MF78 & WR8).
      cbn [snd] in MC8, DI8, MF78.
      (* ==== ret (rc_okZ 0): s8 = 0, dlen's scope ends, the clamp entry ==== *)
      apply A_hsiteA.implMDA_retD'.
      replace (ret_pc (wz A_A17_walk.A_GI_RET_KEEP)) with (wz A_A17_walk.A_GI_RET_KEEP) by (apply bv_eq; vm_compute; reflexivity).
      assert (KX78 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m8 (Mem.wa a) = m7 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m7 m8 a AOKs PR78 Ha)).
      assert (REST8 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m8) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 208 4 26 m7 m8 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST7); intros a Ha; apply KX78; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
      assert (DL8 : rw_cells psegs m8 (ac_fr F + 240) [C4 (wz (zlength dd))]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact DL7|]. intros a Ha. apply KX78. left. cbn in Ha. lia. }
      assert (SH8 : rw_cells psegs m8 (shadow_of (ac_fr F) + 30) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH7|]. intros a Ha. apply KX78. right. cbn in Ha. lia. }
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 d8 sK m8 c8) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      assert (FPLE08 : fpk (ac_L F) RNG RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE07| exact FPLE8]).
      assert (FP8 : fpA F RNG8)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG7 RNG8 RNG _ _ m AOKs HP FPLE8 FP7).
      destruct (gi_rngs17 F RNG8 AOK ESP FP8) as (RDL8 & RSH8 & RS216_8 & RS464_8 & RIMG8 & RFS8).
      eapply (A_A17_walk.giA_t94 FR8 fc8 (ac_s1 F) (V_A F) (ac_fr F) _ RNG8 m8 0 (Z_to_bv 8 4));
        [ lia | exact AMB | exact MI8 | exact SH8 | exact RSH8 | ].
      intros m9 MU89 WM89 MI9 SH9. cbn [Z.eqb].
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH9.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG8 d8 sK m8 m9 c8 LA8 LBL8 errv8 _ AOKs MO8 MU89 WM89 MI9 FW1) as [MC9 PR89].
      assert (FRC9 : rw_cells psegs m9 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply rw_cells_transport; [exact FRC8| exact MU89| exact WM89|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW1); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
      assert (REST9 : A_inllwA.loc_restA (ac_fr F) 208 4 26 m9)
        by exact (A_inllwA.loc_rest_lwA F 208 4 26 m8 m9 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU89 LW1 REST8).
      assert (DL9 : rw_cells psegs m9 (ac_fr F + 240) [C4 (wz (zlength dd))]).
      { eapply rw_cells_transport; [exact DL8| exact MU89| exact WM89|]. cbn [disjoint_from cells_size csize].
        fold (shadow_of (ac_fr F)). clear - FSH. unfold box7 in *. split; [lia| exact I]. }
      assert (MF8 : mf 3 d d8).
      { replace 3 with (3 + 0) by reflexivity. eapply mf_trans; [exact MF7| exact (ATopKitA.mf_of_mfA _ _ _ MF78)| lia| lia]. }
      change (rc_okZ 0) with 0.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG8 17%N 0 d d8 sK T X hv sn st h2 fsv m m9); [lia|].
      eapply A_A07_proof.gd_endR7 with (n := 3);
        [ exact FPLE08 | exact FP8 | exact ESP | exact AOK | exact MC9 | exact FRC9
        | exact (afk_join17 F m9 _ REST9 DL9 SH9)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR23| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [exact PR34|];
          eapply (ASpPres.presFA_trans AI F); [exact PR45|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR56| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR67| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR78| exact WVA]| exact PR89]
        | exact DI8 | exact MF8 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM8 ].
  Qed.

  (** the two forms the machine record asks, by the contract's own lifts *)
  Theorem getdict17_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 17%N.
  Proof. apply arm_stmtAx_of. exact getdict17_A. Qed.
  Theorem getdict17_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 17%N.
  Proof. apply arm_stmtAxT_of. exact getdict17_Ax. Qed.
End Arm17A.

(** ===== THE ROW:                 edition 2 (RA-1 instance), in        RA-2's bundle form, lifted by    
    (         , as A_A07_proof's A07Inst) ===== *)
Section A17Inst.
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
  #[local] Abbreviation AHEAPi := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LIBi := (librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the op's equation (as the core's Z17) *)
  Hypothesis Z17 : zstepD 17%N = ZArmsGen.op_inf_getdict (amallocD RESV) afreeD psa_so set_so_psa.
  (** RA-2: the two law bundles, at the instance *)
  Hypothesis RL : LibRepA.rep_lawsA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the site statements (the core's WSITE / NOTE / REPORT / KEEP) and the library call IGD, at the instance *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis IGD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwStmt.inflateGetDictionary_stmtA.
  (** the 11-15 top's allocator law HEAPFK (a live heap block lies apart from the fake region); not in RL / LAWS *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPi L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** the budget lift's two pure model facts for op 17 (   ; the composition discharges them) *)
  Hypothesis BK17 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.
  Hypothesis BKK17 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 17%N.

  Theorem A_A17_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A17.A_A17_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A17.A_A17_stmt.
    pose proof (LibRepAP.LIB_LAWS_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA RL) as LL.
    destruct LAWS as [LSF LFF LGS LFILE LBUF LRSEG LBUFH LDSLC LERRNO LGOT LSTDC LAUXV LSSP].
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK17| exact BKK17].
    apply ArmStmtAS.arm_stmtAxTS_of.
    eapply getdict17_AxT.
    all: first [ exact Z17 | exact WSITE | exact NOTE | exact REPORT | exact KEEP | exact IGD | exact HEAPFK
               | exact (LibRepA.ll_frameA _ _ LL) | exact (LibRepA.ll_vmA _ _ LL)
               | exact LGS | exact LFILE | exact LBUF
               | (intros; split; intros HS; exact HS) ].
  Qed.
End A17Inst.
