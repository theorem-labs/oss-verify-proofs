(*                      EDITION 3 (                  on the     's order       ;          's                                  
                  ): SUPERSEDES           The op's equation Z7 (Section hypothesis of the core Arm7A and of A07Inst) now names
   the arm r2's z_stepD_all dispatches op 7 to, ZArmsGen.op_def_getdict_r2 (DslSpec/ZArmsGen l.952, l.1077: op_def_getdict
   without patch 13x's refusal), so the instance meets it by reflexivity. The walk was always the r2 code (no inline check); the
   core now unfolds op_def_getdict_r2 and has no refuse branch to rewrite away. W13 / GE stay as derived facts (arm7_tail7 and
   one walk premise take them). Seg/A_A07's statement and every other Section hypothesis are unchanged. Edition 2's text follows. *)
(*                      (            ;    ,     ;        RA-1, RA-2): THE PROOF OF ROW A_A07 (ASan arm 7, dsl.c
   OP_DEF_GETDICT, inlined in target_run of the r2 ASan pin         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A07_proof.
   Statement:                 EDITION 2 (        ; placed in       as                       ): Theorem A_A07_proof :
   Seg.A_A07.A_A07_stmt closes the row (Section A07Inst at the end).
   Route: the 11-15         D17b/DUA/Sp/A7_getdictA.v (replay-free), through           's relabel edition e12 (        ),
   then the counted rule file                                                    (7b747a5c), then the hand edits below.
   r2 changes:
   (a) the machine walk is          's D17b/DUA/Tr2/Pf/A_A07_walk (        , built from          's text): gdA_t68 / gdA_t64
       of 11-15 are its gdA_t70 / gdA_t6c; arm_regsA fixes s6 .. s11 (no s6 / s10 binders; arm_clampQA and
       arm_clampQ_closeA without s10; &dlen = s8 = FB + 160, no frame slot at gdA_s2a);
   (b) frame cells (gd_slots7 / gd_rngs7): 520(s1) holds FB + 160 and 464(s1) holds ASpFrame.A_SCD_BASE (aflo_cells words 65
       and 58; 11-15: 96 and 440); sc_dict's pointer cell SCD is rw_cells in r2 (CD6 / CD7 too);
   (c) the 11-15 literals the relabel wrote as names keep their names: ShadowA.shadow_of AddrA.img_hi is given to lia by
       vm_compute + change (SHR); the stack room is ARM_STACK_A - A_TRF_SIZE (S1R);
   (d)       the 11-15 one-sentence `eapply (WSITE ..); [ .. ]` is one sentence per premise; arm7_A is cut at the
       post-getDictionary state into the Section lemma arm7_tail7 (its premises are arm7_A's context there, printed by
       Show and refolded by                    image numerals by their AddrA names); the Qed of 1.8 - 2.05 s u is now
       0.93 + 0.78 s u;
   (e) the getdict line (getdict_line7A, _len, _bytes) and mod64_mod32_7A are local copies of the 11-15 DU A7_getdict
       lemmas (                      is not in      , neither is a Tr2 twin; image-free,    ).
   Section hypotheses of the core (Section Arm7A): the 11-15 ones (Z7, LR_FRAMEc, LR_VM, GS_ACI, ACI_FILE, ACI_BUF, WSITE,
   NOTE, REPORT, KEEP, GETD, SREP_DA, HEAPFK). Section A07Inst closes them at the RA-1 instance in RA-2's bundle form:
   RL : LibRepA.rep_lawsA (LR_FRAMEc, LR_VM through LibRepAP.LIB_LAWS_A_ok) and LAWS : AsanLawsA_r2.asan_lawsA_r2
   (GS_ACI, ACI_FILE, ACI_BUF); SREP_DA holds at the instance (its srep_defA is ZdRepA.srep_defA); left as hypotheses
   of the row (Section A07Inst): Z7, RL, LAWS, the four sites, GETD, HEAPFK (the 11-15 statement word
   for word;                    an allocator-instance law, closed by the composition as A_A02's), BK7 / BKK7 (   ).
   The 11-15 header follows. *)
(* r3 (      ,                 ,           ; G2, the ASan ORIGINAL image, piece 3: arms 3 to 8). UNREAD. Nothing
   here is called proved: a build in my trial tree F/trial/tq6/tree.
   r3 = r2 f9058397 OVER THE CONTRACT SET r4 (ArmStmtA r4 8a1e23ed): NO STATEMENT CHANGED; the callers-owe bullets:
   the want_def site's out-slot bullet (`clear - FLO ESPn; lia`, FLO a new local fact: the frame's low part is 568
   bytes) and the keep site's `sp <= ac_sp F - 32`.
   r2 = r1          (built) WITH ITS MARKED LOCAL COPIES REPLACED (the     's rulings of        (2), (3)): the
   projection gd_rdi7 is       's ATopKitA.srep_defA_rdiA (r2 54337a46); minvo_lw7, loc_keepV7, gd_rest7,
   gd_rest_agree7, afk_split7, gd_rest_w1, lw_pieces7, lw_disjoint7, lw_warmLA7 are       's A_inllwA's (r3
   0fa7d304): minvc_lwA, loc_keepVA, loc_restA (ac_fr F) 128 4 16, loc_rest_agreeA, afk_splitA, loc_rest_lwA,
   lw_piecesA, lw_pieces_disjoint. NO STATEMENT OF THE THREE THEOREMS CHANGED; no Section hypothesis changed.
   Kept local: afk_join7 (now three lines over A_inllwA.afk_joinA, the addresses in the arm's own form), gd_shmap7,
   munch_w1, gd_slots7, dlen_slice7 (arm 7's own cells).

   Orig/DUA/Sp/A7_getdictA.v: THE TOP OF ARM 7 [def_getdict] OF THE ORIGINAL ASan IMAGE (dsl.c OP_DEF_GETDICT, INLINED
   in target_run): the contract's arm_stmtA 7 (Orig/DslSpec/ArmStmtA r3         ), WORD FOR WORD, for the model
   ZArmsGen.op_def_getdict; arm_stmtAx 7 and arm_stmtAxT 7 follow by the contract's own lifts. It restates the patched
   DUA/Sp/A7_getdictA.arm7_A (       ) for the inlined arm and ports its proof.

   THE PATH: the split of arm_actA (      's A_tr_closeA.implMDA_bindDA) with the walk's post A_tr_closeA.arm_clampQA;
     gdA_s1, want_def(V, NULL) (A_wdsiteS, WSITE, hn = 0) at sp = s1 with target_run's own frame;
     gdA_s2a (dlen's scope starts: its shadow byte := 4, dlen := 0): NULL -> the clamp entry with s6 = 2 (SKIP);
     gdA_s2b, deflateGetDictionary(s, sc_dict, &dlen) (ZdStmt2A, GETD), the invariant closed over the call's whole
       write set at once (A_minvA.minvc_close_armLA: sc_dict's payload, dlen, the free stack);
     gdA_s3, the note; gdA_s5: rc <> 0 -> s6 = 1; rc = 0 -> dsl_report "  dict", gdA_s6, keep(V, K_RAW, sc_dict, n);
     gdA_t64 / gdA_t68 (dlen's scope ends: its shadow byte := f8), the clamp entry target_run + 0x58e8;
     then       's close A_tr_closeA.arm_clampQ_closeA.

   === PATCH 13 (the census,             's board        /        /       ) ===
   THE PATCHED TOP TOOK EXACTLY ONE FACT FROM "THE REFUSAL ENDED THE RUN": the last premise of
   ZdStmt2A.deflateGetDictionary_stmtA, [ds_strstart ds + ds_lookahead ds <= ds_high_water ds] (patched l.985
   `exact GE`, GE = the not-refused outcome of patch 13x's inline check in the patched gdA_s2b; the refused outcome
   left through A_refuseS.refuse_siteA_stmt, l.842-856). THE ORIGINAL HAS NO SUCH CHECK AND NEEDS NONE: the model's
   test [DslZlibD.dslp_win13 ds] is FALSE at every represented deflate stream, by the image-free law
   DU/Zd/ZdNoGuardU.rdi_win13_false over [ZdRdiDefU.dsk_rdi ds z], which Orig/DUA/Zd/ZdRepA.srep_defA carries as its
   LAST conjunct:       's ATopKitA.srep_defA_rdiA is that projection, a LEMMA (the     's        of       ), so NO Section hypothesis
   is added for it. The model (ZArmsGen.op_def_getdict, with its `if dslp_win13 ds then refuse`) and the top
   statement are unchanged; the refuse branch is shown dead.
   SECTION HYPOTHESES: A SUBSET OF THE PATCHED TOP's. GONE: REFUSE (the refusal site), P13 (patch 13x's read law
   ZdReadA.SREP_DEF_P13A), EKP and exit_kitA's use (only the refusal read the exit kit), dsl_step's entry and exit
   laws (HSM, FREL, RTMS, AFLAG), and the nine image-range laws only ArmFrameA.minv_keepA / PenvKeepA / the exit
   read (ACI_DSLC, ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_SSP, ACI_BUFH, ACI_RSEG). KEPT, at the Orig twins:
   Z7, LR_FRAMEc, LR_VM, GS_ACI, ACI_FILE, ACI_BUF, WSITE, NOTE, REPORT, KEEP, GETD, SREP_DA, HEAPFK. ADDED: none.

   WHAT DIFFERS FROM THE PATCHED PROOF:
   (1) no dsl_step frame and no fake frame of dsl_step: the sites' context is F itself; sp = s1 = ac_s1 F; the
       caller's frame is target_run's own (aframeA); the arm's one local dlen is ac_fr F + 160 in target_run's FAKE
       frame, among the arms' locals (afkA), its shadow byte shadow + 20;
   (2) the local's stores are closed by       's A_inllwA.minvc_lwA (A_minvA r3's second footprint warmLA, by
       minvc_close_armLA / presF_armLA; the patched minvo_fkw7 stood on ArmFrameA.minv_keepA at dsl_step's frame);
       the call's write set is closed in one step by the same footprint (the patched text cut it in two with a
       hybrid memory, hyb7, which is gone);
   (3) afkA is not kept by a site as a whole while dlen is in scope: it is split at dlen and its shadow byte
       (A_inllwA.afk_splitA / loc_restA at (128, 4, 16)), the rest rides every step, and it is joined again after
       gdA_t68 (afk_join7);
   (4) the end is the clamp entry, not dsl_step's exit: the walk's post is       's arm_clampQA; [gd_endR7] below
       gathers its memory half (A_tr_closeA.arm_endRA) from the walk's facts.

   (the local texts of r1 that had another home are replaced: see the first lines) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_nsiteS A_rsiteS A_rsiteA A_ksiteS A_ksiteA A_wdsiteS LibRepAP ArmKitM1A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpPres AFpZoneA A_tr_tailA A_tr_closeA A_inllwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA.   (*       's: mf_of_mfA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A07_walk.   (*            the r2 walk (11-15: A7_segA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ASpFrame.   (*            A_SCD_BASE, the r2 frame slot 464 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS ZtRepA.   (*            the RA-1 instance and the lift *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.   (*            RA-2's LAWS bundle *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A07.   (* the row's statement, edition 2 (RA-1) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA.   (*            udecZ_lengthCT / sdecZ_lengthCT for the local note line *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU.   (* image-free: dsk_rdi and the guard-is-false law *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
(*            11-15 D17b/DU/Sp/A7_getdict is image-bound DU text, not on r2; its image-free note line is restated below (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A7_zlines.          (* the line's render, image-free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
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

(** a hypothesis hidden from lia (its disjunctions multiply lia's cases in a large context); unfolded where used *)
(**           (   ): arm 7's note line and its facts, the 11-15 D17b/DU/Sp/A7_getdict.v l.58-68 and l.189 (image-free;
    the digit lengths are the placed A_copyTA's udecZ_lengthCT / sdecZ_lengthCT) *)
Definition getdict_line7A (rc n : Z) : list Z :=
  DslBytes.s "def_getdict rc="%string ++ sdecZ rc ++ DslBytes.s " n="%string ++ udecZ n ++ DslZlib.nl.
Lemma getdict_line7A_len : forall r n, 1 <= zlength (getdict_line7A r n) <= 239.
Proof.
  intros r n. unfold getdict_line7A, zlength, DslZlib.nl.
  pose proof (A_copyTA.sdecZ_lengthCT r) as L1. pose proof (A_copyTA.udecZ_lengthCT n) as L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma getdict_line7A_bytes : forall r n, Forall (fun ch => 0 <= ch < 256) (getdict_line7A r n).
Proof.
  intros r n. unfold getdict_line7A, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma mod64_mod32_7A : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Definition box7 (P : Prop) : Prop := P.
Ltac box7 H := let T := type of H in change (box7 T) in H.

Section Help7.
  Context {rc : runConstT}.

  (** target_run's fake frame is in a client window of the heap layout, so in one of A7_segA's two memory bands *)
  Lemma amem_of_ablk7 : forall B n, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk B (B + n) -> 512 <= n -> amem_rng B 512.
  Proof.
    intros B n H N. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, amem_rng, SHB, HIGHMEM_LO in *. lia.
  Qed.

  (** the stream's block intervals end below [lo] when every mapped block does (the patched blk_ivls_below7) *)
  Lemma blk_ivls_below7 : forall (L : N -> option ablk3) ids lo, (forall b blk, L b = Some blk -> snd (fst blk) + snd blk <= lo) ->
    Forall (fun iv : Z * Z => snd iv <= lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
  Proof.
    intros L ids lo H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
    induction ids as [|b ids IH]; cbn [flat_map]; [constructor|].
    destruct (L b) as [blk|] eqn:E; cbn [app]; [constructor; [cbn; exact (H b blk E)| exact IH]| exact IH].
  Qed.

  (** two cells read at the same place agree (the patched C8_det7) *)
  Lemma C8_det7 : forall m A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
  Proof.
    intros m A w w' [[_ B1] _] [_ B2]. cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
    destruct B1 as (_ & _ & H1). destruct B2 as (_ & _ & H2).
    assert (E : le8 w = le8 w').
    { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
      - rewrite <- (H1 i ltac:(rewrite length_le8; exact Hi)). apply (H2 i ltac:(rewrite length_le8; exact Hi)).
      - rewrite (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; exact Hi).
        rewrite (proj2 (nth_error_None (le8 w') i)) by (rewrite length_le8; exact Hi). reflexivity. }
    rewrite <- (le_bytes_to_word_le8 w), <- (le_bytes_to_word_le8 w'), E. reflexivity.
  Qed.

  (** the sizes of the cells the arm transports, as Z literals (cbn would build the large nats in unary) *)
  Lemma cs8_7 : forall w, Z.of_nat (cells_size [C8 w]) = 8.  Proof. intros. reflexivity. Qed.
  Lemma cs8192_7 : forall bs, Z.of_nat (cells_size [CB 8192 bs]) = 8192.  Proof. intros. vm_compute. reflexivity. Qed.
  Lemma cs16384_7 : forall bs, Z.of_nat (cells_size [CB 16384 bs]) = 16384.  Proof. intros. vm_compute. reflexivity. Qed.

  (** two CB cells as one (the patched CB2_merge7) *)
  Lemma CB2_merge7 : forall m A n1 n2 bs1 bs2 N, rw_cells psegs m A [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N ->
    exists bs, rw_cells psegs m A [CB N bs].
  Proof.
    intros m A n1 n2 bs1 bs2 N H E. pose proof (rw_cells_merge psegs m A [] [CB n1 bs1; CB n2 bs2] [] H) as X.
    cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. rewrite E in X. eexists; exact X.
  Qed.

  (** the model's error branch returns no dictionary (the patched getdict_err_nil7) *)
  Lemma getdict_err_nil7 : forall ds rcv dd, DeflateApi2.deflateGetDictionary_m ds = (rcv, dd) -> rcv <> Z_OK -> dd = [].
  Proof.
    intros ds rcv dd E NE. unfold DeflateApi2.deflateGetDictionary_m in E.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); inversion E; subst; [reflexivity|].
    exfalso. apply NE. reflexivity.
  Qed.

  (** dlen and its shadow byte joined back into the contract's afkA:       's A_inllwA.afk_joinA at (128, 4, 16),
      the addresses in the arm's own form *)
  Lemma afk_join7 : forall (F : actxA) (m : mem) (w : word),
    A_inllwA.loc_restA (ac_fr F) 128 4 16 m -> rw_cells psegs m (ac_fr F + 160) [C4 w] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 (-8))] -> afkA F m.
  Proof.
    intros F m w R DL S20.
    apply (A_inllwA.afk_joinA F m 128 4 16 (-8) [C4 w]);
      [ unfold A_FK_LOCSZ; lia | reflexivity | reflexivity | exact R
      | replace (ac_fr F + A_FK_LOC + Z.of_nat 128) with (ac_fr F + 160) by (unfold A_FK_LOC; lia); exact DL
      | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 16) with (shadow_of (ac_fr F) + 20) by lia; exact S20 ].
  Qed.

  (** the shadow bytes of dlen's 64-byte window are mapped: they are locals' shadow cells *)
  Lemma gd_shmap7 : forall FB (m : mem) (b : byte), AddrA.img_hi <= shadow_of FB + 4 ->
    A_inllwA.loc_restA FB 128 4 16 m -> rw_cells psegs m (shadow_of FB + 20) [C1 b] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 16) 12.
  Proof.
    intros FB m b HI (_ & _ & SA & SB) S20 x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ SA HI) as M1.
    pose proof (A_zallocA.cells_mapped m _ _ S20 ltac:(lia)) as M2.
    pose proof (A_zallocA.cells_mapped m _ _ SB ltac:(lia)) as M3.
    change (Z.of_nat (cells_size (firstn 16 fkloc_shcells))) with 16 in M1.
    change (Z.of_nat (cells_size [C1 b])) with 1 in M2.
    change (Z.of_nat (cells_size (skipn 17 fkloc_shcells))) with 39 in M3.
    destruct (Z.lt_ge_cases (bv_unsigned x) (shadow_of FB + 20)) as [L|G]; [apply M1; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 20)) as [E|NE]; [apply M2; lia| apply M3; lia].
  Qed.

  Lemma munch_w1 : forall (m m' : mem) (i1 i2 : Z * Z), munch [i1] m m' -> munch [i1; i2] m m'.
  Proof. intros m m' [l1 h1] [l2 h2] MU x Hx. apply MU. cbn [outside] in Hx |- *. tauto. Qed.

  (** the two frame words the arm reads. r2 (         ): 520 = &dlen (FB + 160), 464 = the auipc base of sc_dict
      (ASpFrame.A_SCD_BASE = AddrA.p_target_run__524) (ArmStmtA.aflo_cells, words 65, 58; 11-15: slots 96, 440) *)
  Lemma gd_slots7 : forall (m : mem) S1 FB T X (w : word) fhi,
    rw_cells psegs m S1 (aflo_cells FB T X ++ C8 w :: fhi) ->
    rw_cells psegs m (S1 + 520) [C8 (wz (FB + 160))] /\ rw_cells psegs m (S1 + 464) [C8 (wz ASpFrame.A_SCD_BASE)].
  Proof.
    intros m S1 FB T X w fhi H.
    pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m S1
                                (aflo_cells FB T X) (C8 w :: fhi)) H)) as H0.
    split.
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 65 H0)).
    - exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 58 H0)).
  Qed.

  (** dlen (FB + 160, 4 bytes) as deflateGetDictionary's length slice: its shadow byte 4 (gdA_s2a unpoisoned it), the
      shadow of its 64-byte window mapped, its footprint (the patched dlen_slice7; the original's fake frame is
      32-aligned, not 64-aligned, so the window is stated by its floor) *)
  Lemma dlen_slice7 : forall RNG (m : mem) FB,
    FB mod 32 = 0 -> amem_rng FB 512 ->
    u8ro psegs m (shadow_of FB + 20) [Z_to_bv 8 4] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 16) 12 ->
    rngF RNG (FB + 160) 4 -> rngF RNG (shadow_of FB) 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA RNG m (FB + 160) 4.
  Proof.
    intros RNG m FB F32 AMB U20 MAP RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA.
    intros P n H1 H2 H3.
    assert (F47 : 0 <= FB /\ FB + 512 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
    assert (SP : shadow_of P = shadow_of FB + 20) by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 4. split.
      + unfold shz_last_ok. right. split; [lia|]. clear - H1 H2 H3 F32. Z.div_mod_to_equations. lia.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U20.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
      assert (RB : exists R, R = 64 * ((FB + 160) / 64)) by (eexists; reflexivity).
      destruct RB as (R & RE).
      assert (RB : FB + 128 <= R <= FB + 160 /\ R mod 64 = 0) by (subst R; clear - F32 F47; Z.div_mod_to_equations; lia).
      clear RE.
      exists R, (R + 64).
      split; [exact (proj2 RB)|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold shw. replace (R + 64 - R) with 64 by lia.
      assert (NS : Z.of_nat (nshz R 64) = 8).
      { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
      rewrite NS.
      assert (SR : shadow_of FB + 16 <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 28)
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
End Help7.

Section Arm7A.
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

  (** the arm-family equation, at the ASan allocator and stdout (edition 3): the r2 arm op_def_getdict_r2, the one r2's
      z_stepD_all dispatches op 7 to (no refusal branch) *)
  Hypothesis Z7 : zstepD 7%N = ZArmsGen.op_def_getdict_r2 (amallocD RESV) afreeD psa_so set_so_psa.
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
  (** the sites, at the Orig twins of their statements: want_def, the note, the report, keep. NO refusal site *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB hp AI glob_shzA.
  (** deflateGetDictionary's whole call; the library's deflate streams are ZdRepA's *)
  Hypothesis GETD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateGetDictionary_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds.
  (** an allocator law (the patched top's, word for word): a live heap block lies apart from the fake region. The
      note's write set names the whole fake region, so without it the dictionary's bytes in sc_dict would not survive
      the note before dsl_report and keep *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** the slot's stream: its z_stream block in the payload arena and its representation, as ZdRepA's *)
  Lemma gd_slot7 : forall (m : mem) (d : DS) ps LA LBL slot hnv z ds pv,
    LIB m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} -> nthN slot ps 0 = pv ->
    exists HA zb, In zb (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr zb + 16 /\ 16 + 112 <= ab3_size zb
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdRepA.srep_defA m (bmapA (d_blocks d) LBL) HA pv z ds.
  Proof.
    intros m d ps LA LBL slot hnv z ds pv LR SLT NTH PWS.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & _ & (zb & INzb & EPV & ZSZ) & SRC).
    exists HA, zb. split; [exact INzb|]. split; [exact EPV|]. split; [exact ZSZ|].
    exact (proj1 (SREP_DA _ _ _ _ _ _) SRC).
  Qed.

  (** the footprint facts the arm's segments ask, at any footprint with fpA *)
  Lemma gd_rngs7 : forall F RNG, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    rngF RNG (ac_fr F + 160) 4 /\ rngF RNG (shadow_of (ac_fr F) + 20) 1
    /\ rngF RNG (ac_s1 F + 520) 8 /\ rngF RNG (ac_s1 F + 464) 8
    /\ rngF RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rngF RNG (shadow_of (ac_fr F)) 64.
  Proof.
    intros F RNG AOK ESP FP. unfold A_TRF_SIZE in ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    unfold ARM_STACK_A in *.
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
    split; [exact FIMG|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia].
  Qed.

  (** a slice of a live heap block, any length (the empty one included), from a granule-aligned start: its shadow facts
      and footprint as dsl_report takes them (the patched slice_any7) *)
  Lemma slice_any7 : forall L RNG st LB (m : mem) p A k P n,
    AHEAPa L RNG st LB m -> In (HBa p A k) LB ->
    A <= P -> P mod 8 = 0 -> 0 <= n -> P + n <= A + k -> P + 8 <= A + k ->
    shz psegs m P n /\ rngF RNG P n /\ rngF RNG (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros L RNG st LB m p A k P n HP IN H1 H8 H2 H3 H4.
    assert (P0 : 0 <= P).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P 8 HP IN H1 H4 ltac:(lia)) as (SZ8 & _ & R8 & W8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in W8. rewrite !SHD in W8.
    destruct (Z.eq_dec n 0) as [->|NZ].
    - destruct SZ8 as (r & SL & U).
      assert (N8 : nshz P 8 = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 8 - 1) / 8) with (P / 8) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      assert (N0 : nshz P 0 = 0%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 0 - 1) / 8) with (P / 8 - 1) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - 1 - P / 8 + 1) with 0 by lia. reflexivity. }
      unfold shz_bytes in U. rewrite N8 in U. cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0).
      { unfold shz_last_ok in SL. destruct SL as [SL|SL]; [exact SL| clear - SL H8 P0; Z.div_mod_to_equations; lia]. }
      subst r. split; [| split].
      + exists 0. split; [left; reflexivity|]. unfold shz_bytes. rewrite N0. cbn [Nat.pred repeat app]. exact U.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R8| lia| lia].
      + rewrite N0. cbn [Z.of_nat]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact W8| |];
          rewrite shadow_of_div; clear - H8 P0; Z.div_mod_to_equations; lia.
    - destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P n HP IN H1 H3 ltac:(lia)) as (SZn & _ & Rn & Wn).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in Wn. rewrite !SHD in Wn.
      split; [exact SZn|]. split; [exact Rn|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact Wn| |].
      + rewrite shadow_of_div. clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - H8 P0 H2 NZ; Z.div_mod_to_equations; lia).
        clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
  Qed.

  (** the memory half of the walk's post (      's A_tr_closeA.arm_endRA) from the walk's own facts: V and
      target_run's frame in the end footprint from fpA, the invariant closed, the model frame from mf (the body of
            's clampQ_introA over       's predicate). The walk's post itself is A_tr_closeA.arm_clampQA *)
  Lemma gd_endR7 : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem)
      (ce : vmc) (T : atrsA) (X : ascrA) (hv sn stw h2 : word) (fsv : list cell) (n : Z) (fc : bv 32),
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn stw h2 fsv) -> afkA F me ->
    presFA AI F (winArmA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    A_tr_closeA.arm_endRA LIB hp AI glob_shzA F RNG0 d00 m00 T X hv sn stw h2 fsv de se RNGe me fc.
  Proof.
    intros until fc. intros FPK FPe ESP AOK MC FRC AFK PR DI MF NB FC.
    pose proof FPe as (FSTK & _ & _ & _ & _ & FV & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    apply A_tr_closeA.arm_endR_introA;
      [ exact FPK | exact FV
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
          [exact FSTK| unfold A_TRF_SIZE, ARM_STACK_A in *; lia| unfold A_TRF_SIZE, ARM_STACK_A in *; lia]
      | unfold MemInvA; exists ce; exact MC | exact FRC | exact AFK | exact PR | exact DI
      | exact (mf_arm_frame n _ _ MF NB) | exact FC ].
  Qed.

  (** THE STATEMENT: the contract's arm_stmtA at k = 7, word for word *)
  (* r2 (         ,     ): arm7_A cut at the post-getDictionary state (one Qed was 1.8 - 2.05 s u). The premises are
     arm7_A's context at the cut as `Show` printed it (                 ), image numerals refolded to their AddrA
     names; the proof is arm7_A's tail, unchanged. *)
  Lemma arm7_tail7 :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn st h2 : word),
    forall (fsv : list cell),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (FSV : cells_size fsv = 104%nat),
    let flo : list cell := aflo_cells (ac_fr F) T X in
    let fhi : list cell := afhi_cells sn st h2 fsv in
    forall (AF : rw_cells psegs m (ac_s1 F) (flo ++ C8 hv :: fhi)),
    forall (AK : afkA F m),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < zlength (d_prog d)),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : frm0 fc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    forall (PAY : bytes_at psegs m (ac_pay F) (to_bytes (d_prog d))),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (ac_buf F) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (cf : Z),
    forall (INF : In (FKBa cf (ac_fr F)) (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cf),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (UZ2 : In [ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc) + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : (AddrA.img_hi) <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (ATR : atraces_okA (ac_L F)),
    forall (AOKs : actx_siteA F),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (WVA : ∀ a : Z, winVA F a → winArmA F a),
    forall (FKF : ABase.ablk (ac_fr F) (ac_fr F + AFake_iface.fk_fsize cf)),
    forall (FS : 1128 <= AFake_iface.fk_fsize cf),
    forall (AMB : amem_rng (ac_fr F) 512),
    forall (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880),
    forall (FWIN : box7 ((AddrA.img_hi) <= ac_fr F ∧ ac_fr F + 1128 <= 2147446784 ∨ 17594333495296 <= ac_fr F ∧ ac_fr F + 1128 <= ATOP)),
    forall (FBL : (AddrA.img_hi) <= ac_fr F ∧ ac_fr F + 1128 <= ATOP),
    forall (FSH : box7 (ac_fr F + 480 <= shadow_of (ac_fr F) + 4 ∨ shadow_of (ac_fr F) + 60 <= ac_fr F + 32)),
    forall (SHR : (ShadowA.shadow_of AddrA.img_hi) <= shadow_of (ac_fr F) ∧ shadow_of (ac_fr F) + 64 <= 17594333495296 ∧ shadow_of (ac_fr F) + 64 <= ac_lo F),
    forall (S1R : ac_lo F + (131072 - 704) <= ac_s1 F ∧ ac_s1 F + 704 <= 2 ^ 47 ∧ ATOP + 4096 <= ac_lo F ∧ 0 <= ac_s1 F),
    forall (FSZw : ∀ w : word, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704),
    forall (FLO : Z.of_nat (cells_size flo) = 568),
    forall (REST0 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m),
    forall (j4 : list byte),
    forall (DL0 : rw_cells psegs m (ac_fr F + 160) [CB 4 j4]),
    forall (SH0 : rw_cells psegs m (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 (-8))]),
    forall (FW7 : A_inllwA.lw_piecesA F [(ac_fr F ≫ 3 + SHB + 20, ac_fr F ≫ 3 + SHB + 21); (ac_fr F + 160, ac_fr F + 164)]),
    forall (FW1 : A_inllwA.lw_piecesA F [(ac_fr F ≫ 3 + SHB + 20, ac_fr F ≫ 3 + SHB + 21)]),
    forall (LW7 : Forall (λ iv : Z * Z, ac_fr F + A_FK_LOC + Z.of_nat 128 <= iv.1 ∧ iv.2 <= ac_fr F + A_FK_LOC + Z.of_nat (128 + 4) ∨ shadow_of (ac_fr F) + 4 + Z.of_nat 16 <= iv.1 ∧ iv.2 <= shadow_of (ac_fr F) + 4 + Z.of_nat 17 ∨ V_A F <= iv.1 ∧ iv.2 <= V_A F + A_V_SIZE) [(ac_fr F ≫ 3 + SHB + 20, ac_fr F ≫ 3 + SHB + 21); (ac_fr F + 160, ac_fr F + 164)]),
    forall (LW1 : Forall (λ iv : Z * Z, ac_fr F + A_FK_LOC + Z.of_nat 128 <= iv.1 ∧ iv.2 <= ac_fr F + A_FK_LOC + Z.of_nat (128 + 4) ∨ shadow_of (ac_fr F) + 4 + Z.of_nat 16 <= iv.1 ∧ iv.2 <= shadow_of (ac_fr F) + 4 + Z.of_nat 17 ∨ V_A F <= iv.1 ∧ iv.2 <= V_A F + A_V_SIZE) [(ac_fr F ≫ 3 + SHB + 20, ac_fr F ≫ 3 + SHB + 21)]),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d1 : DS),
    forall (s1' : PStateA),
    forall (RNG1 : footprint),
    forall (FPLE1 : fpk (ac_L F) RNG RNG1),
    forall (u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 : word),
    forall (FR1 : bvmap 5 word),
    forall (fc1 : bv 32),
    forall (m3 : mem),
    forall (c1 : vmc),
    forall (pv : Z),
    forall (FRM1 : frm0 fc1),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1),
    forall (FRC3 : rw_cells psegs m3 (ac_s1 F) (flo ++ C8 hv :: fhi)),
    forall (PR23 : presFA AI F (winVA F) m m3),
    forall (DI1 : dinv d1),
    forall (MF1 : A_ksiteS.mfA 6 d d1),
    forall (WV23 : ∀ a : Z, 0 <= a < 2 ^ 64 → in_ablk3 (ac_lb F ++ LA) a → wview psegs m (wa a) ≠ None → wview psegs m3 (wa a) ≠ None),
    forall (PVR : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH1 : nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS1 : nthN slot (pws c1) 0 = pv),
    forall (MF1' : mf 6 d d1),
    forall (FP1 : fpA F RNG1),
    forall (RDL1 : rngF RNG1 (ac_fr F + 160) 4),
    forall (RSH1 : rngF RNG1 (shadow_of (ac_fr F) + 20) 1),
    forall (RS96_1 : rngF RNG1 (ac_s1 F + 520) 8),
    forall (RS440_1 : rngF RNG1 (ac_s1 F + 464) 8),
    forall (RIMG1 : rngF RNG1 65536 ((AddrA.img_hi) - 65536)),
    forall (RFS1 : rngF RNG1 (shadow_of (ac_fr F)) 64),
    forall (KX03 : ∀ a : Z, ac_fr F + 32 <= a < ac_fr F + 480 ∨ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 → m3 (wa a) = m (wa a)),
    forall (REST3 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m3),
    forall (DL3 : rw_cells psegs m3 (ac_fr F + 160) [CB 4 j4]),
    forall (SH3 : rw_cells psegs m3 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 (-8))]),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3),
    forall (SCR3 : scratch_okA m3 d1 LA3),
    forall (HP3 : AHEAPa (ac_L F) RNG1 (psa_m s1') (LBa F LA3 LBL3) m3),
    forall (LR3 : LIB m3 d1 (pws c1) LA3 LBL3),
    forall (SO3 : stdout_file m3 (psa_so s1')),
    forall (MI3 : mem_inv psegs m3),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (T1 : zt_in_ok (d_t d1) = true),
    forall (T2 : zt_out_ok (d_t d1) = true),
    forall (T3 : zt_dict_ok (d_t d1) = true),
    forall (T4 : zt_win_ok (d_t d1) = true),
    forall (W13 : dslp_win13 ds = false),
    forall (GE : ds_strstart ds + ds_lookahead ds <= ds_high_water ds),
    forall (rcv : Z),
    forall (dd : list Z),
    forall (EGD : DeflateApi2.deflateGetDictionary_m ds = (rcv, dd)),
    forall (C96 : rw_cells psegs m3 (ac_s1 F + 520) [C8 (wz (ac_fr F + 160))]),
    forall (m4 : mem),
    forall (PNZ : pv ≠ 0),
    forall (MU34 : munch [(ac_fr F ≫ 3 + SHB + 20, ac_fr F ≫ 3 + SHB + 21); (ac_fr F + 160, ac_fr F + 164)] m3 m4),
    forall (WM34 : wmono psegs m3 m4),
    forall (MI4 : mem_inv psegs m4),
    forall (SH4 : rw_cells psegs m4 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 4)]),
    forall (DL4 : rw_cells psegs m4 (ac_fr F + 160) [C4 (wz 0)]),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m4 c1),
    forall (PR34 : presFA AI F (winArmA F) m3 m4),
    forall (FRC4 : rw_cells psegs m4 (ac_s1 F) (flo ++ C8 hv :: fhi)),
    forall (REST4 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m4),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG1 d1 s1' m4 c1 LA4 LBL4 errv4),
    forall (V4 : VAT psegs m4 (V_A F) c1),
    forall (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF4 : vm_wf d1),
    forall (CH4 : arena_chain psegs m4 (mv_arena c1) (d_arena d1) LA4),
    forall (SCR4 : scratch_okA m4 d1 LA4),
    forall (HP4 : AHEAPa (ac_L F) RNG1 (psa_m s1') (LBa F LA4 LBL4) m4),
    forall (LR4 : LIB m4 d1 (pws c1) LA4 LBL4),
    forall (AEF4 : aef_cells psegs PAEF_BLOCK PAEF_EXT m4 d1),
    forall (SO4 : stdout_file m4 (psa_so s1')),
    forall (PAY4 : bytes_at psegs m4 (ac_pay F) (to_bytes (d_prog d1))),
    forall (CFG4 : bytes_at psegs m4 (ac_cfg F) (to_bytes (d_cfg d1))),
    forall (IB14 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB24 : ac_cfg F + zlength (d_cfg d1) <= ac_pay F),
    forall (IB34 : ac_pay F + zlength (d_prog d1) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR4 : rw_cells psegs m4 RERRNO_A [C4 errv4]),
    forall (SPC4 : astdout_ptr_cells m4),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (AUX4 : rauxv_okA m4 (ac_ab F)),
    forall (RT4 : RtCellsA.rt_cellsA m4),
    forall (SZS4 : stk_shz0 psegs m4 (ac_sp F) ARM_STACK_A),
    forall (SW4 : stk_shw psegs m4 (ac_sp F) ARM_STACK_A),
    forall (SZV4 : shz0 psegs m4 (V_A F) A_V_SIZE),
    forall (GS4 : glob_shzA m4),
    forall (VH4 : vhull_okA RNG1 m4 (V_A F)),
    forall (PEN4 : PenvA.penvA RNG1 m4),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA : LA4 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SCI : rw_cells psegs m4 (AddrA.d_sc_in) [C8 (wz (A1 + 16))]),
    forall (SCO : rw_cells psegs m4 (AddrA.d_sc_out) [C8 (wz (A2 + 16))]),
    forall (SCD : rw_cells psegs m4 (AddrA.d_sc_dict) [C8 (wz (A3 + 16))]),
    forall (SCW : rw_cells psegs m4 (AddrA.d_sc_win) [C8 (wz (A4 + 16))]),
    forall (J1 : rw_cells psegs m4 (A1 + 16) [CB ((8192)%nat) j1]),
    forall (J2 : rw_cells psegs m4 (A2 + 16) [CB ((16384)%nat) j2]),
    forall (J3 : rw_cells psegs m4 (A3 + 16) [CB ((32768)%nat) j3]),
    forall (BF : ∀ b : ablk3, In b (ac_lb F ++ LA4 ++ LBL4) → (ab3_addr b + ab3_size b <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cf <= ab3_addr b) ∧ ((AddrA.img_hi) <= ab3_addr b ∧ ab3_addr b + ab3_size b <= 2147446784 ∨ 17594333495296 <= ab3_addr b ∧ ab3_addr b + ab3_size b <= ATOP)),
    forall (IN3 : In (p3, A3, 32784) LA4),
    forall (IN1 : In (p1, A1, 8208) LA4),
    forall (IN2 : In (p2, A2, 16400) LA4),
    forall (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA4 ++ LBL4)),
    forall (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA4 ++ LBL4)),
    forall (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA4 ++ LBL4)),
    forall (D3F : box7 (A3 + 32784 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cf <= A3)),
    forall (B3K : box7 ((AddrA.img_hi) <= A3 ∧ A3 + 32784 <= 2147446784 ∨ 17594333495296 <= A3 ∧ A3 + 32784 <= ATOP)),
    forall (D1F : box7 (A1 + 8208 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cf <= A1)),
    forall (B1K : box7 ((AddrA.img_hi) <= A1 ∧ A1 + 8208 <= 2147446784 ∨ 17594333495296 <= A1 ∧ A1 + 8208 <= ATOP)),
    forall (D2F : box7 (A2 + 16400 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cf <= A2)),
    forall (B2K : box7 ((AddrA.img_hi) <= A2 ∧ A2 + 16400 <= 2147446784 ∨ 17594333495296 <= A2 ∧ A2 + 16400 <= ATOP)),
    forall (B3L : (AddrA.img_hi) <= A3 ∧ A3 + 32784 <= ATOP),
    forall (B1L : (AddrA.img_hi) <= A1 ∧ A1 + 8208 <= ATOP),
    forall (B2L : (AddrA.img_hi) <= A2 ∧ A2 + 16400 <= ATOP),
    forall (IN3B : In (HBa p3 A3 32784) (LBa F LA4 LBL4)),
    forall (IN1B : In (HBa p1 A1 8208) (LBa F LA4 LBL4)),
    forall (IN2B : In (HBa p2 A2 16400) (LBa F LA4 LBL4)),
    forall (HA : Z → option Z),
    forall (zp : aptrA),
    forall (zA zn : Z),
    forall (INzb : In (zp, zA, zn) (A_hsiteS.pay_arenaA LA4)),
    forall (EPV : pv = zA + 16),
    forall (ZSZ : 16 + 112 <= zn),
    let L4 : N → option ablk3 := bmapA (d_blocks d1) LBL4 in
    forall (SRZ : ZdRepA.srep_defA m4 L4 HA pv z ds),
    forall (INzbL : In (zp, zA, zn) (ac_lb F ++ LA4 ++ LBL4)),
    forall (DZF : box7 (zA + zn <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cf <= zA)),
    forall (ZBK : box7 ((AddrA.img_hi) <= zA ∧ zA + zn <= 2147446784 ∨ 17594333495296 <= zA ∧ zA + zn <= ATOP)),
    forall (INzbB : In (HBa zp zA zn) (LBa F LA4 LBL4)),
    forall (ZBL : (AddrA.img_hi) <= zA ∧ zA + zn <= ATOP),
    forall (LBK4 : ∀ (b : N) (blk : ablk3), L4 b = Some blk → In blk LBL4),
    forall (ND4 : List.NoDup (LBa F LA4 LBL4)),
    forall (NE3Z : HBa zp zA zn ≠ HBa p3 A3 32784),
    forall (NB3 : ∀ blk : ablk3, In blk LBL4 → to_ablock blk ≠ to_ablock (p3, A3, 32784)),
    forall (DZ3 : box7 (zA + zn <= A3 ∨ A3 + 32784 <= zA)),
    forall (NE13 : HBa p1 A1 8208 ≠ HBa p3 A3 32784),
    forall (NE23 : HBa p2 A2 16400 ≠ HBa p3 A3 32784),
    forall (D13 : box7 (A1 + 8208 <= A3 ∨ A3 + 32784 <= A1)),
    forall (D23 : box7 (A2 + 16400 <= A3 ∨ A3 + 32784 <= A2)),
    forall (U20 : u8ro psegs m4 (shadow_of (ac_fr F) + 20) [Z_to_bv 8 4]),
    forall (MAP4 : MemRel.mapped m4 (shadow_of (ac_fr F) + 16) 12),
    forall (C520 : rw_cells psegs m4 (ac_s1 F + 520) [C8 (wz (ac_fr F + 160))]),
    forall (C464 : rw_cells psegs m4 (ac_s1 F + 464) [C8 (wz ASpFrame.A_SCD_BASE)]),
    forall (STL4 : stk psegs m4 (ac_lo F) (ac_s1 F)),
    forall (STH4 : stk psegs m4 (ac_s1 F) (ac_sp F)),
    forall (STa : stk psegs m4 (ac_lo F) (ac_lo F + 4096)),
    forall (STL4' : stk psegs m4 (ac_lo F + 4096) (ac_s1 F)),
    forall (FSTK1 : rngF RNG1 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS1 : rngF RNG1 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG1 : rngF RNG1 65536 ((AddrA.img_hi) - 65536)),
    forall (FIMGS1 : rngF RNG1 (shadow_of 65536) (shadow_of (AddrA.img_hi) - shadow_of 65536)),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (fc5 : bv 32),
    forall (m5 : mem),
    forall (FRM5 : frm0 fc5),
    forall (RCR : - 2 ^ 31 <= rcv < 2 ^ 31),
    let W45 : list (Z * Z) := [(A3 + 16, A3 + 16 + 32768); (ac_fr F + 160, ac_fr F + 160 + 4); (ac_lo F + 4096, ac_s1 F)] in
    forall (MU45 : munch W45 m4 m5),
    forall (WM45 : wmono psegs m4 m5),
    forall (MI5 : mem_inv psegs m5),
    forall (RT5 : RtCellsA.rt_cellsA m5),
    forall (ST5 : stk psegs m5 (ac_lo F + 4096) (ac_s1 F)),
    forall (SZ5 : stk_shz0 psegs m5 (ac_s1 F) ZdStmt2A.GETDICT_STACK_A),
    forall (SREP5 : ZdRepA.srep_defA m5 L4 HA pv z ds),
    forall (LP5 : rw_cells psegs m5 (ac_fr F + 160) [C4 (if rcv =? Z_OK then wz (ZIface.zlength dd) else wz 0)]),
    forall (DLEN : ZIface.zlength dd <= 32768),
    forall (DBYTES : Forall (λ b : Z, 0 <= b < 256) dd),
    forall (junk' : list byte),
    forall (DP5 : rw_cells psegs m5 (A3 + 16) [CB (length dd) (to_bytes dd); CB (Z.to_nat (32768 - ZIface.zlength dd)) junk']),
    forall (DJ45 : ∀ A n : Z, A + n <= A3 + 16 ∨ A3 + 16 + 32768 <= A → A + n <= ac_fr F + 160 ∨ ac_fr F + 164 <= A → A + n <= ac_lo F + 4096 ∨ ac_s1 F <= A → disjoint_from W45 A n),
    forall (WA45 : warmLA F W45 [(A3 + 16, A3 + 16 + 32768)]),
    forall (SI45 : scr_ivsA LA4 [(A3 + 16, A3 + 16 + 32768)]),
    forall (ST5F : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (SO5 : stdout_file m5 (psa_so s1')),
    forall (SZ5F : stk_shz0 psegs m5 (ac_sp F) ARM_STACK_A),
    forall (j3' : list byte),
    forall (J3m : rw_cells psegs m5 (A3 + 16) [CB ((32768)%nat) j3']),
    forall (SCR5 : scratch_okA m5 d1 LA4),
    forall (V5 : VAT psegs m5 (V_A F) c1),
    ExecF.evtF psegs RNG1 (λ ms' : machine_state, ImplA.implMDA RNG1 ((znote psa_so set_so_psa (DslBytes.s "def_getdict rc=" ++ sdecZ rcv ++ DslBytes.s " n=" ++ udecZ (zlength dd) ++ nl);;; (if (rcv =? Z_OK) && (zlength dd <=? Z.of_N SC_DICT) then zreport psa_so set_so_psa (DslBytes.s "  dict") rcv dd;;; keepD (amallocD RESV) afreeD K_RAW dd else ret ());;; ret (rc_okZ rcv)) d1) s1' (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 7 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0) ms') (MS (mkR (wz A_A07_walk.A_GD_RET_GET) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0' t1' t2' s0 (wz (ac_s1 F)) (wz rcv) a1' a2' a3' a4' a5' a6' a7' s2 (wz (ac_fr F + 160)) (wz (Z.of_N 7)) s5 (wz SHB) (wz (ac_fr F ≫ 3 + SHB)) (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3' t4' t5' t6') FR1 (ret_pc (wz A_A07_walk.A_GD_RET_GET)) fc5 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV flo fhi AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cf INF VSZ SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR AOKs AL AH RM1 RM2 RM3 ESPn WVA FKF FS AMB SHE FWIN FBL FSH SHR S1R FSZw FLO REST0 j4 DL0 SH0 FW7 FW1 LW7 LW1 slot hnv z ds d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR23 DI1 MF1 WV23 PVR SLT HNR NTH1 PWS1 MF1' FP1 RDL1 RSH1 RS96_1 RS440_1 RIMG1 RFS1 KX03 REST3 DL3 SH3 LA3 LBL3 errv3 MO3 SCR3 HP3 LR3 SO3 MI3 STK3 T1 T2 T3 T4 W13 GE rcv dd EGD C96 m4 PNZ MU34 WM34 MI4 SH4 DL4 MC4 PR34 FRC4 REST4 LA4 LBL4 errv4 MO4 V4 REL4 WF4 CH4 SCR4 HP4 LR4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 SPC4 STK4 AUX4 RT4 SZS4 SW4 SZV4 GS4 VH4 PEN4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCI SCO SCD SCW J1 J2 J3 BF IN3 IN1 IN2 IN3L IN1L IN2L D3F B3K D1F B1K D2F B2K B3L B1L B2L IN3B IN1B IN2B HA zp zA zn INzb EPV ZSZ L4 SRZ INzbL DZF ZBK INzbB ZBL LBK4 ND4 NE3Z NB3 DZ3 NE13 NE23 D13 D23 U20 MAP4 C520 C464 STL4 STH4 STa STL4' FSTK1 FSTKS1 FIMG1 FIMGS1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc5 m5 FRM5 RCR W45 MU45 WM45 MI5 RT5 ST5 SZ5 SREP5 LP5 DLEN DBYTES junk' DP5 DJ45 WA45 SI45 ST5F SO5 SZ5F j3' J3m SCR5 V5.
    (* r2 (         ): as in arm7_A, give lia the value of ShadowA.shadow_of AddrA.img_hi *)
    let v := eval vm_compute in (ShadowA.shadow_of AddrA.img_hi) in
      change (ShadowA.shadow_of AddrA.img_hi) with v in SHR.
    assert (MC5 : MemInvAc LIB hp AI glob_shzA F RNG1 d1 s1' m5 c1).
    { apply (A_minvA.minvc_close_armLA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG1 d1 d1 s1' s1' m4 m5 W45 [(A3 + 16, A3 + 16 + 32768)] c1 c1 LA4 LBL4 errv4 MO4 AOKs MU45 WM45 WA45 SI45);
        [ exact MI5 | exact ST5F | exact SO5 | reflexivity | exact SZ5F | exact SCR5 | exact V5 | exact REL4 | exact WF4
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PR45 : presFA AI F (winArmA F) m4 m5)
      by exact (A_minvA.presF_armLA AI F RNG1 s1' LA4 LBL4 m4 m5 W45 [(A3 + 16, A3 + 16 + 32768)] HP4 AOKs MU45 WM45 WA45 SI45).
    (* ---- the cells after the call ---- *)
    assert (KX45 : forall a, (ac_fr F + 32 <= a < ac_fr F + 160 \/ ac_fr F + 164 <= a < ac_fr F + 480
                              \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> m5 (Mem.wa a) = m4 (Mem.wa a)).
    { intros a Ha. apply MU45. rewrite Mem.wa_unsigned by (clear - Ha FBL SHR AH; lia).
      subst W45. cbn [outside]. clear - Ha D3F B3K FSH FS FBL SHR S1R. unfold box7 in *. repeat split; try exact I; lia. }
    assert (REST5 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m5) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 128 4 16 m4 m5 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST4); intros a Ha; apply KX45; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
    assert (SH5 : rw_cells psegs m5 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH4|]. intros a Ha. apply KX45. right; right. cbn in Ha. lia. }
    assert (FRC5 : rw_cells psegs m5 (ac_s1 F) (flo ++ C8 hv :: fhi)).
    { eapply rw_cells_transport; [exact FRC4| exact MU45| exact WM45|]. rewrite FSZw.
      apply DJ45; clear - B3L FBL S1R; lia. }
    assert (CD5 : rw_cells psegs m5 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
    { eapply rw_cells_transport; [exact SCD| exact MU45| exact WM45|]. rewrite cs8_7. apply DJ45; clear - B3L FBL S1R AL; lia. }
    (* dlen = |dd| on both outcomes (dd = [] on an error) *)
    assert (DL0' : 0 <= zlength dd) by (zl7; lia).
    assert (LP5' : rw_cells psegs m5 (ac_fr F + 160) [C4 (wz (zlength dd))]).
    { revert LP5. match goal with |- context [if ?cnd then _ else _] => destruct cnd eqn:E end; intros LP5; [exact LP5|].
      apply Z.eqb_neq in E. rewrite (getdict_err_nil7 _ _ _ EGD E). exact LP5. }
    pose proof (mf_out_bytes _ _ _ MF1') as OBm.
    assert (OB1 : d_out_bytes d1 + 239 < 2^63)
      by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - OBm RM3; lia).
    (* ==== gdA_s3: n = dlen ; s2 = rc ; dsl_note(V, "def_getdict rc=%d n=%u\n", rc, n) ==== *)
    eapply (A_A07_walk.gdA_s3 FR1 fc5 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m5 (zlength dd) (wz rcv));
      [ zl7; lia | exact AMB | exact LP5' | exact RDL1 |].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG1 d1 s1' m5 c1 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_getdict_rc
                (getdict_line7A rcv (zlength dd))
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u (zlength dd)]
                A_A07_walk.A_FMT_def_getdictA (ac_s1 F) []);
        [ exact AOKs | exact FP1 | exact MC5 | exact SMF0 | exact SMF3
        | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app];
          refine (conj _ (conj _ I)); cbn [A_nsiteS.arg_staticA];
          [ split; [exact RCR| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
                               apply mod64_mod32_7A]
          | split; [zl7; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64);
                              rewrite mod64_mod32_7A;
                              apply Z.mod_small; zl7; lia] ]
        | unfold getdict_line7A, nl;
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A7_zlines.zline_def_getdict; [exact RCR| zl7; lia]
        | vm_compute; reflexivity
        | apply getdict_line7A_len
        | apply getdict_line7A_bytes
        | exact OB1
        | exact FRM5 ]. }
    cbv beta. intros [uN d6] sN RNG6 ms6 [FPLE6 NP6].
    destruct NP6 as (n0 & n1 & n2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & n3 & n4 & n5 & n6 & FR6 & fc6 & m6
                     & -> & FRM6 & ED6 & MC6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED6, MC6 |- *. subst d6.
    set (line7 := getdict_line7A rcv (zlength dd)) in *.
    change (A_nsiteS.vnote_dA true line7 d1) with (vnote_d true line7 d1) in *.
    set (d6 := vnote_d true line7 d1) in *.
    pose proof (getdict_line7A_len rcv (zlength dd)) as LL7.
    fold line7 in LL7.
    assert (PC1 : d_pc d1 <= d_fe d1)
      by (pose proof (mf_pc _ _ _ MF1') as X1; pose proof (mf_fe _ _ _ MF1') as X2; clear - X1 X2; lia).
    assert (MF6 : mf 7 d d6).
    { replace 7 with (6 + 1) by reflexivity.
      eapply mf_trans; [exact MF1'| exact (vnote_d_mf true line7 d1 ltac:(lia) PC1)| lia| lia]. }
    assert (DI6 : dinv d6) by exact (vnote_d_dinv true line7 d1 ltac:(lia) OB1 DI1).
    assert (FPLE06 : fpk (ac_L F) RNG RNG6)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE6]).
    assert (FP6 : fpA F RNG6)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG6 RNG _ _ m AOKs HP FPLE6 FP1).
    destruct (gd_rngs7 F RNG6 AOK ESP FP6) as (RDL6 & RSH6 & RS96_6 & RS440_6 & RIMG6 & RFS6).
    (* ---- at m6: the locals (the note keeps the callers' frames), target_run's frame (at or above sp) ---- *)
    assert (KX56 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m6 (Mem.wa a) = m5 (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m5 m6 a AOKs PR56 Ha)).
    assert (REST6 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m6) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 128 4 16 m5 m6 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST5); intros a Ha; apply KX56; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
    assert (DL6 : rw_cells psegs m6 (ac_fr F + 160) [C4 (wz (zlength dd))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact LP5'|]. intros a Ha. apply KX56. left. cbn in Ha. lia. }
    assert (SH6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH5|]. intros a Ha. apply KX56. right. cbn in Ha. lia. }
    assert (FRC6 : rw_cells psegs m6 (ac_s1 F) (flo ++ C8 hv :: fhi)).
    { eapply A_hsiteA.rw_cells_agreeA; [exact FRC5|]. intros a Ha. rewrite FSZw in Ha. apply KP56. clear - Ha S1R. lia. }
    destruct (gd_slots7 m6 _ _ _ _ _ _ FRC6) as (_ & C440_6).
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
    (* r2 (         ): the walk (A_A07_walk) takes the sc_dict cell as rw_cells, as r2's scratch_okA states it *)
    assert (CD6 : rw_cells psegs m6 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
    { eapply rw_cells_transport; [exact CD5| exact MU56| exact WM56|]. apply NWD; cbn; lia. }
    (* ==== gdA_s5: rc != 0 -> + 0x1164 | (rc = 0, n <= 32768) dsl_report(V, "  dict", 0, sc_dict, n) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A07_walk.gdA_s5 FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 rcv (zlength dd) (A3 + 16));
      [ exact RCR | zl7; lia | clear - B3L AH; lia | exact AMB | clear - S1R; lia | clear - S1R; lia
      | exact DL6 | exact C440_6 | exact CD6 | exact RDL6 | exact RS440_6 | exact RIMG6 | | ].
    + (* ===== rc != Z_OK: no report, LIBERR; s6 = 1, dlen's scope ends, the clamp entry ===== *)
      intros R1.
      eapply (A_A07_walk.gdA_t6c FR6 fc6 (ac_s1 F) (V_A F) (ac_fr F) _ RNG6 m6 rcv (Z_to_bv 8 4));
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
      assert (REST7 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m7)
        by exact (A_inllwA.loc_rest_lwA F 128 4 16 m6 m7 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU67 LW1 REST6).
      assert (DL7 : rw_cells psegs m7 (ac_fr F + 160) [C4 (wz (zlength dd))]).
      { eapply rw_cells_transport; [exact DL6| exact MU67| exact WM67|]. cbn [disjoint_from cells_size csize].
        fold (shadow_of (ac_fr F)). clear - FSH. unfold box7 in *. split; [lia| exact I]. }
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG6 7%N 1 d d6 sN T X hv sn st h2 fsv m m7); [lia|].
      eapply (gd_endR7 F RNG RNG6 d d6 sN m m7 _ T X hv sn st h2 fsv 7);
        [ exact FPLE06 | exact FP6 | exact ESP | exact AOK | exact MC7 | exact FRC7
        | exact (afk_join7 F m7 _ REST7 DL7 SH7)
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
      { pose proof (C8_det7 m6 _ _ _ SCD6 (proj1 CD6)) as E. apply (f_equal bv_unsigned) in E.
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
      destruct (slice_any7 _ _ _ _ m6 _ _ _ (A3 + 16) (zlength dd) HP6 IN36B SA1 SA2 DL0' SA4 SA5) as (SZd & Rd & Rds).
      pose proof (mf_out_bytes _ _ _ MF6) as OB6m.
      assert (OB6 : d_out_bytes d6 + 239 < 2^63) by (unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - OB6m RM3; lia).
      (* ==== dsl_report(V, "  dict", 0, sc_dict, n) (A_rsiteS, REPORT) ==== *)
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (REPORT F RNG6 d6 sN m6 _ (DslBytes.s "  dict"%string) dd A_A07_walk.A_W_dictA (A3 + 16) 0 (ac_s1 F) (wz 0));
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
      assert (MF7 : mf 8 d d7).
      { replace 8 with (7 + 1) by reflexivity.
        eapply mf_trans; [exact MF6| exact (vnote_d_mf true line8 d6 ltac:(zl7; exact (proj2 LL8)) PC6)| lia| lia]. }
      assert (DI7 : dinv d7) by exact (vnote_d_dinv true line8 d6 ltac:(zl7; exact (proj2 LL8)) OB6 DI6).
      assert (PC7 : d_pc d7 <= d_fe d7)
        by (pose proof (mf_pc _ _ _ MF7) as X1; pose proof (mf_fe _ _ _ MF7) as X2; clear - X1 X2; lia).
      assert (PG7 : d_prog d7 = d_prog d) by exact (mf_prog _ _ _ MF7).
      assert (FPLE07 : fpk (ac_L F) RNG RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE06| exact FPLE7]).
      assert (FP7 : fpA F RNG7)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG6 RNG7 RNG _ _ m AOKs HP FPLE7 FP6).
      destruct (gd_rngs7 F RNG7 AOK ESP FP7) as (RDL7 & RSH7 & RS96_7 & RS440_7 & RIMG7 & RFS7).
      (* ---- at m7: the locals (the report's note keeps the callers' frames), the frame, sc_dict's pointer, dd ---- *)
      assert (KX67 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m7 (Mem.wa a) = m6 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m6 m7 a AOKs PR67 Ha)).
      assert (REST7 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m7) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 128 4 16 m6 m7 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST6); intros a Ha; apply KX67; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
      assert (DL7 : rw_cells psegs m7 (ac_fr F + 160) [C4 (wz (zlength dd))]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact DL6|]. intros a Ha. apply KX67. left. cbn in Ha. lia. }
      assert (SH7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH6|]. intros a Ha. apply KX67. right. cbn in Ha. lia. }
      assert (FRC7 : rw_cells psegs m7 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply A_hsiteA.rw_cells_agreeA; [exact FRC6|]. intros a Ha. rewrite FSZw in Ha. apply KP67. clear - Ha S1R. lia. }
      (* r2 (         ): rw_cells for the walk's gdA_s6, as CD6 *)
      assert (CD7 : rw_cells psegs m7 AddrA.d_sc_dict [C8 (wz (A3 + 16))]).
      { eapply rw_cells_transport; [exact SCD6| exact MU67| exact WM67|]. apply NWD; cbn; lia. }
      assert (DB7 : bytes_at psegs m7 (A3 + 16) (to_bytes dd)).
      { eapply bytes_at_transport; [exact DB6| exact MU67|]. unfold to_bytes; rewrite length_map. exact NWB. }
      (* ==== gdA_s6: keep's arguments ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A_A07_walk.gdA_s6 FR7 fc7 (ac_s1 F) (V_A F) (ac_fr F) _ RNG7 m7 (zlength dd) (A3 + 16));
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
      { pose proof (C8_det7 m7 _ _ _ SCD7 (proj1 CD7)) as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by (clear - B3L B3K'' B3T'' AH; lia). clear - E; lia. }
      subst B3. clear B3K''.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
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
          | unfold A_A07_walk.A_GD_RET_KEEP; rewrite unsigned_lit by (cbn; lia); reflexivity
          | exact FRM7 ]. }
      cbv beta. intros [[] d8] sK RNG8 ms8 [FPLE8 KP8]. cbv beta iota delta [A_ksiteS.keepA_postA] in KP8.
      destruct KP8 as (ra8 & t08 & t18 & t28 & a08 & a18 & a28 & a38 & a48 & a58 & a68 & a78 & t38 & t48 & t58 & t68 & FR8 & fc8
                       & m8 & c8 & -> & FRM8 & MC8 & FRC8 & PR78 & DI8 & MF78 & WR8).
      cbn [snd] in MC8, DI8, MF78.
      (* ==== ret (rc_okZ 0): s6 = 0, dlen's scope ends, the clamp entry ==== *)
      apply A_hsiteA.implMDA_retD'.
      replace (ret_pc (wz A_A07_walk.A_GD_RET_KEEP)) with (wz A_A07_walk.A_GD_RET_KEEP) by (apply bv_eq; vm_compute; reflexivity).
      assert (KX78 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                       m8 (Mem.wa a) = m7 (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m7 m8 a AOKs PR78 Ha)).
      assert (REST8 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m8) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 128 4 16 m7 m8 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST7); intros a Ha; apply KX78; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
      assert (DL8 : rw_cells psegs m8 (ac_fr F + 160) [C4 (wz (zlength dd))]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact DL7|]. intros a Ha. apply KX78. left. cbn in Ha. lia. }
      assert (SH8 : rw_cells psegs m8 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact SH7|]. intros a Ha. apply KX78. right. cbn in Ha. lia. }
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG8 d8 sK m8 c8) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _).
      assert (FPLE08 : fpk (ac_L F) RNG RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE07| exact FPLE8]).
      assert (FP8 : fpA F RNG8)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG7 RNG8 RNG _ _ m AOKs HP FPLE8 FP7).
      destruct (gd_rngs7 F RNG8 AOK ESP FP8) as (RDL8 & RSH8 & RS96_8 & RS440_8 & RIMG8 & RFS8).
      eapply (A_A07_walk.gdA_t6c FR8 fc8 (ac_s1 F) (V_A F) (ac_fr F) _ RNG8 m8 0 (Z_to_bv 8 4));
        [ lia | exact AMB | exact MI8 | exact SH8 | exact RSH8 | ].
      intros m9 MU89 WM89 MI9 SH9. cbn [Z.eqb].
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH9.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG8 d8 sK m8 m9 c8 LA8 LBL8 errv8 _ AOKs MO8 MU89 WM89 MI9 FW1) as [MC9 PR89].
      assert (FRC9 : rw_cells psegs m9 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply rw_cells_transport; [exact FRC8| exact MU89| exact WM89|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW1); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR S1R; lia. }
      assert (REST9 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m9)
        by exact (A_inllwA.loc_rest_lwA F 128 4 16 m8 m9 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU89 LW1 REST8).
      assert (DL9 : rw_cells psegs m9 (ac_fr F + 160) [C4 (wz (zlength dd))]).
      { eapply rw_cells_transport; [exact DL8| exact MU89| exact WM89|]. cbn [disjoint_from cells_size csize].
        fold (shadow_of (ac_fr F)). clear - FSH. unfold box7 in *. split; [lia| exact I]. }
      assert (MF8 : mf 8 d d8).
      { replace 8 with (8 + 0) by reflexivity. eapply mf_trans; [exact MF7| exact (ATopKitA.mf_of_mfA _ _ _ MF78)| lia| lia]. }
      change (rc_okZ 0) with 0.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG8 7%N 0 d d8 sK T X hv sn st h2 fsv m m9); [lia|].
      eapply (gd_endR7 F RNG RNG8 d d8 sK m m9 c8 T X hv sn st h2 fsv 8);
        [ exact FPLE08 | exact FP8 | exact ESP | exact AOK | exact MC9 | exact FRC9
        | exact (afk_join7 F m9 _ REST9 DL9 SH9)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR23| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [exact PR34|];
          eapply (ASpPres.presFA_trans AI F); [exact PR45|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR56| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR67| exact WVA]|];
          eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR78| exact WVA]| exact PR89]
        | exact DI8 | exact MF8 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM8 ].
  Qed.

  Theorem arm7_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 7%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 7%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 7%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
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
    assert (AMB : amem_rng (ac_fr F) 512) by (apply (amem_of_ablk7 _ _ FKF); lia).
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
    (* r2 (         ): the relabel wrote the 11-15 literal as ShadowA.shadow_of AddrA.img_hi; give lia its value *)
    let v := eval vm_compute in (ShadowA.shadow_of AddrA.img_hi) in change (ShadowA.shadow_of AddrA.img_hi) with v in SHR.
    (* r2 (         ): the stack room as ARM_STACK_A - A_TRF_SIZE (a size, not an address; 11-15 wrote the number) *)
    assert (S1R : ac_lo F + (ARM_STACK_A - A_TRF_SIZE) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
      by (unfold ARM_STACK_A, A_TRF_SIZE in *; clear - ALO ALS AAB AB47 ESPn AL; lia).
    unfold ARM_STACK_A, A_TRF_SIZE in S1R.
    box7 FWIN.
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 7%N d) with (zstepD 7%N d).
    rewrite Z7. unfold ZArmsGen.op_def_getdict_r2.
    (* ---- target_run's frame, split at the out slot (the form the sites take) ---- *)
    unfold aframeA, aframe_cells in AF.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FLO : Z.of_nat (cells_size flo) = 568) by reflexivity.
    (* ---- the arms' locals, split at dlen and its shadow byte ---- *)
    destruct (A_inllwA.afk_splitA F m 128 4 16 (-8) ltac:(unfold A_FK_LOCSZ; lia) eq_refl AK)
      as (REST0 & (j4 & DL0) & SH0).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 128) with (ac_fr F + 160) in DL0 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 16) with (shadow_of (ac_fr F) + 20) in SH0 by lia.
    (* the two stores of gdA_s2a and the one of gdA_t68 as local-write pieces (A_inllwA.lw_piecesA), and as pieces
       the rest of the locals rides (A_inllwA.loc_rest_lwA) *)
    assert (FW7 : A_inllwA.lw_piecesA F
                    [(Z.shiftr (ac_fr F) 3 + SHB + 20, Z.shiftr (ac_fr F) 3 + SHB + 21); (ac_fr F + 160, ac_fr F + 164)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia|].
      apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
    assert (FW1 : A_inllwA.lw_piecesA F [(Z.shiftr (ac_fr F) 3 + SHB + 20, Z.shiftr (ac_fr F) 3 + SHB + 21)]).
    { unfold A_inllwA.lw_piecesA, A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF.
      apply Forall_cons; [cbn [fst snd]; unfold shadow_of; right; lia| apply Forall_nil]. }
    assert (LW7 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 128 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (128 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 16 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 16))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(Z.shiftr (ac_fr F) 3 + SHB + 20, Z.shiftr (ac_fr F) 3 + SHB + 21); (ac_fr F + 160, ac_fr F + 164)]).
    { change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    assert (LW1 : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 128 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (128 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 16 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 16))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE))
              [(Z.shiftr (ac_fr F) 3 + SHB + 20, Z.shiftr (ac_fr F) 3 + SHB + 21)]).
    { change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)). unfold A_FK_LOC.
      repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
    (* ==== gdA_s1: a0 = V ; a1 = NULL ; jal want_def ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 7%N) with A_A07_walk.A_GD_ENTRY.
    eapply (A_A07_walk.gdA_s1 FR fc (ac_s1 F) (V_A F) (ac_fr F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== w <- want_def (WSITE, hn = 0) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { (* r2 (         ,     ): one sentence per premise (the 11-15 `eapply ..; [ .. ]` was one 2.9 s u sentence) *)
      eapply (WSITE F RNG d s m c LA LBL errv 0 (ac_s1 F) flo fhi hv).
      - exact AOKs.
      - exact FP.
      - exact MO0.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      - unfold A_d2wStmt.D2W_FREE_RAS.
        repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]]|]). apply Forall_nil.
      - exact PLP.
      - exact ROOM.
      - exact ARS.
      - exact AF.
      - rewrite (FSZw hv). lia.
      - clear - FLO ESPn. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A. lia.
      - left. reflexivity.
      - unfold A_A07_walk.A_GD_RET_WD. rewrite unsigned_lit by (cbn; lia). reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR23 & DI1 & MF1 & WV23 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    destruct (gd_rngs7 F RNG1 AOK ESP FP1) as (RDL1 & RSH1 & RS96_1 & RS440_1 & RIMG1 & RFS1).
    (* ---- the locals at m3: the want_def site keeps the callers' frames, target_run's fake frame among them ---- *)
    assert (KX03 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m3 (Mem.wa a) = m (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m m3 a AOKs PR23 Ha)).
    assert (REST3 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m3) by (apply (A_inllwA.loc_rest_agreeA (ac_fr F) 128 4 16 m m3 ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) REST0); intros a Ha; apply KX03; unfold A_FK_LOC, A_FK_LOCSZ in Ha; lia).
    assert (DL3 : rw_cells psegs m3 (ac_fr F + 160) [CB 4 j4]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact DL0|]. intros a Ha. apply KX03. left. cbn in Ha. lia. }
    assert (SH3 : rw_cells psegs m3 (shadow_of (ac_fr F) + 20) [C1 (Z_to_bv 8 (-8))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SH0|]. intros a Ha. apply KX03. right. cbn in Ha. lia. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (_ & _ & _ & _ & SCR3 & HP3 & LR3 & _ & SO3 & _ & _ & _ & _ & _ & _ & _ & MI3 & STK3 & _).
    fold (LBa F LA3 LBL3) in HP3.
    (* ---- the model: t <- zget ---- *)
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    destruct w as [[[[slot hnv] z] ds]|].
    2: { (* ======== no stream: SKIP ======== *)
      destruct WR as (-> & HV0). specialize (HV0 eq_refl). subst hv'.
      destruct (gd_slots7 m3 _ _ _ _ _ _ FRC3) as (C96 & _).
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A07_walk.gdA_s2a FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m3 0 (Z_to_bv 8 (-8)) j4);
        [ lia | exact AMB | exact MI3 | exact SH3 | exact DL3
        | exact RSH1 | exact RDL1 | | intros m' X0; exfalso; apply X0; reflexivity ].   (* r2: &dlen = s8 = FB + 160 from arm_regsA, no frame slot *)
      intros m4 _ MU34 WM34 MI4 SH4 DL4.
      eapply (A_A07_walk.gdA_t70 FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 (Z_to_bv 8 4));
        [ exact AMB | exact MI4 | exact SH4 | exact RSH1 | ].
      intros m5 MU45 WM45 MI5 SH5.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH5.
      assert (MU35 : munch [(Z.shiftr (ac_fr F) 3 + SHB + 20, Z.shiftr (ac_fr F) 3 + SHB + 21); (ac_fr F + 160, ac_fr F + 164)] m3 m5).
      { eapply munch_trans; [exact MU34|]. exact (munch_w1 m4 m5 _ _ MU45). }
      pose proof (wmono_trans psegs _ _ _ WM34 WM45) as WM35.
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG1 d1 s1' m3 m5 c1 LA3 LBL3 errv3 _ AOKs MO3 MU35 WM35 MI5 FW7) as [MC5 PR35].
      assert (FRC5 : rw_cells psegs m5 (ac_s1 F) (flo ++ C8 hv :: fhi)).
      { eapply rw_cells_transport; [exact FRC3| exact MU35| exact WM35|]. rewrite FSZw.
        apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW7); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; lia. }
      assert (REST5 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m5)
        by exact (A_inllwA.loc_rest_lwA F 128 4 16 m3 m5 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU35 LW7 REST3).
      assert (DL5 : rw_cells psegs m5 (ac_fr F + 160) [C4 (wz 0)]).
      { eapply rw_cells_transport; [exact DL4| exact MU45| exact WM45|]. cbn [disjoint_from cells_size csize].
        fold (shadow_of (ac_fr F)). clear - FSH. split; [lia| exact I]. }
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 7%N DSL_SKIP d d1 s1' T X hv sn st h2 fsv m m5);
        [unfold DSL_SKIP; lia|].
      eapply (gd_endR7 F RNG RNG1 d d1 s1' m m5 c1 T X hv sn st h2 fsv 6);
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC5 | exact FRC5
        | exact (afk_join7 F m5 _ REST5 DL5 SH5)
        | eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR23| exact WVA]| exact PR35]
        | exact DI1 | exact MF1' | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the sc_dict test (the scratch layer has it); patch 13x's test is FALSE ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HV). cbn [Z.eqb] in HV. subst hv'.
    pose proof SCR3 as (T1 & T2 & T3 & T4 & _). rewrite T3. cbn [negb]. cbv beta iota.
    destruct (gd_slot7 m3 d1 (pws c1) LA3 LBL3 slot hnv z ds pv LR3 SLT NTH1 PWS1) as (HA3 & zb3 & _ & _ & _ & SRZ3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdNoGuardU.rdi_win13_false ds z (ATopKitA.srep_defA_rdiA _ _ _ _ _ _ SRZ3)) as W13.
    cbv beta iota.   (* edition 3: op_def_getdict_r2 has no `if dslp_win13 ds`; W13 / GE stay (arm7_tail7 takes them) *)
    assert (GE : ds_strstart ds + ds_lookahead ds <= ds_high_water ds)
      by (pose proof W13 as X0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.dslp_win13 in X0;
          apply Z.ltb_ge in X0; exact X0).
    clear HA3 zb3 SRZ3.
    destruct (DeflateApi2.deflateGetDictionary_m ds) as [rcv dd] eqn:EGD. cbv beta iota.
    (* ==== gdA_s2a: dlen's scope starts ==== *)
    destruct (gd_slots7 m3 _ _ _ _ _ _ FRC3) as (C96 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A07_walk.gdA_s2a FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m3 pv (Z_to_bv 8 (-8)) j4);
      [ lia | exact AMB | exact MI3 | exact SH3 | exact DL3
      | exact RSH1 | exact RDL1 | intros m' X0; exfalso; lia | ].   (* r2: &dlen = s8 = FB + 160 from arm_regsA *)
    intros m4 PNZ MU34 WM34 MI4 SH4 DL4.
    change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in SH4.
    destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG1 d1 s1' m3 m4 c1 LA3 LBL3 errv3 _ AOKs MO3 MU34 WM34 MI4 FW7) as [MC4 PR34].
    assert (FRC4 : rw_cells psegs m4 (ac_s1 F) (flo ++ C8 hv :: fhi)).
    { eapply rw_cells_transport; [exact FRC3| exact MU34| exact WM34|]. rewrite FSZw.
      apply (A_inllwA.lw_pieces_disjoint F _ _ _ FW7); right; unfold V_A, A_V_OFF, A_FK_LSH_HI; lia. }
    assert (REST4 : A_inllwA.loc_restA (ac_fr F) 128 4 16 m4)
      by exact (A_inllwA.loc_rest_lwA F 128 4 16 m3 m4 _ AOKs ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) MU34 LW7 REST3).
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
    destruct (gd_slot7 m4 d1 (pws c1) LA4 LBL4 slot hnv z ds pv LR4 SLT NTH1 PWS1) as (HA & zb & INzb & EPV & ZSZ & SRZ).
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
    assert (U20 : u8ro psegs m4 (shadow_of (ac_fr F) + 20) [Z_to_bv 8 4]).
    { pose proof SH4 as [[_ B20] _]. cbn [cells_bytes cbytes] in B20. rewrite app_nil_r in B20. exact B20. }
    pose proof (gd_shmap7 (ac_fr F) m4 _ ltac:(lia) REST4 SH4) as MAP4.
    destruct (gd_slots7 m4 _ _ _ _ _ _ FRC4) as (C520 & C464).   (* r2: &dlen at 520, sc_dict's base at 464 *)
    (* the free stack for the call: [ac_lo + 4096, s1) *)
    destruct (stk_split psegs m4 (ac_lo F) (ac_s1 F) (ac_sp F) STK4 ltac:(lia)) as [STL4 STH4].
    destruct (stk_split psegs m4 (ac_lo F) (ac_lo F + 4096) (ac_s1 F) STL4 ltac:(lia)) as [STa STL4'].
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & _).
    (* ==== gdA_s2b: sc_dict's pointer (nonzero), deflateGetDictionary(s, sc_dict, &dlen) ==== *)
    eapply (A_A07_walk.gdA_s2b FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 pv (A3 + 16));
      [ lia | lia | lia | exact C464 | exact C520 | exact SCD | exact RS440_1 | exact RS96_1 | exact RIMG1 | ].
      (* r2 order: slot 464 (RS440_1 = the rng of S1 + 464), slot 520 (RS96_1 = S1 + 520), then sc_dict *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (GETD RNG1 L4 HA m4 FR1 fc1) with (lo := ac_lo F + 4096) (dcap := 32768) (jl := wz 0) (junk := j3).
      - exact SRZ.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact MI4|]. split; [exact RT4|]. split; [exact STL4'|]. split; [lia|].
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
        split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
        split.
        + unfold stk_shz0 in *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m4 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZS4]; unfold ARM_STACK_A in *; lia.
        + split; [unfold A_A07_walk.A_GD_RET_GET; rewrite unsigned_lit by (cbn; lia); reflexivity| exact FRM1].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        constructor; [right; cbn [fst snd]; lia|].
        eapply Forall_impl; [| apply (blk_ivls_below7 L4 _ (ac_lo F + 4096))]; [intros iv X0; right; exact X0|].
        intros b blk Hb.
        destruct (BF blk ltac:(apply in_or_app; right; apply in_or_app; right; exact (LBK4 b blk Hb))) as (_ & X0).
        unfold ab3_addr, ab3_size in X0. clear - X0 S1R AL. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_fpA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact RIMG1|].
        split; [exact FIMGS1|].
        split.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A; lia. }
        split.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m4 zp zA zn P n HP4 INzbB); lia.
        + intros b blk Hb HL. pose proof (LBK4 b blk HL) as HbL.
          pose proof (In_LBa_l F LA4 LBL4 blk ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL)) as INBk.
          destruct blk as [[bp bA] bn]. unfold to_ablock in INBk. cbn [fst snd] in INBk |- *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m4 bp bA bn P n HP4 INBk); lia.
      - exact J3.
      - lia.
      - clear - B3L. lia.
      - exact DL4.
      - clear - FR32. Z.div_mod_to_equations. lia.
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
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
        eapply (A_ksiteA.blk_factsK AI _ _ _ _ m4 p3 A3 32784 P n HP4 IN3B); lia.
      - exact (dlen_slice7 RNG1 m4 (ac_fr F) FR32 AMB U20 MAP4 RDL1 RFS1).
      - exact GE. }
    cbv beta. intros ms5 PO5. rewrite EGD in PO5. cbv beta iota in PO5.
    destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc5 & m5 & -> & FRM5
                     & RCR & MU45 & WM45 & MI5 & RT5 & ST5 & SZ5 & SREP5 & LP5 & DLEN & DBYTES & junk' & DP5).
    rewrite (unsigned_lit (ac_s1 F)) in MU45, ST5, SZ5 by lia.
    cbn [app] in MU45.
    (* ---- the invariant after the call: ONE close over the call's write set (sc_dict's payload, dlen, the free
            stack), A_minvA r3's second footprint ---- *)
    set (W45 := [(A3 + 16, A3 + 16 + 32768); (ac_fr F + 160, ac_fr F + 160 + 4); (ac_lo F + 4096, ac_s1 F)]) in *.
    assert (DJ45 : forall A n, (A + n <= A3 + 16 \/ A3 + 16 + 32768 <= A) -> (A + n <= ac_fr F + 160 \/ ac_fr F + 164 <= A) ->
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
    destruct (CB2_merge7 m5 (A3 + 16) _ _ _ _ 32768 DP5) as (j3' & J3m).
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (zl7; lia).
      assert (E32 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity). rewrite E32. zl7. lia. }
    assert (SCR5 : scratch_okA m5 d1 LA4).
    { unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3'. split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact SCI| exact MU45| exact WM45|]; rewrite cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact SCO| exact MU45| exact WM45|]; rewrite cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact SCD| exact MU45| exact WM45|]; rewrite cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact SCW| exact MU45| exact WM45|]; rewrite cs8_7; apply DJ45; clear - B3L FBL S1R AL; lia|].
      split; [eapply rw_cells_transport; [exact J1| exact MU45| exact WM45|]; rewrite cs8192_7; apply DJ45;
              clear - D13 D1F B1L S1R FS; unfold box7 in *; lia|].
      split; [eapply rw_cells_transport; [exact J2| exact MU45| exact WM45|]; rewrite cs16384_7; apply DJ45;
              clear - D23 D2F B2L S1R FS; unfold box7 in *; lia|].
      exact J3m. }
    assert (V5 : VAT psegs m5 (V_A F) c1).
    { unfold VAT in V4 |- *. eapply rw_cells_transport; [exact V4| exact MU45| exact WM45|]. rewrite vcells_size.
      apply DJ45; unfold V_A, A_V_OFF, VSIZE; clear - D3F FS FBL S1R; unfold box7 in *; lia. }
    (* r2 (         ,     ): the rest is arm7_tail7 (above) *)
    exact (arm7_tail7 F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF AK DI ROOM PLP BOK BLE BSK NB0 ARS FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cf INF VSZ SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR AOKs AL AH RM1 RM2 RM3 ESPn WVA FKF FS AMB SHE FWIN FBL FSH SHR S1R FSZw FLO REST0 j4 DL0 SH0 FW7 FW1 LW7 LW1 slot hnv z ds d1 s1' RNG1 FPLE1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 m3 c1 pv FRM1 MC3 FRC3 PR23 DI1 MF1 WV23 PVR SLT HNR NTH1 PWS1 MF1' FP1 RDL1 RSH1 RS96_1 RS440_1 RIMG1 RFS1 KX03 REST3 DL3 SH3 LA3 LBL3 errv3 MO3 SCR3 HP3 LR3 SO3 MI3 STK3 T1 T2 T3 T4 W13 GE rcv dd EGD C96 m4 PNZ MU34 WM34 MI4 SH4 DL4 MC4 PR34 FRC4 REST4 LA4 LBL4 errv4 MO4 V4 REL4 WF4 CH4 SCR4 HP4 LR4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 SPC4 STK4 AUX4 RT4 SZS4 SW4 SZV4 GS4 VH4 PEN4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCI SCO SCD SCW J1 J2 J3 BF IN3 IN1 IN2 IN3L IN1L IN2L D3F B3K D1F B1K D2F B2K B3L B1L B2L IN3B IN1B IN2B HA zp zA zn INzb EPV ZSZ SRZ INzbL DZF ZBK INzbB ZBL LBK4 ND4 NE3Z NB3 DZ3 NE13 NE23 D13 D23 U20 MAP4 C520 C464 STL4 STH4 STa STL4' FSTK1 FSTKS1 FIMG1 FIMGS1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc5 m5 FRM5 RCR MU45 WM45 MI5 RT5 ST5 SZ5 SREP5 LP5 DLEN DBYTES junk' DP5 DJ45 WA45 SI45 ST5F SO5 SZ5F j3' J3m SCR5 V5).
  Qed.

  (** the two forms the machine record asks, by the contract's own lifts *)
  Theorem arm7_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 7%N.
  Proof. apply arm_stmtAx_of. exact arm7_A. Qed.
  Theorem arm7_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 7%N.
  Proof. apply arm_stmtAxT_of. exact arm7_Ax. Qed.
End Arm7A.

(** ===== THE ROW:                 edition 2 (RA-1 instance), in        RA-2's bundle form, lifted by     ===== *)
Section A07Inst.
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

  (** the op's equation (as the core's Z7; edition 3: the r2 arm, met by reflexivity at the instance) *)
  Hypothesis Z7 : zstepD 7%N = ZArmsGen.op_def_getdict_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** RA-2: the two law bundles, at the instance *)
  Hypothesis RL : LibRepA.rep_lawsA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the site statements (the core's WSITE / NOTE / REPORT / KEEP / GETD, at the instance) *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis GETD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateGetDictionary_stmtA.
  (** the 11-15 top's allocator law HEAPFK (a live heap block lies apart from the fake region); not in RL / LAWS *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPi L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** the budget lift's two pure model facts for op 7 (   ; the composition discharges them) *)
  Hypothesis BK7 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 7%N.
  Hypothesis BKK7 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 7%N.

  Theorem A_A07_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A07.A_A07_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A07.A_A07_stmt.
    pose proof (LibRepAP.LIB_LAWS_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA RL) as LL.
    destruct LAWS as [LSF LFF LGS LFILE LBUF LRSEG LBUFH LDSLC LERRNO LGOT LSTDC LAUXV LSSP].
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK7| exact BKK7].
    apply ArmStmtAS.arm_stmtAxTS_of.
    eapply arm7_AxT.
    all: first [ exact Z7 | exact WSITE | exact NOTE | exact REPORT | exact KEEP | exact GETD | exact HEAPFK
               | exact (LibRepA.ll_frameA _ _ LL) | exact (LibRepA.ll_vmA _ _ LL)
               | exact LGS | exact LFILE | exact LBUF
               | (intros; split; intros HS; exact HS) ].
  Qed.
End A07Inst.
