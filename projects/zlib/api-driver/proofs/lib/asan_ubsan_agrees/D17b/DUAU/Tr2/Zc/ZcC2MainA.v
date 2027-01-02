(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2MainA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   CHANGES: AddrAU.o_z_stream__<f> -> AddrAUo.o_z_stream__<f> (           's GAP-1 ruling, the same values).
   Statements (compress2z_proofA, compress2_proofA, compress_proofA and the kit lemmas) as the 11-15 text.
        (proof-only; file 107 -> 42 s u, every sentence under 2 s): my placed ASan ZcC2MainA's speed edits word
   for word (disj_pick, the EXT cells' bounds, the clear-list side goals, cbn before EDD's reflexivity; tools/
                and                ), and its Qed cut REGENERATED on AU: c2m_failA / c2m_exitA as Section
   lemmas over the AU proof's own context at the two cut points (Show dumps,                   , AddrAU names;
                  ), proof lines unchanged; the theorems' closed types are the same before and after the cut
   (Set Printing All Check, round ma2). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 43 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (7 patches). compress2 at zlib's own hooks, whole (the composition of the entry, the deflate loop, the epilogue and the wrap over my laid compress2 walks and the hook statements taken as Section hypotheses, as the template has them); FIRST PASS on the both image: the template's text but for its Requires and the whole-image constants the draft tool rewrites. *)
(* unit-d            (ZC on ASan, W1 top): compress2_stmtA from the walks (ZcC2TopA1 / A5, ZcC2LoopA1 / A2) and the
   callee contracts as Section hypotheses: W2 deflateInit2_zcA, W3 deflateEnd_hkA, W4 deflate_hkA, the runtime's
   stack_malloc_2 / release / flag laws, __asan_memset. The model as on U (DU/Zc/ZcC2MainU): the whole run's ghost
   (ZLogCompress.compress2_run), the table carried from empty (ZcLiftA.zliftD_tblA), ONE zliftD from two at
   deflateInit2_m's return (ZcLiftA.zliftD_seqA). IN PROGRESS.
   r2 (unit-d           , ZcStmtA r4): *destLen in a live fake frame of FK, not a heap block; the loop's exit reads its
   shadow byte through the keeps (KM1, c2_memA's fk_keep_out) and its writability through the growth facts.
   r3 (            , zc item 1,          ): W4 is deflate_hkA r1 (ZdDeflW4A.deflate_hkA1 at HKA_ZC; ZcDeflA1 proves it
   from W4's run). The loop ZcC2LoopA3 r1 takes four more facts, given here: lb_ablk of its heap list (heap blocks by
   AI_block, fake frames by the flag law inside the fake region, which HFAKE now also places in one ablk, as
   ZcU2MainA's HFAKE does), the two buffers' heap blocks (zc_cbufsA r3), and the z_stream's slice at the loop's entry
   memory (its zero shadow and the frame's writable shadow from c2_to_dinit, kept by W2 and the cursor stores).
   r4 (            , zc item 3; unit-d's YES       ): DINIT (ZcHkStmtA.deflateInit2_zcA r2) takes the z_stream's
   slice at its entry memory; built here (SLZ0) as the loop's is, by ZcDeflA1K.slice_of_frameZ.
   r5 (            ,       ): DINIT (ZcHkStmtA r3) takes vp in the image; vp is compress.c's version string.
   Release path (          ,               ): deflateInit2_'s and deflateEnd's posts give AFpZone.fpk; the stack, the
   image, F's frame and the fake region (one ablk, HFAKE) and their shadows cross it by ZcC2KeepA's rng_fpk_* kit.
   zlib 1.4 (              ,           ): the body is compress2_z's; compress2 and compress are 32-byte wrappers
   (ZcC2WrapA). The walk proves the INNER statement ZcC2WrapA.compress2z_stmtA (stack budget ZC_STACK_Z = 65472; the
   length cell is the wrapper's frame word at sp, dlc = sp); compress2_proofA / compress_proofA follow by
   ZcC2WrapA.compress2_of_z / compress_of_z. The 1.4 walks swap two roles: s6 = source, the frame word FA + 24 = dest;
   at the exit *destLen = next_out - dest (the cursors' next_out; total_out is that length by ZLogCompress.ci_tot). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2LoopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2LoopA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2CurA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2LoopA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2WrapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Cells CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflA1K.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               (as ZcU2MainA): a structural disjunct pick for `H : P |- .. \/ P \/ ..` goals (tauto took 4.0 s on
   them): find H's statement as a node of the goal's disjunction tree; else split H and pick each case; tauto last. *)
Local Ltac disj_any H := first [ exact H | (left; disj_any H) | (right; disj_any H) ].
Local Ltac disj_pick H := first [ disj_any H | (destruct H as [H|H]; [disj_pick H | disj_pick H]) | tauto ].

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

(** allocations then their frees in reverse order free only what was allocated (U's ZcC2MainU.frees_ok_lifo) *)
Lemma frees_ok_lifoA : forall (es tail : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev) (I : list N), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.allocs_only es ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcLift.frees_ok (es ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.frees_of es ++ tail) I <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcLift.frees_ok tail I.
Proof.
  induction es as [|e es IH]; intros tail I HA; [reflexivity|].
  inversion HA as [|e0 es0 He HA']; subst.
  destruct e as [b r| tk| b]; [| | destruct He].
  - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.frees_of ZcLift.frees_ok]. rewrite <- app_assoc.
    rewrite (IH ([ZF b] ++ tail) (b :: I) HA'). cbn [app ZcLift.frees_ok ZcLift.nrem]. rewrite N.eqb_refl.
    split; [intros [_ H]; exact H| intros H; split; [left; reflexivity| exact H]].
  - cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.frees_of ZcLift.frees_ok]. exact (IH tail I HA').
Qed.

(** compress2's parameters pass deflateInit2_'s check (U's ZcC2MainU.di_bad_c2) *)
Lemma di_bad_c2A : forall level, -1 <= level <= 9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad level OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MAX_WBITS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.DEF_MEM_LEVEL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFAULT_STRATEGY = false.
Proof.
  intros level H. unfold di_bad, di_chk, di_level.
  destruct (Z.eqb_spec level Z_DEFAULT_COMPRESSION) as [E|E]; [reflexivity|].
  replace (level <? 0) with false by (symmetry; apply Z.ltb_ge; unfold Z_DEFAULT_COMPRESSION in E; lia).
  replace (9 <? level) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

(** a client address stays one for a larger block list *)
Lemma aclient_addr_mono : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} CI (LB1 LB2 : list AB.ablock) SP x,
  (forall b, In b LB1 -> In b LB2) -> AM.aclient_addr CI LB1 SP x -> AM.aclient_addr CI LB2 SP x.
Proof.
  intros rc CI LB1 LB2 SP x HL H. unfold AM.aclient_addr, AB.in_block, AB.in_fake in *.
  destruct H as [H|[H|[(b & Hb & H)|(a' & Ha' & ->)]]].
  - left; exact H.
  - right; left; exact H.
  - right; right; left. exists b. split; [apply HL; exact Hb| exact H].
  - right; right; right. exists a'. split; [|reflexivity].
    destruct Ha' as [X|[X|(c & A & n & Hin & X)]]; [left; exact X| right; left; exact X| right; right].
    exists c, A, n. split; [apply HL; exact Hin| exact X].
Qed.

(** image cells across a run whose writes lie above the image *)
Lemma img_cells_agreeA : forall (m m' : mem) W A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' ->
  (forall A n, 0 <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges W A n) ->
  0 <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros m m' W A cs H AG IMG HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegs _ m m'); [exact H| exact AG|].
  intros x Hx. apply (IMG A (Z.of_nat (Lib.Cells.cells_size cs)) HA0 HAn). lia.
Qed.

Lemma aef_cells_agreeA : forall (m m' : mem) (d : DS) W, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' ->
  (forall A n, 0 <= A -> A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges W A n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d.
Proof.
  intros m m' d W AEF AG IMG.
  assert (EPB : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
    by (vm_compute; repeat split; discriminate).
  destruct AEF as (A1 & A2 & A3 & (rest & Hr & A4)).
  assert (B1 := img_cells_agreeA m m' W _ _ A1 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B2 := img_cells_agreeA m m' W _ _ A2 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B3 := img_cells_agreeA m m' W _ _ A3 AG IMG ltac:(lia) ltac:(cbn; lia)).
  (*               (as ZcMainKitA): the EXT cells' bounds from EPB alone; the 4096-byte cell's size by change, not cbn
     (cbn on the unary nat 4096: 3.1 s u) *)
  assert (B4 := img_cells_agreeA m m' W _ _ A4 AG IMG ltac:(first [ (clear - EPB; lia) | idtac "FB1-L146"; lia ])
                  ltac:(first [ (clear - EPB Hr; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                              | idtac "FB2-L146"; (cbn; lia) ])).
  exact (conj B1 (conj B2 (conj B3 (ex_intro _ rest (conj Hr B4))))).
Qed.

(**          's cells read the D-state's schedule, counter and configuration only (U's                        ) *)
Lemma aef_cells_eqdA : forall (m : mem) (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d'.
Proof. intros m d d' H E1 E2 E3. unfold aef_cells in *. rewrite E1, E2, E3. exact H. Qed.

(** compress2's save area as the release reads it: the saved registers of the entry file *)
Lemma c2_saved_regs : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA1.c2_saved ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra ra ra ra) (Z_to_bv 5 r).
Proof.
  intros. unfold ZcC2EntA1.c2_saved in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [inversion H; subst; reflexivity|]). destruct H.
Qed.

Lemma nodup_app_disj : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> List.In x l1 -> List.In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  inversion ND as [|? ? NI ND']; subst. destruct H1 as [E|H1].
  - subst. apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.

(** writability carried address by address *)
Lemma wr_at_pw : forall (m m' : mem) A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A n ->
  (forall x : word, A <= bv_unsigned x < A + n -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m x <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' x <> None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply K; [rewrite Mem.wa_unsigned by lia; lia| exact (H i Hi)].
Qed.

Lemma wr_at_subA : forall (m : mem) A n A' n', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A n -> A <= A' -> A' + n' <= A + n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) LA LB. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.

(** an 8-byte cell from its writability and a value read *)
Lemma rw8_of_wrA : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 8 v ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 v)].
Proof.
  intros m a v W C. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

(** bytes carried address by address *)
Lemma bytes_at_pwA : forall (m m' : mem) A bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A bs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (length bs) -> m' x = m x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A bs.
Proof.
  intros m m' A bs H K. pose proof H as (H0 & H1 & _).
  eapply (ShadowKitA.bytes_at_agree psegs _ m m');
    [exact H| exact (ZcC2KeepA.agree_of_pw m m' A (Z.of_nat (length bs)) H0 ltac:(lia) H1 K)|].
  intros i Hi Hin. cbn [in_franges] in Hin. lia.
Qed.

(** the stream's new blocks lie in the heap band *)
Lemma nl_boundsA : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (AI : AM.AMallocIface) L RNG st (LBk : list AB.ablock) (m : mem)
    (NL : list ablk3) x,
  AM.AHEAP AI L RNG st LBk m -> (forall blk, In blk NL -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x ->
  AB.AIMG_HI <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ (x < AB.KLS \/ 0x10007fff8000 <= x).
Proof.
  intros rc AI L RNG st LBk m NL x HA HNL. induction NL as [|blk NL' IH]; cbn [map in_franges]; [intros []|].
  intros [H|H]; [| exact (IH (fun b Hb => HNL b (or_intror Hb)) H)].
  pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HA (HNL blk (or_introl eq_refl))) as (B1 & _ & B3).
  destruct blk as [[pb Ab] kb].
  pose proof (AM.AI_block AI _ _ _ _ _ pb Ab kb HA (HNL _ (or_introl eq_refl))) as (_ & (BK & _) & _).
  unfold AB.ablk in BK. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in B1, B3, H. lia.
Qed.

(** a byte of a block of the list that is none of the stream's new blocks is in none of their ranges *)
Lemma nl_apartA : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (AI : AM.AMallocIface) L RNG st (LBk : list AB.ablock) (m : mem)
    (NL : list ablk3) (B : AB.ablock) x,
  AM.AHEAP AI L RNG st LBk m -> In B LBk ->
  (forall blk, In blk NL -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk <> B) ->
  AB.ab_addr B <= x < AB.ab_addr B + AB.ab_size B ->
  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x.
Proof.
  intros rc AI L RNG st LBk m NL B x HA IN HNL Hx. induction NL as [|blk NL' IH]; cbn [map in_franges]; [intros []|].
  intros [H|H]; [| exact (IH (fun b Hb => HNL b (or_intror Hb)) H)].
  destruct (HNL blk (or_introl eq_refl)) as (INb & NEb).
  pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INb IN NEb) as D.
  destruct blk as [[pb Ab] kb]. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in D, H. lia.
Qed.

Lemma lbk_sub : forall (LB LBL : list ablk3) (FK : list AB.ablock) b,
  In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK) -> In b (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK).
Proof.
  intros LB LBL FK b H. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left| right; exact H].
  rewrite map_app. apply in_or_app. left. exact H.
Qed.

(** a heap block of the list that is none of the stream's new blocks lies outside what the loop writes: the z_stream
    (in the fake frame), the new blocks, the fake region and its shadow, deflate's stack window *)
Lemma hblk_outA : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (AI : AM.AMallocIface) L RNG st (LBk : list AB.ablock) (m : mem) p A k
    (NL : list ablk3) F FA lo x,
  AM.AHEAP AI L RNG st LBk m -> In (AB.mkABlock (AB.ABHeap p) A k) LBk ->
  (forall blk, In blk NL -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk <> AB.mkABlock (AB.ABHeap p) A k) ->
  (A + k <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= A) ->
  AB.al_fake L <= F -> F + 256 <= AB.al_fake L + AF.FAKESZ -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A <= FA -> A <= x < A + k ->
  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x
  /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) x /\ ~ (FA - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A <= x < FA).
Proof.
  intros rc AI L RNG st LBk m p A k NL F FA lo x HA IN HNL HF FL1 FL2 DAF ATL LOD Hx.
  pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ HA IN) as (_ & (BK & _ & BT & _) & _).
  unfold AB.ablk, AB.AIMG_HI, AB.KLS in BK.
  split; [| split].
  - cbn [in_franges]. intros [H|H]; [clear - H Hx HF FL1 FL2; lia|].
    revert H HNL. induction NL as [|blk NL' IH]; intros H HNL; cbn [map in_franges] in H; [exact H|].
    destruct H as [H|H]; [| exact (IH H (fun b Hb => HNL b (or_intror Hb)))].
    destruct (HNL blk (or_introl eq_refl)) as (INb & NEb).
    pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INb IN NEb) as D.
    destruct blk as [[pb Ab] kb]. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in D, H.
    clear - D H Hx. lia.
  - unfold FrameA.fake_out. cbn [in_franges]. unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    clear - Hx HF BK BT DAF. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
  - unfold ZcDeflStmtA.DEFL_STACK_A in *. clear - Hx BT ATL LOD. lia.
Qed.

Section MainA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 2.
  Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis DINIT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.deflateInit2_zcA AI RESV.
  Hypothesis DEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.deflateEnd_hkA AI RESV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc.
  Hypothesis DEF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.deflate_hkA1 AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC.
  (* FrameShA r3's frame_hb_a (                ): a heap block lies apart from the whole fake region *)
  Hypothesis HHB : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= A.
  (* the fake region is application memory, 8-aligned (an instance fact; ZcStmtA r3 item 1 otherwise); r3: and one
     ablk (ZcU2MainA's HFAKE: AFake_iface.afake_geom's, FrameShA.frame_geo_AI_of at the instance) *)
  Hypothesis HFAKE : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0 /\ AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ).

  (*               Qed cut (      the theorem below had one slow Qed): pieces of its proof as Section lemmas over
     the context at each cut, statements from Show dumps (                   ); proof lines unchanged *)
  Lemma c2m_failA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src dlen level : Z)
      (inb : list Z)
      (junk : list byte)
      (AH : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m),
    let SP : Z := bv_unsigned sp in
    forall (STK : stk psegs m lo SP)
      (ATL : ATOP + 4096 <= lo)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 65472)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RLS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (DSTC : rw_cells psegs m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DLC : rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)])
      (D8 : dlc mod 8 = 0)
      (CDST : ZcStmtA.zc_clientA AI LB FK SP (dst - 1) (dlen + 1))
      (CDLC : ZcStmtA.zc_clientA AI LB FK SP dlc 8)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (DSTI : AddrAU.img_hi <= dst - 1)
      (DLCI : AddrAU.img_hi <= dlc)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (DAM : amem_rng dlc 8)
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0)
      (F : Z)
      (M : mem),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcC2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcC2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcC2TopA1.AB.al_fake L + ZcC2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (FLW : rw_cells psegs M (F + 248) [C8 (Z_to_bv 64 (ZcC2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 0)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (AF1 : AddrAU.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (HHI' : 17594333495296 <= lo)
      (LOSP' : lo + 65472 <= SP)
      (UFA : bv_unsigned (zw FA) = FA)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ)),
    let Q1 : option deflate_state * ZRet * DS -> PStateA -> footprint -> machine_state -> Prop := ZcHkStmtA.d2z_postA AI (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp (zw SP) (zw FA) (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) lo (F + 32) M in
    let QT : Z * list Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen') := r.1 in ZcC2WrapA.zc_postK AI ZcC2WrapA.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0 rcv out dlen' 0 (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    forall (r1 : ZRet)
      (d1 : DS)
      (sF : PStateA)
      (RNGF : footprint)
      (msF : machine_state)
      (POSTF : Q1 (None, r1, d1) sF RNGF msF),
    implMDA RNGF (zliftD (amallocD RESV) afreeD req_zc G0 (fun _ : zhooks zghost => sret (zr_rc r1, [], 0)) d1) sF QT msF.
  Proof.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src dlen level inb junk AH SP STK ATL SPT SP16 SZ RA2 RLO RLS DSTC DL DLC D8 CDST CDLC AP2 DSTI DLCI DST47 DLC47 DAM DAF DA8 F M FA HA1 F0 F64 ABK FIN1 FIN2 SV FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB3 RF1 RF2 Q1 QT r1 d1 sF RNGF msF POSTF.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      unfold Q1, ZcHkStmtA.d2z_postA in POSTF. cbv beta iota zeta in POSTF.
      destruct POSTF as (FPL & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                         & fc' & m' & nb & NL & -> & FRM' & ED1 & TK1 & IDB & NDB & LBR1 & HP2 & SO2 & AEF2 & MI2 & RT2
                         & ERR2 & ST2 & SZ2 & KP2 & WR2 & TT2 & DC2 & CK2 & RCB & RCN & -> & ->).
      rewrite UFA in ST2, SZ2, KP2. rewrite SB3 in TK1.
      apply ZcLiftA.zliftD_retA.
      replace (ret_pc (zw ZcC2EntA3.pcz_c2di_ret)) with (zw ZcC2LoopA1.pcz_c2di_r)
        by (apply bv_eq; vm_compute; reflexivity).
      set (rcv := zr_rc r1) in *.
      assert (RC64 : 0 <= rcv mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
      assert (RCNZ : rcv mod 2 ^ 64 <> 0) by (unfold Z_OK in RCN; clear - RCB RCN; Z.div_mod_to_equations; lia).
      assert (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK
                     /\ 0 <= RERRNO_A) by (vm_compute; repeat split; discriminate).
      assert (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP) by (clear - FIN1 FIN2 AF1 AF2; unfold AF.FAKESZ in *; lia).
      (* ---- deflateInit2_ refused: to the release (+0x1c4 .. +0x284) ---- *)
      destruct (@ZcC2LoopA1.c2_fail (OP.mkFP FR' fc') RNGF m'
                  (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 rcv) a1' a2' a3'
                       a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32))
                       (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6')
                  (rcv mod 2 ^ 64) ltac:(rewrite zw_mod; reflexivity) RC64 RCNZ) as (R' & MSF & FRF).
      rewrite !BK.mkst_MS in MSF.
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGF _ _ MSF)
                    ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR'.
      cbn [ms_regs MS] in RFR'.
      (* ---- what deflateInit2_ kept ---- *)
      assert (HP3 : AHEAPa L RNGF (psa_m sF) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) m').
      { eapply (AM.AI_perm AI); [| exact HP2]. rewrite !app_nil_r. apply Permutation_sym, Permutation_middle. }
      assert (KDR : forall A n, AddrAU.img_hi <= A -> (A + n <= F + 32 \/ F + 144 <= A) ->
                      (forall a, A <= a < A + n ->
                         AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a) ->
                      forall x : word, A <= bv_unsigned x < A + n -> m' x = M x).
      { intros A n HAi HSi HCi x Hx. rewrite <- (zw_u x).
        refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) (HCi _ Hx) _)).
        (*                the range facts and the image cells' bounds alone first (2.5 s u in the cut lemma) *)
        unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA.
        first [ (clear - HAi HSi Hx EPB2; lia) | idtac "FB28-L413"; lia ]. }
      assert (FRC : forall a, F <= a < F + 256 ->
                      AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a).
      { intros y Hy. right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
        cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. lia. }
      assert (FLW' : rw_cells psegs m' (F + 248) [C8 (Z_to_bv 64 (AF.fflag L 2 F))]).
      { (*               (as ZcU2MainA): each side goal from its own facts first (1.7 s u) *)
        apply (ZcC2KeepA.rw_cells_keep_pw M m');
          [first [ (clear - FB; lia) | idtac "FB29-L419"; lia ] | first [ (cbn; clear - FB AHi; lia) | idtac "FB30-L419"; (cbn; lia) ]
          | | exact FLW].
        intros x Hx. cbn in Hx.
        apply (KDR (F + 248) 8);
          [first [ (clear - FB; lia) | idtac "FB31-L420"; lia ] | first [ (right; clear - FB; lia) | idtac "FB32-L420"; lia ]
          | intros y Hy; apply FRC; first [ (clear - Hy; lia) | idtac "FB33-L420"; lia ]
          | first [ (clear - Hx; lia) | idtac "FB34-L420"; lia ] ]. }
      assert (SV' : forall r o, In (r, o) ZcC2EntA1.c2_saved ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs m' (bv_unsigned sp - ZcKitA.ZC_SAVE + o) 8
                  (bv_unsigned (getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 ra ra ra ra) (Z_to_bv 5 r)))).
      { intros r o Hro. pose proof (ZcC2EntA4.c2_saved_off r o Hro) as Ho.
        rewrite <- (c2_saved_regs ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level)
                      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r o Hro).
        (*               (as ZcU2MainA): every side goal from its own facts first (2.8 / 2.1 s u) *)
        apply (ZcC2TopA1.cell_keep_pw M m');
          [first [ (change (bv_unsigned sp) with SP; clear - Ho LOSP' HHI'; unfold ZcKitA.ZC_SAVE; lia)
                 | idtac "FB13-L556"; (unfold ZcKitA.ZC_SAVE; lia) ]
          |first [ (change (bv_unsigned sp) with SP; clear - Ho SPT Ly3; unfold ZcKitA.ZC_SAVE; lia)
                 | idtac "FB14-L556"; (unfold ZcKitA.ZC_SAVE; lia) ]
          | | exact (SV r o Hro)].
        intros x Hx. unfold ZcKitA.ZC_SAVE in Hx.
        apply (KDR (SP - 104) 104);
          [first [ (clear - FB ATL LOSP'; lia) | idtac "FB15-L557"; lia ]
          |first [ (right; clear - FB ATL LOSP'; lia) | idtac "FB16-L557"; lia ]
          |intros y Hy; left; first [ (clear - Hy Fa1 SPT Ly3; lia) | idtac "FB17-L557"; lia ]
          |first [ (change (bv_unsigned sp) with SP in Hx; clear - Hx Ho; lia) | idtac "FB18-L557"; lia ] ]. }
      assert (WF' : forall x : word, F <= bv_unsigned x < F + 8 -> m' x <> None).
      { intros x Hx.
        rewrite (KDR F 8 ltac:(first [ (clear - FB; lia) | idtac "FB19-L559"; lia ])
                         ltac:(first [ (left; clear - FB; lia) | idtac "FB20-L559"; lia ])
                         ltac:(intros y Hy; apply FRC; first [ (clear - Hy; lia) | idtac "FB21-L559"; lia ]) x Hx).
        apply FMP. first [ (clear - Hx; lia) | idtac "FB22-L559"; lia ]. }
      assert (EZ : ZcC2EntA2.zfsh F = shadow_of F) by (rewrite ShadowSym.shadow_of_div; reflexivity).
      assert (WS' : forall x : word, ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> m' x <> None).
      { intros x Hx.
        assert (NZ : Z.of_nat (nshz F 256) = 32).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - F64 F0. Z.div_mod_to_equations. lia. }
        assert (MX : M x <> None).
        { unfold ShadowWrA.shw in SWF. rewrite NZ in SWF.
          exact (ZdDeflRepA.mapped_of_wr_atA M _ 32 SWF ltac:(right; rewrite <- EZ; unfold ZcC2EntA2.zfsh;
                   change (2 ^ 3) with 8; clear - F0; Z.div_mod_to_equations; lia) x ltac:(rewrite <- EZ; exact Hx)). }
        rewrite <- (zw_u x). rewrite <- (zw_u x) in MX.
        intros EN0. apply MX. rewrite <- EN0. symmetry.
        refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _)).
        - right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
          split; [| symmetry; apply AM.shad_unshad].
          right. right. exists 2, F, (AF.fk_fsize 2). split; [apply in_or_app; right; left; reflexivity|].
          rewrite ZcC2TopA1.fk_fsize2. unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *. change (2 ^ 3) with 8 in Hx.
          clear - Hx F64. Z.div_mod_to_equations. lia.
        - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. unfold ZcC2EntA2.zfsh in Hx. change (2 ^ 3) with 8 in Hx.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
          clear - Hx DAF' FIN1 FIN2 EPB2. Z.div_mod_to_equations. lia. }
      (* ---- the release and the epilogue (+0x284 ..) ---- *)
      (* release path: deflateInit2_'s fpk; the stack and F's frame and shadow are zone-apart by numbers *)
      assert (RSP : rng RNGF (bv_unsigned sp - 160) 160).
      { apply (ZcC2KeepA.rng_fpk_atop L RNG RNGF _ _ FPL); [clear - LOSP' SPT ATL; lia|].
        apply (rng_sub _ _ _ _ _ RLO); clear - LOSP' SPT; lia. }
      assert (RFF : rng RNGF F 256).
      { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGF _ _ FPL); [exact ABK|].
        apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
      assert (RFS : rng RNGF (ZcC2EntA2.zfsh F) 32).
      { apply (ZcC2KeepA.rng_fpk_fake L RNG RNGF _ _ FPL);
          [clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
           rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
          |clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
           rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
        apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
          unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      pose proof (ZcC2TopA5.c2_release AI FREL FFA L RNGF (psa_m sF) (map to_ablock (LB ++ LBL) ++ FK) m' R' FR' fc'
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (rcv mod 2 ^ 64) RFR'
                    (eq_trans (FRF 8%bv) (zw_u sp)) (eq_trans (FRF 10%bv) (eq_sym (zw_mod rcv)))
                    (FRF 25%bv) (FRF 26%bv) (FRF 18%bv)
                    (FRF 3%bv) (FRF 4%bv)
                    ltac:(clear - LOSP' HHI' SPT Ly3; lia) SP16 RA2 RC64 HP3 F0 F64 ABK
                    ltac:(clear - FB ATL LOSP'; lia) ltac:(clear - ATL LOSP'; lia)
                    ltac:(clear - HHI' LOSP' SPT Ly3; unfold amem_rng, SHB, HIGHMEM_LO; lia)
                    FLW' SV' MI2 RT2 WF' WS' RSP RFF RFS) as REL.
      destruct REL as (ms2 & MS2 & Q2).
      exists ms2. split; [eapply mstepsF_trans; [exact MSF| exact MS2]|].
      destruct Q2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                      & m'' & -> & HP4 & AG4 & G4 & MI4 & RT4).
      destruct (FFA L RNGF (psa_m sF) _ m' 2 F (AF.fk_fsize 2) HP3 (or_introl eq_refl))
        as (_ & _ & _ & FLtop & _ & _ & FLbnd & _ & _).
      assert (IMGR : forall A n, 0 <= A -> A + n <= AddrAU.img_hi ->
                       disj_franges [(F, 8); (ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] A n).
      { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
        clear - Hx Hin FB FLbnd AF1 HA0 HAn F0. Z.div_mod_to_equations. lia. }
      (* ---- every client byte of the caller off *destLen,          's tick and errno: kept ---- *)
      assert (KM : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                     ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) -> ~ (RERRNO_A <= a < RERRNO_A + 4) ->
                     m'' (Z_to_bv 64 a) = M (Z_to_bv 64 a)).
      { intros x Hx HC N2 N3.
        rewrite (ZcC2KeepA.c2_keep_rel AI FFA L RNGF (psa_m sF) _ m' m'' SP F x HP3 DAF FIN1 FIN2 F64
                   ltac:(clear - ATL LOSP'; lia) AG4 Hx HC).
        refine (proj1 (KP2 x Hx _ _)).
        - eapply aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA x ltac:(clear - Fa1; lia) HC)].
          intros b Hb. rewrite ?app_nil_r. apply in_app_or in Hb. apply in_or_app.
          destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb].
        - intros [Y|[Y|Y]]; [| exact (N2 Y)| exact (N3 Y)].
          unfold LibRepA.fp_strmA in Y.
          apply (proj1 (ZcC2KeepA.frame_notclient AI FFA L RNG (psa_m s) _ M SP F x HA1 DAF FIN1 FIN2 F64
                          ltac:(clear - ATL LOSP'; lia) HC)).
          clear - Y. lia. }
      assert (KALL : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                       ~ (dlc <= a < dlc + 8) -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
                       ~ (RERRNO_A <= a < RERRNO_A + 4) -> m'' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
      { intros x Hx HC N1 N2 N3. rewrite (KM x Hx HC N2 N3).
        exact (ZcC2KeepA.c2_keep_tK AI L RNG (psa_m s) _ m M SP FA lo dlc x 65472 AH DAF AGM' FKK SZ ltac:(clear; lia)
                 SZ1 ATL LOSP'
                 ltac:(clear - SPT Ly3; lia) ltac:(clear - Fa1; lia) Fa2 Hx HC N1). }
      (* the stack window's shadow: the caller's, kept *)
      assert (KSH : forall P n, ATOP <= P -> P mod 8 = 0 -> 0 < n -> P + n <= 2 ^ 47 ->
                      shz0 Segs6a.s6a_segs m P n -> shz0 Segs6a.s6a_segs m'' P n).
      { intros P n HP1 HP8 Hn HPn S.
        apply (ZcC2KeepA.shz0_keep_pw m m'' P n); [| | | exact S].
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - HP1 ALo. Z.div_mod_to_equations. lia.
        - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - HP1 ALo Hn HPn. Z.div_mod_to_equations. lia.
        - intros x Hx. rewrite <- (zw_u x).
          assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47 /\ 2147450880 <= bv_unsigned x
                       < 17594333495296).
          { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *. rewrite !Z.shiftr_div_pow2 in Hx by lia.
            change (2 ^ 3) with 8 in Hx. clear - Hx HP1 HP8 Hn HPn ALo AHi. Z.div_mod_to_equations. lia. }
          apply KALL; [apply OP.u64_range| | | |].
          + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
            split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
          + clear - XB DAM. unfold amem_rng, SHB, HIGHMEM_LO in DAM. lia.
          + clear - XB EPB2. lia.
          + clear - XB EPB2. lia. }
      (* ---- compress2's post ---- *)
      unfold QT. cbv beta iota. unfold ZcC2WrapA.zc_postK.
      split; [exact FPL|].
      exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', FR', fc', m'', junk.
      split; [rewrite zw_mod; reflexivity|].
      split; [exact FRM'|].
      assert (EB : d_blocks d1 = []) by (rewrite ED1; destruct d; reflexivity).
      assert (EDD : sd_blocks d1 (d_blocks d1 ++ d_blocks d) = sd_alloc_n d (d_alloc_n d1)).
      { rewrite EB. rewrite ED1 at 1. destruct d; reflexivity. }
      assert (EA : forall k, d_alloc_n (sd_alloc_n d k) = k) by (intros k; destruct d; reflexivity).
      rewrite EDD, !EA.
      split; [reflexivity|].
      split; [clear - TK1; unfold A_d2wStmt.D2W_TICKS, ZcStmtA.ZC_TICKS_A in *; lia|].
      split; [exact HP4|]. split; [exact SO2|].
      split.
      { apply (aef_cells_eqdA m'' d1); [exact (aef_cells_agreeA m' m'' d1 _ AEF2 AG4 IMGR)| | |].
        all: rewrite ED1; destruct d; reflexivity. }
      split; [exact MI4|]. split; [exact RT4|].
      split.
      { destruct ERR2 as (ev & HE). exists ev.
        exact (img_cells_agreeA m' m'' _ _ _ HE AG4 IMGR ltac:(clear - EPB2; lia) ltac:(cbn; clear - EPB2; lia)). }
      split.
      { assert (STKM : stk psegs M FA SP).
        { pose proof (ZcC2TopA0.stk_growZ m M lo SP SP STK G1 ltac:(clear - HHI'; lia) ltac:(lia)) as (S0 & S1 & S2).
          split; [clear - S0 S1 Fa1 LOSP'; lia|]. split; [clear - S0 S1 Fa1 LOSP'; lia|].
          intros y Hy. apply S2. clear - Hy Fa1 LOSP'. lia. }
        assert (STKm' : stk psegs m' FA SP).
        { apply (ZcC2KeepA.stk_keep_pw M m' FA SP STKM ltac:(clear - FB ATL LOSP' Fa1 HHI'; lia)).
          intros x Hx. apply (KDR FA (SP - FA)); [clear - FB ATL LOSP' Fa1 HHI'; lia| clear - FB ATL LOSP' Fa1; lia
                                                  | intros y Hy; left; clear - Hy SPT Ly3; lia| clear - Hx; lia]. }
        apply (ZcC2TopA0.stk_growZ m' m'' lo SP SP); [| exact G4| clear - HHI'; lia| lia].
        exact (stk_merge psegs m' lo FA SP ST2 STKm' ltac:(clear - Fa1 LOSP'; lia)). }
      split.
      { change ZcC2WrapA.ZC_STACK_Z with 65472. unfold stk_shz0. unfold stk_shz0 in SZ.
        unfold stk_shz0, A_d2wStmt.D2W_STACK_A in SZ2.
        assert (SA : shz0 Segs6a.s6a_segs m (SP - 65472) (FA - 8192 - (SP - 65472))).
        { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
            clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
        assert (SC : shz0 Segs6a.s6a_segs m FA (SP - FA)).
        { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
            clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
        assert (SB : shz0 Segs6a.s6a_segs m'' (FA - 8192) 8192).
        { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ m' m''); [exact AG4| | exact SZ2].
          intros x Hx Hin. cbn [in_franges] in Hin.
          assert (EN : Z.of_nat (nshz (FA - 8192) 8192) = 1024).
          { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI' Fa1; lia). change (2 ^ 3) with 8.
            clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
          rewrite EN in Hx. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by (clear - LOSP' HHI' Fa1; lia).
          change (2 ^ 3) with 8 in Hx. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
          clear - Hx Hin FB FLbnd DAF' FIN1 FIN2 Fa1 LOSP' ATL HHI' F0 SPT Ly3. Z.div_mod_to_equations. lia. }
        assert (E65 : 65472 = (FA - 8192 - (SP - 65472)) + 8192 + (SP - FA)) by lia.
        rewrite E65 at 2.
        apply (ShadowKitA.shz0_app psegs m'' (SP - 65472) (FA - 8192 - (SP - 65472) + 8192) (SP - FA));
          [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| clear - Fa1; lia| clear - SP16; Z.div_mod_to_equations; lia
          | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3; lia| |].
        - apply (ShadowKitA.shz0_app psegs m'' (SP - 65472) (FA - 8192 - (SP - 65472)) 8192);
            [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| lia| clear - SP16; Z.div_mod_to_equations; lia
            | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3 Fa1; lia| |].
          + apply KSH; [clear - LOSP' ATL; lia| clear - SP16; Z.div_mod_to_equations; lia| clear - Fa1 LOSP'; lia
                       | clear - Fa1 SPT Ly3; lia| exact SA].
          + replace (SP - 65472 + (FA - 8192 - (SP - 65472))) with (FA - 8192) by lia. exact SB.
        - replace (SP - 65472 + (FA - 8192 - (SP - 65472) + 8192)) with FA by lia.
          apply KSH; [clear - LOSP' ATL Fa1; lia| clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1; lia
                     | clear - SPT Ly3; lia| exact SC]. }
      split.
      { intros x Hx HC HX.
        assert (E : m'' (Mem.wa x) = m (Mem.wa x)).
        { apply KALL; [exact Hx| exact HC| | |];   (*                disj_pick, not tauto (4.0 s u) *)
            intros Y; apply HX; unfold ZcStmtA.zcXA, A_hookStmt.hook_XA; disj_pick Y. }
        split; [exact E|]. intros W. rewrite (ZcC2KeepA.wview_eqA m m'' _ E). exact W. }
      split; [match goal with |- ?z <= _ => replace z with 0 by reflexivity end; clear - DL; lia|]. split; [constructor|].
      split.
      { apply (ZcC2KeepA.rw_cells_recastA m'' dst [CB (Z.to_nat dlen) junk]).
        - apply (ZcC2KeepA.rw_cells_keep_pw m m''); [clear - DSTI; lia| cbn; clear - DL DST47; lia| | exact DSTC].
          intros x Hx. cbn [Lib.Cells.cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
          rewrite <- (zw_u x). apply KALL; [apply OP.u64_range| | | |].
          + exact (aclient_addr_mono _ _ _ _ _ (lbk_sub LB LBL FK) (CDST (bv_unsigned x) ltac:(clear - Hx; lia))).
          + clear - Hx AP2. lia.
          + clear - Hx EPB2 DSTI. lia.
          + clear - Hx EPB2 DSTI. lia.
        - destruct DSTC as [[W _] _]. match goal with |- context [Z.to_nat (dlen - ?z)] => replace (dlen - z) with dlen by (change z with 0; lia) end.
          exact (conj eq_refl (conj (proj1 W) I)).
        - reflexivity. }
      split.
      { assert (DLM : rw_cells psegs M dlc [C8 (Z_to_bv 64 0)])
          by exact (ZdDeflRepA.rw8_of_cellA m M dlc 0 _ DLC (ShadowKitA.wmono_grow psegs m M G1) CDL).
        apply (ZcC2KeepA.rw_cells_keep_pw M m''); [clear - DLCI; lia| cbn; clear - DLC47; lia| | exact DLM].
        intros x Hx. cbn in Hx. rewrite <- (zw_u x). apply KM; [apply OP.u64_range| | |].
        + exact (aclient_addr_mono _ _ _ _ _ (lbk_sub LB LBL FK) (CDLC (bv_unsigned x) ltac:(clear - Hx; lia))).
        + clear - Hx EPB2 DLCI. lia.
        + clear - Hx EPB2 DLCI. lia. }
      split; [intros C; exfalso; exact (C eq_refl)|].
      split; [exact RCB|]. split; [reflexivity|]. split; [apply Z.le_refl| reflexivity].
  Qed.

  Lemma c2m_exitA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (fc : bv 32)
      (lo dst dlc src dlen level : Z)
      (inb : list Z)
      (junk : list byte)
      (AH : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m)
      (HCI : A_hookStmt.hook_ciA (ZcC2WrapA.AM.aci AI)),
    let SP : Z := bv_unsigned sp in
    forall (STK : stk psegs m lo SP)
      (ATL : ATOP + 4096 <= lo)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 65472)
      (SW : ShadowWrA.stk_shw psegs m SP 65472)
      (TP : tp = Z_to_bv 64 RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FRE : Forall (fun r : Z => In [ABase.AFREE_PC; r] (ABase.al_U L)) AKitDefs.D2W_FREE_RAS)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RLS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (RIM : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (RIS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (INB : bytes_at psegs m src (Stdio.to_bytes inb))
      (INBB : Forall (fun b : Z => 0 <= b < 256) inb)
      (INL : zlength inb < 2 ^ 31)
      (SRC0 : 0 < src)
      (DSTC : rw_cells psegs m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DST0 : 0 < dst)
      (DLC : rw_cells psegs m dlc [C8 (Z_to_bv 64 dlen)])
      (D8 : dlc mod 8 = 0)
      (CSRC : ZcStmtA.zc_clientA AI LB FK SP (src - 1) (zlength inb + 1))
      (CDST : ZcStmtA.zc_clientA AI LB FK SP (dst - 1) (dlen + 1))
      (CDLC : ZcStmtA.zc_clientA AI LB FK SP dlc 8)
      (AP1 : src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (AP3 : dlc + 8 <= src \/ src + zlength inb <= dlc)
      (SRCI : AddrAU.img_hi <= src - 1)
      (DSTI : AddrAU.img_hi <= dst - 1)
      (DLCI : AddrAU.img_hi <= dlc)
      (SRC47 : src + zlength inb <= 2 ^ 47)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (DSZ0 : shz0 psegs m dlc 8)
      (DAM : amem_rng dlc 8)
      (DRNG : rng RNG dlc 8)
      (DRDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1)
      (ps : aptrA)
      (As ks : Z)
      (INs : In (ps, As, ks) LB)
      (Hs1 : As <= src - 1)
      (Hs2 : src + zlength inb <= As + ks)
      (pd : aptrA)
      (Ad kd : Z)
      (INd : In (pd, Ad, kd) LB)
      (Hd1 : Ad <= dst - 1)
      (Hd2 : dst + dlen <= Ad + kd)
      (EDLC : dlc = SP)
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0)
      (DAK : AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ))
      (DLC0 : 0 <= dlc)
      (F : Z)
      (M : mem),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcC2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcC2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcC2TopA1.AB.al_fake L + ZcC2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (C24 : cell Segs6a.s6a_segs M (FA + 24) 8 dst)
      (SZS : shz0 Segs6a.s6a_segs M (F + 32) 112)
      (FLW : rw_cells psegs M (F + 248) [C8 (Z_to_bv 64 (ZcC2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 0)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (AF1 : AddrAU.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (HHI' : 17594333495296 <= lo)
      (LOSP' : lo + 65472 <= SP)
      (UFA : bv_unsigned (zw FA) = FA)
      (SB1 : d_blocks (sd_blocks d []) = [])
      (SB2 : d_sched32 (sd_blocks d []) = d_sched32 d)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (SB4 : d_cfg (sd_blocks d []) = d_cfg d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ))
      (RF3 : rng RNG (ALayout.al_dtls L) 4096),
    let Q1 : option deflate_state * ZRet * DS -> PStateA -> footprint -> machine_state -> Prop := ZcHkStmtA.d2z_postA AI (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp (zw SP) (zw FA) (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) lo (F + 32) M in
    let QT : Z * list Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen') := r.1 in ZcC2WrapA.zc_postK AI ZcC2WrapA.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc 0 rcv out dlen' 0 (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    let SOK : deflate_state := ZLogCompress.sOK (d_alloc_n d) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} level in
    let x0 : c2st := {| c2_s := SOK; c2_z := zr_strm (zret_of_cs (ds_strm SOK) Z_OK); c2_left := dlen; c2_sourceLen := zlength inb; c2_in_pos := 0; c2_avail_in := 0; c2_avail_out := 0; c2_out_rev := []; c2_err := Z_OK |} in
    let X : c2st := compress2_loop (Z.to_nat (dlen + zlength inb + 2)) inb x0 in
    forall (C0 : ZLogCompress.CI (LibInvD.def_blks (ZLogCompress.sOK (d_alloc_n d) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} level)) dlen {| c2_s := ZLogCompress.sOK (d_alloc_n d) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} level; c2_z := zr_strm (zret_of_cs (ds_strm (ZLogCompress.sOK (d_alloc_n d) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} level)) Z_OK); c2_left := dlen; c2_sourceLen := zlength inb; c2_in_pos := 0; c2_avail_in := 0; c2_avail_out := 0; c2_out_rev := []; c2_err := Z_OK |})
      (CX : ZLogCompress.CI (LibInvD.def_blks SOK) dlen X)
      (CHK : deflateStateCheck (c2_s X) = false),
    let RES : Z * list Z * Z := (if c2_err X =? Z_STREAM_END then Z_OK else c2_err X, rev_append (c2_out_rev X) [], zs_total_out (c2_z X)) in
    forall (d1 : DS)
      (sS : PStateA)
      (RNGS : footprint)
      (FPL : AFpZone.fpk L RNG RNGS)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m' : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM' : frm0 fc')
      (ED1 : d1 = sd_alloc_n (sd_blocks (sd_blocks d []) (nb ++ d_blocks (sd_blocks d []))) (d_alloc_n d1))
      (TK1 : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + A_d2wStmt.D2W_TICKS)
      (IDB : forall b : N, In b (map fst nb) -> d_alloc_n (sd_blocks d []) <= Z.of_N b < d_alloc_n d1)
      (NDB : List.NoDup (map fst nb))
      (LBR1 : LibRepA.lbl_relA nb NL),
    let LBk : list ABase.ablock := map to_ablock ((LB ++ LBL) ++ NL ++ []) ++ FKBo 2 F :: FK in
    forall (HP2 : AHEAPa L RNGS (psa_m sS) LBk m')
      (SO2 : psa_so sS = psa_so s)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d1)
      (MI2 : mem_inv psegs m')
      (RT2 : RtCellsA.rt_cellsA m')
      (ERR2 : exists errv' : word, rw_cells psegs m' RERRNO_A [C4 errv'])
      (ST2 : stk psegs m' lo FA)
      (SZ2 : stk_shz0 psegs m' FA A_d2wStmt.D2W_STACK_A)
      (KP2 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a -> ~ ZcHkStmtA.d2zX (F + 32) a -> m' (wa a) = M (wa a) /\ (wview psegs M (wa a) <> None -> wview psegs m' (wa a) <> None))
      (WR2 : wr_at psegs m' (F + 32) A_i2wStmt.ZSTRM_SIZE_A)
      (TT2 : TreesApiF6a.trees_tab_shz m')
      (DC2 : DeflPremA.dcfg_okA m')
      (CK2 : Ck6aStmt.ck_tabs_shz0 m')
      (RCB : - 2 ^ 31 <= zr_rc (zret_of_cs (ds_strm SOK) Z_OK) < 2 ^ 31)
      (RC0 : zr_rc (zret_of_cs (ds_strm SOK) Z_OK) = Z_OK)
      (PERM : Permutation (map fst nb) (LibRepA.def_blksA SOK))
      (SREP : forall HA : Z -> option Z, ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m' (LibRepA.bmapA nb NL) HA (F + 32) (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK)
      (GZ0 : ds_gzhead SOK = 0),
    let IMP : machine_state -> Prop := fun ms' : machine_state => implMDA RNGS (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk : zhooks zghost => sbind (deflateEnd_m hk (c2_s X) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := c2_z X |}) (fun _ : ZRet => sret RES)) d1) sS QT ms' in
    forall (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= RERRNO_A)
      (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP)
      (FRAMEK : forall x : word, FA <= bv_unsigned x < SP -> m' x = M x)
      (FM' : forall x : word, F <= bv_unsigned x < F + 256 -> m' x <> None)
      (C24' : cell Segs6a.s6a_segs m' (FA + 24) 8 dst)
      (RS40 : rng RNGS (F + 32) 40)
      (R24 : rng RNGS (FA + 24) 8)
      (ZIN : 0 <= zlength inb)
      (R1 : bvmap 5 word)
      (M1 : mem)
      (MS1 : mstepsF Segs6a.s6a_segs RNGS (MS (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6') FR' (zw ZcC2LoopA1.pcz_c2di_r) fc' None m' Segs6a.s6a_rom) (MS R1 FR' (zw ZcC2LoopA1.pcz_c2out) fc' None M1 Segs6a.s6a_rom))
      (G22 : PropExec.getr R1 22 = zw ZcC2LoopA1.C2MAXZ)
      (KEEP1 : forall q : reg, SymEx2Tac.reg_in q [11%bv; 22%bv] = false -> PropExec.getr R1 q = PropExec.getr (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6') q)
      (CNI : cell Segs6a.s6a_segs M1 (F + 32) 8 src)
      (CAI : cell Segs6a.s6a_segs M1 (F + 32 + 8) 4 0)
      (CNO : cell Segs6a.s6a_segs M1 (F + 32 + 24) 8 dst)
      (CAO : cell Segs6a.s6a_segs M1 (F + 32 + 32) 4 0)
      (AG1 : agree_out [(F + 32, 12); (F + 32 + 24, 12)] m' M1)
      (GR1 : forall x : word, m' x <> None -> M1 x <> None)
      (RFR1 : RF.rfull R1)
      (NLD : forall q : ablk3, In q (LB ++ LBL) -> forall blk : ablk3, In blk NL -> In (to_ablock blk) LBk /\ to_ablock blk <> to_ablock q)
      (INs' : In {| AB.ab_kind := AB.ABHeap ps; AB.ab_addr := As; AB.ab_size := ks |} LBk)
      (INd' : In {| AB.ab_kind := AB.ABHeap pd; AB.ab_addr := Ad; AB.ab_size := kd |} LBk)
      (Bs1 : ABase.AIMG_HI <= As)
      (Bs3 : As + ks <= ATOP)
      (Bd1 : ABase.AIMG_HI <= Ad)
      (Bd3 : Ad + kd <= ATOP)
      (LOD : lo + ZcDeflStmtA.DEFL_STACK_A <= FA)
      (SRCW : forall y : Z, src - 1 <= y < src + zlength inb -> ~ in_franges (ZcC2LoopA3.WL dst dlen L NL F FA) y)
      (DSTW : forall y : Z, dst - 1 <= y < dst + dlen -> ~ in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (blk.1.2, blk.2)) NL) y /\ ~ in_franges (FrameA.fake_out L) y /\ ~ src - 1 <= y < src + zlength inb)
      (SLS1 : forall mc : mem, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < zlength inb -> ZdStmtA.slice_okA RNGS mc src (zlength inb))
      (SLD1 : forall mc : mem, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < dlen -> ZdStmtA.slice_okA RNGS mc dst dlen)
      (FAKE1 : AF.afake_rng L RNGS /\ amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0)
      (RNG1 : rng RNGS lo (AB.al_top L - lo) /\ rng RNGS (shadow_of lo) (shadow_of (AB.al_top L) - shadow_of lo) /\ rng RNGS AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNGS (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (HHs : As + ks <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= As)
      (HHd : Ad + kd <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= Ad)
      (KM1 : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) -> ~ dlc <= bv_unsigned x < dlc + 8 -> ~ ZcHkStmtA.d2zX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32, 12); (F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x)
      (INB1 : bytes_at psegs M1 src (Stdio.to_bytes inb))
      (FM1 : forall x : word, F <= bv_unsigned x < F + 256 -> M1 x <> None)
      (STW1 : ShadowWrA.stk_shw psegs M1 FA ZcDeflStmtA.DEFL_STACK_A)
      (IH0 : AddrAU.img_hi < 2147450880)
      (WM1 : wmono psegs m' M1)
      (MU1 : munch (A_zallocA.fr_ivs [(F + 32, 12); (F + 32 + 24, 12)]) m' M1)
      (ni0 ai0 no0 ao0 : word)
      (O1 : rw_cells psegs m' (F + 32 + 0) [C8 ni0])
      (O2 : rw_cells psegs m' (F + 32 + 8) [C4 ai0])
      (O3 : rw_cells psegs m' (F + 32 + 24) [C8 no0])
      (O4 : rw_cells psegs m' (F + 32 + 32) [C4 ao0])
      (CUR1 : ZdDeflRepA.zs_cursorsA M1 (F + 32) src 0 dst 0)
      (SR1 : ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) M1 (LibRepA.bmapA nb NL) (fun _ : Z => None) (F + 32) (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK)
      (DST1 : rw_cells psegs M1 dst [CB (Z.to_nat dlen) junk])
      (DS0 : rw_cells psegs M1 dst [CB 0 []])
      (DS1 : rw_cells psegs M1 (dst + Z.of_nat (cells_size [CB 0 []])) [CB (Z.to_nat dlen) junk])
      (MI1' : mem_inv psegs M1)
      (RT1' : RtCellsA.rt_cellsA M1)
      (ST1 : stk psegs M1 lo FA)
      (SZ1' : stk_shz0 psegs M1 FA ZcDeflStmtA.DEFL_STACK_A)
      (HP1 : AHEAPa L RNGS (psa_m sS) LBk M1)
      (ISO1 : ZcC2KeepA.img_sh_out [(F + 32, 12); (F + 32 + 24, 12)])
      (DC1' : DeflPremA.dcfg_okA M1)
      (MM0 : ZcC2LoopA3.c2_memA AI src dst dlen L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA lo M1 x0 0 0 M1)
      (LBA1 : forall b : ABase.ablock, In b LBk -> AB.ablk (AB.ab_addr b) (AB.ab_addr b + AB.ab_size b))
      (SBk : exists (p : aptrA) (A n : Z), In {| AB.ab_kind := AB.ABHeap p; AB.ab_addr := A; AB.ab_size := n |} LBk /\ A <= src - 1 /\ src + zlength inb <= A + n)
      (DBk : exists (p : aptrA) (A n : Z), In {| AB.ab_kind := AB.ABHeap p; AB.ab_addr := A; AB.ab_size := n |} LBk /\ A <= dst - 1 /\ dst + dlen <= A + n)
      (SLZ1 : ZdStmtA.slice_okA RNGS M1 (F + 32) 112),
    ZcC2LoopA3.c2_XA AI inb src dst dlen dlc L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA SP lo level gp tp M1 IMP (compress2_loop (Z.to_nat (dlen + zlength inb + 2)) inb x0).
  Proof.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fc lo dst dlc src dlen level inb junk AH HCI SP STK ATL SPT SP16 SZ SW TP RA2 FRM FRE RLO RLS RIM RIS INB INBB INL SRC0 DSTC DL DST0 DLC D8 CSRC CDST CDLC AP1 AP2 AP3 SRCI DSTI DLCI SRC47 DST47 DLC47 DSZ0 DAM DRNG DRDS ps As ks INs Hs1 Hs2 pd Ad kd INd Hd1 Hd2 EDLC DAF DA8 DAK DLC0 F M FA HA1 F0 F64 ABK FIN1 FIN2 SV C24 SZS FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB1 SB2 SB3 SB4 RF1 RF2 RF3 Q1 QT SOK x0 X C0 CX CHK RES d1 sS RNGS FPL t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 LBk HP2 SO2 AEF2 MI2 RT2 ERR2 ST2 SZ2 KP2 WR2 TT2 DC2 CK2 RCB RC0 PERM SREP GZ0 IMP EPB2 FB FRAMEK FM' C24' RS40 R24 ZIN R1 M1 MS1 G22 KEEP1 CNI CAI CNO CAO AG1 GR1 RFR1 NLD INs' INd' Bs1 Bs3 Bd1 Bd3 LOD SRCW DSTW SLS1 SLD1 FAKE1 RNG1 HHs HHd KM1 INB1 FM1 STW1 IH0 WM1 MU1 ni0 ai0 no0 ao0 O1 O2 O3 O4 CUR1 SR1 DST1 DS0 DS1 MI1' RT1' ST1 SZ1' HP1 ISO1 DC1' MM0 LBA1 SBk DBk SLZ1.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
          change (compress2_loop (Z.to_nat (dlen + zlength inb + 2)) inb x0) with X.
          intros mc FRx fcx rax t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x BKX MMX FRMX ERRX ENOK.
          destruct MMX as (SRX & GZX & CURX & OUTX & (junkX & ROOMX) & MIX & RTX & STX & SZX & HPX & TTX & DCX & CKX & AWX
                           & FKX & GRX).
          (* zlib 1.4 (ZcC2LoopA2.c2_exit): next_out from the cursors, dest from the frame word FA + 24 *)
          pose proof CURX as (_ & _ & CNOX & _).
          change (F + 32 + AddrAUo.o_z_stream__next_out) with (F + 32 + 24) in CNOX.
          pose proof BKX as (_ & _ & _ & _ & BK5 & BK6 & BK7 & _).
          assert (ZOX : 0 <= zlength (ZcC2LoopA3.LU.c2_out X))
            by (cbv beta delta [ZIface.zlength Prelim.zlength]; lia).
          (* zlib 1.4: *destLen is the wrapper's frame word at sp (EDLC). Its shadow byte is the stack's: zero at m
             (DSZ0), kept to the loop's entry by KM1 and through the loop by c2_memA's agree_out (a shadow byte is in
             none of the loop's ranges); its bytes are writable at m and kept so *)
          assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44)
            by (clear - DLCI DLC47 IH0; Z.div_mod_to_equations; lia).
          assert (FSB : F + 256 <= SHB \/ HIGHMEM_LO <= F) by (clear - DAF FIN1 FIN2; unfold amem_rng in DAF; lia).
          assert (SHd : dlc / 2 ^ 3 + 2147450880 = shadow_of dlc) by (symmetry; apply ShadowSym.shadow_of_div).
          pose proof (ShadowA.shz0_shz psegs m dlc 8 DLC0 ltac:(clear; lia) DSZ0) as SZd.
          assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
          { destruct SZd as (r & Hr & U). unfold shz_bytes in U.
            replace (nshz dlc 8) with 1%nat in U
              by (unfold nshz; rewrite !Z.shiftr_div_pow2 by (clear - D8; lia); change (2 ^ 3) with 8;
                  clear - D8 DLCI IH0; Z.div_mod_to_equations; lia).
            cbn [Nat.pred repeat app] in U.
            assert (R0 : r = 0) by (unfold shz_last_ok in Hr; clear - Hr D8 DLCI IH0; Z.div_mod_to_equations; lia).
            subst r.
            destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
            rewrite Z.add_0_r, <- SHd in U.
            rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by (clear - DD; lia); clear - DD; lia).
            exact U. }
          assert (SDX : mc (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
          { assert (E3 : mc (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = M1 (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))).
            { apply AWX. change (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) with (zw (dlc / 2 ^ 3 + 2147450880)).
              rewrite u_zw_small by (clear - DD; lia).
              unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk. intros Hin.
              repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
              assert (N1 : ~ (F + 32 <= dlc / 2 ^ 3 + 2147450880 < F + 32 + 112))
                by (unfold SHB, HIGHMEM_LO in FSB; clear - FSB DD; lia).
              assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL)
                               (dlc / 2 ^ 3 + 2147450880)).
              { intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX
                                        (fun blk Hb => proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk Hb)) H) as B.
                unfold AB.KLS in B. clear - B DD. lia. }
              assert (N3 : ~ (dst <= dlc / 2 ^ 3 + 2147450880 < dst + dlen)).
              { pose proof (AM.AI_block AI _ _ _ _ _ pd Ad kd HPX INd') as (_ & (BKd0 & _) & _).
                unfold AB.ablk, AB.AIMG_HI, AB.KLS in BKd0. clear - BKd0 Hd1 Hd2 DD. lia. }
              assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= dlc / 2 ^ 3 + 2147450880
                              < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A))
                by (clear - DD LOD HHI'; lia).
              assert (N5 : ~ in_franges (FrameA.fake_out L) (dlc / 2 ^ 3 + 2147450880)).
              { pose proof DAF as DAFx. unfold amem_rng, SHB, HIGHMEM_LO, AF.FAKESZ in DAFx.
                clear - DD DAFx AF2 DA8 EDLC LOSP' ATL.
                unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ.
                rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in *.
                intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
              clear - Hin N1 N2 N3 N4 N5. tauto. }
            assert (E2 : M1 (zw (dlc / 2 ^ 3 + 2147450880)) = m (zw (dlc / 2 ^ 3 + 2147450880))).
            { pose proof (KM1 (zw (dlc / 2 ^ 3 + 2147450880))) as K.
              rewrite u_zw_small in K by (clear - DD; lia). apply K.
              - right. right. right. exists dlc. split.
                + left. clear - EDLC LOSP' ATL DLC47. lia.
                + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
                  rewrite Z.shiftr_div_pow2 by (clear - D8; lia). clear - D8. lia.
              - unfold amem_rng, SHB, HIGHMEM_LO in DAM. clear - DAM DD. lia.
              - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. unfold SHB, HIGHMEM_LO in FSB. clear - FSB DD EPB2 IH0. lia.
              - cbn [in_franges]. unfold SHB, HIGHMEM_LO in FSB. clear - FSB DD. lia. }
            transitivity (M1 (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))); [exact E3|].
            transitivity (m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))); [exact E2| exact SD0]. }
          assert (WRc : Mem.wr_at psegs mc dlc 8).
          { assert (W0 : Mem.wr_at psegs m dlc 8) by exact (proj2 DLC).
            pose proof (wr_at_transport psegs m M _ _ W0 (ShadowKitA.wmono_grow psegs m M G1)) as W1.
            assert (W2 : Mem.wr_at psegs m' dlc 8).
            { destruct W1 as (Wa & Wb & Wc). split; [exact Wa|]. split; [exact Wb|]. intros i Hi.
              refine (proj2 (KP2 (dlc + i) ltac:(clear - Hi DLCI DLC47 IH0; lia) _ _) (Wc i Hi)).
              - left. clear - Hi EDLC Fa1 DLC47. lia.
              - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hi EDLC LOSP' ATL FB EPB2 DLCI. lia. }
            pose proof (wr_at_transport psegs m' M1 _ _ W2 (ShadowKitA.wmono_grow psegs m' M1 GR1)) as W3.
            exact (wr_at_transport psegs M1 mc _ _ W3 (ShadowKitA.wmono_grow psegs M1 mc GRX)). }
          assert (MDX : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> mc x <> None).
          { intros x Hx. apply (ZdDeflRepA.mapped_of_wr_atA mc dlc 8 WRc ltac:(right; exact DLCI)).
            clear - Hx. lia. }
          (* the frame word FA + 24 (dest): the frame above deflate's window is kept through the setup and the loop *)
          assert (FAK : forall x : word, FA <= bv_unsigned x < SP -> mc x = m' x).
          { intros x Hx.
            assert (E2 : M1 x = m' x) by (apply AG1; cbn [in_franges]; clear - Hx FB ATL LOSP' Fa1; lia).
            assert (E3 : mc x = M1 x).
            { apply AWX. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk. intros Hin.
              repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
              assert (N1 : ~ (F + 32 <= bv_unsigned x < F + 32 + 112)) by (clear - Hx FB ATL LOSP' Fa1; lia).
              assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) (bv_unsigned x)).
              { intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX
                                        (fun blk Hb => proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk Hb)) H) as B.
                clear - B Hx ATL LOSP' Fa1. lia. }
              assert (N3 : ~ (dst <= bv_unsigned x < dst + dlen)) by (clear - Hx Hd2 Bd3 ATL LOSP' Fa1; lia).
              assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned x
                              < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A)) by (clear - Hx; lia).
              assert (N5 : ~ in_franges (FrameA.fake_out L) (bv_unsigned x)).
              { unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ in *.
                rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - Hx AF2 ATL LOSP' Fa1 HHI' Ly3 SPT AHi. intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
              clear - Hin N1 N2 N3 N4 N5. tauto. }
            rewrite E3. exact E2. }
          assert (CDX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mc (FA + 24) 8 dst).
          { apply (ZcC2TopA1.cell_keep_pw m' mc); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; cbn; lia| | exact C24'].
            intros x Hx. cbn in Hx. apply FAK. clear - Hx Fa1. lia. }
          (* release path: deflateInit2_'s fpk; F's frame is an ablk, *destLen and its shadow byte are above the heap *)
          assert (RS24 : rng RNGS (F + 32 + 24) 8).
          { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
              [eapply AB.ablk_sub; [exact ABK| clear; lia| clear; lia]|].
            apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
          assert (RDL : rng RNGS dlc 8)
            by (apply (ZcC2KeepA.rng_fpk_atop L RNG RNGS _ _ FPL); [clear - EDLC LOSP' ATL; lia| exact DRNG]).
          assert (RDLS : rng RNGS (dlc / 2 ^ 3 + 2147450880) 1).
          { apply (ZcC2KeepA.rng_fpk_hi L RNG RNGS _ _ FPL); [| exact DRDS].
            clear - EDLC LOSP' ATL ALo.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
            rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
          destruct (@ZcC2LoopA2.c2_exit (OP.mkFP FRx fcx) RNGS mc
                      (ZcC2LoopA3.c2R dlc F FA SP level gp tp rax (c2_sourceLen X) (c2_left X) t0x t1x t2x
                         (zw (c2_err X)) a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x)
                      (F + 32) dlc (c2_err X mod 2 ^ 64) FA (dst + zlength (ZcC2LoopA3.LU.c2_out X)) dst
                      ltac:(unfold ZcC2LoopA3.c2R; rewrite zw_mod; reflexivity) eq_refl eq_refl eq_refl eq_refl
                      ltac:(clear - FB; lia) ltac:(clear - FB AHi; lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)
                      DLCI DLC47 D8 ltac:(clear - Fa1 LOSP' HHI'; lia) ltac:(clear - Fa1 SPT Ly3; lia)
                      ltac:(apply Z.mod_pos_bound; lia)
                      ltac:(clear - DST0 ZOX; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                      ltac:(clear - BK5 BK6 BK7 DST47 DL; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                      ltac:(left; clear - FB EDLC LOSP' ATL; lia) ltac:(left; clear - Fa1 EDLC; lia)
                      (ZcC2TopA0.cell1_0_of_byte mc (dlc / 2 ^ 3 + 2147450880)
                         ltac:(clear - IH0 D8 DLCI DLC47; Z.div_mod_to_equations; lia) SDX)
                      (ZdDeflRepA.rw8_cellA mc _ _ CNOX) CDX MDX RS24 R24 RDL RDLS)
            as (R4 & M4 & MS4 & G41 & G410 & G420 & KEEP4 & CT4 & AG4 & GR4).
          (* the stored length is the model's total_out *)
          assert (TOTE : dst + zlength (ZcC2LoopA3.LU.c2_out X) - dst = zs_total_out (c2_z X)).
          { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_tot _ _ _ CX ltac:(clear - DL; lia)).
            unfold ZcC2LoopA3.LU.c2_out. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.zlength_rev_append.
            replace (zlength (@nil Z)) with 0 by reflexivity.
            first [ring | cbv beta delta [ZIface.zlength Prelim.zlength]; ring]. }
          rewrite TOTE in CT4.
          rewrite !BK.mkst_MS in MS4. apply (ZcC2LoopA3.evtF_pre _ _ _ _ MS4).
          apply evtF_done. unfold IMP.
          pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGS _ _ MS4)
                        ltac:(cbn [ms_regs MS]; unfold ZcC2LoopA3.c2R; apply RF.rfull_mkR)) as RFR4.
          cbn [ms_regs MS] in RFR4.
          rewrite (ZcC2LoopA3.rfull_getr_eq R4 (zw ZcC2LoopA2.pcz_c2der) (zw FA) gp tp t0x t1x t2x (zw SP) (zw FA)
                     (zw (F + 32)) (OP.getr R4 11) a2x a3x a4x a5x a6x a7x (zw F) (zw dlc) (zw (c2_err X mod 2 ^ 64))
                     (zw (c2_left X)) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                     (zw (dlc / 2 ^ 3 + 2147450880)) t3x t4x t5x t6x RFR4
                     G41 (KEEP4 2%bv eq_refl) (KEEP4 3%bv eq_refl) (KEEP4 4%bv eq_refl) (KEEP4 5%bv eq_refl)
                     (KEEP4 6%bv eq_refl) (KEEP4 7%bv eq_refl) (KEEP4 8%bv eq_refl) (KEEP4 9%bv eq_refl) G410
                     eq_refl (KEEP4 12%bv eq_refl) (KEEP4 13%bv eq_refl) (KEEP4 14%bv eq_refl)
                     (KEEP4 15%bv eq_refl) (KEEP4 16%bv eq_refl) (KEEP4 17%bv eq_refl) (KEEP4 18%bv eq_refl)
                     (KEEP4 19%bv eq_refl) G420 (KEEP4 21%bv eq_refl) (KEEP4 22%bv eq_refl) (KEEP4 23%bv eq_refl)
                     (KEEP4 24%bv eq_refl) (KEEP4 25%bv eq_refl) (KEEP4 26%bv eq_refl) (KEEP4 27%bv eq_refl)
                     (KEEP4 28%bv eq_refl) (KEEP4 29%bv eq_refl) (KEEP4 30%bv eq_refl) (KEEP4 31%bv eq_refl)).
          (* ---- deflateEnd (W3) at M4 ---- *)
          assert (DB1 : d_blocks d1 = nb) by (rewrite ED1; destruct d; cbn; apply app_nil_r).
          pose proof (A_zallocA.agree_out_munch _ _ _ AG4) as MU4.
          assert (WM4 : wmono psegs mc M4) by exact (ShadowKitA.wmono_grow psegs mc M4 GR4).
          assert (SR4 : ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                          (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) M4 (LibRepA.bmapA (d_blocks d1) NL) (fun _ => None) (F + 32)
                          (c2_z X) (c2_s X)).
          { rewrite DB1. apply (ZcC2CurA.srep_keepBL _ _ _ mc M4 _ _ _ _ _ _ SRX ltac:(cbn; lia) MU4 WM4).
            - apply Forall_cons; [| apply Forall_nil]. unfold ZcC2CurA.iv_apart. cbn [fst snd].
              clear - FB EDLC LOSP' ATL. lia.
            - intros b blk Hb. pose proof (LibRepAP.bmapA_In _ _ _ _ Hb) as INb.
              pose proof (proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk INb)) as INb'.
              pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HPX INb') as (Bb1 & _ & Bb3).
              destruct blk as [[pb Ab] kb]. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in Bb1, Bb3 |- *.
              apply Forall_cons; [| apply Forall_nil]. unfold ZcC2CurA.iv_apart. cbn [fst snd].
              clear - Bb3 EDLC LOSP' ATL. lia.
            - intros x Hx. cbn [outside]. split; [| exact I]. unfold amem_rng, SHB, HIGHMEM_LO in DAM, Hx.
              clear - Hx DAM. lia. }
          assert (HP4 : AHEAPa L RNGS (psa_m sS) (map to_ablock ((LB ++ LBL) ++ NL) ++ FKBo 2 F :: FK) M4).
          { rewrite <- (app_nil_r NL). apply (AM.AI_frame AI L RNGS (psa_m sS) LBk mc M4 _ HPX MU4 WM4).
            apply Forall_cons; [| apply Forall_nil]; cbn [fst snd]; left; left; clear - EDLC LOSP' ATL DLC47; lia. }
          assert (MI4 : Mem.mem_inv psegs M4).
          { apply (IbRt6a.mem_inv_agree _ mc M4 AG4); [| exact MIX].
            intros y Hy. apply MDX. cbn [in_franges] in Hy. clear - Hy. lia. }
          assert (RT4 : RtCellsA.rt_cellsA M4).
          { apply (IbRt6a.rt_cellsA_agree _ mc M4 AG4); [| exact RTX].
            intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin DLCI. lia. }
          assert (ST4 : stk psegs M4 lo FA).
          { apply (ZcC2KeepA.stk_keep_pw mc M4 lo FA STX); [clear - HHI' IH0; lia|].
            intros y Hy. apply AG4. cbn [in_franges]. clear - Hy EDLC Fa1. lia. }
          assert (SZ4 : stk_shz0 psegs M4 FA A_d2wStmt.D2W_STACK_A).
          { unfold stk_shz0, A_d2wStmt.D2W_STACK_A. unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A in SZX.
            assert (S8 : shz0 Segs6a.s6a_segs mc (FA - 8192) 8192).
            { eapply (ZcC2EntA4.zc_shz0_mid mc (FA - 32768) 32768); [exact SZX | | | | | | reflexivity | |];
                clear - Fa1 Fa2 LOSP' HHI'; Z.div_mod_to_equations; lia. }
            eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ mc M4); [exact AG4| | exact S8].
            intros x Hx Hin. cbn [in_franges] in Hin.
            unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8 in Hx. unfold amem_rng, SHB, HIGHMEM_LO in DAM.
            clear - Hx Hin DAM Fa1 Fa2 LOSP' HHI' SPT Ly3. Z.div_mod_to_equations. lia. }
          (* release path: deflateInit2_'s fpk; the stream in F's frame and its shadow *)
          assert (RS112 : rng RNGS (F + 32) A_i2wStmt.ZSTRM_SIZE_A).
          { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
              [eapply AB.ablk_sub; [exact ABK| clear; lia| clear; unfold A_i2wStmt.ZSTRM_SIZE_A; lia]|].
            apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2;
              unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia. }
          assert (RSV' : rng RNGS (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))).
          { apply (ZcC2KeepA.rng_fpk_fake L RNG RNGS _ _ FPL);
              [clear - FIN1 FIN2 F64 DA8; unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *;
               rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
              |clear - FIN1 FIN2 F64 DA8; unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *;
               rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia|].
            apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
              unfold nshz, shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
              rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
          (* the image cells (errno,          's cells) across the setup, the loop and the exit *)
          assert (IMGWL : forall A n, 0 <= A -> A + n <= AddrAU.img_hi ->
                            disj_franges (ZcC2LoopA3.WL dst dlen L NL F FA) A n).
          { intros A n HA0 HAn x Hx Hin. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk in Hin.
            repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
            assert (N1 : ~ (F + 32 <= x < F + 32 + 112)) by (clear - Hx HAn FB; lia).
            assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x).
            { intros H.
              pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX
                            (fun blk Hb => proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk Hb)) H) as B.
              unfold AB.AIMG_HI in B. clear - B Hx HAn. lia. }
            assert (N3 : ~ (dst <= x < dst + dlen)) by (clear - Hx HAn DSTI; lia).
            assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= x < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A))
              by (clear - Hx HAn LOD HHI' IH0; lia).
            assert (N5 : ~ in_franges (FrameA.fake_out L) x).
            { unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              clear - Hx HAn AF1 IH0. intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
            clear - Hin N1 N2 N3 N4 N5. tauto. }
          assert (IMG1 : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(F + 32, 12); (F + 32 + 24, 12)] A n).
          { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin HAn FB. lia. }
          assert (IMG4 : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges [(dlc, 8)] A n).
          { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin HAn DLCI. lia. }
          assert (EPB3 : RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= RERRNO_A) by (clear - EPB2; lia).
          assert (ERRM4 : exists errv, rw_cells psegs M4 RERRNO_A [C4 errv]).
          { destruct ERR2 as (ev & HE). exists ev.
            assert (E1 : rw_cells psegs M1 RERRNO_A [C4 ev])
              by (apply (img_cells_agreeA m' M1 _ _ _ HE AG1 IMG1); [clear - EPB3; lia| cbn; clear - EPB3; lia]).
            assert (E2 : rw_cells psegs mc RERRNO_A [C4 ev])
              by (apply (img_cells_agreeA M1 mc _ _ _ E1 AWX IMGWL); [clear - EPB3; lia| cbn; clear - EPB3; lia]).
            apply (img_cells_agreeA mc M4 _ _ _ E2 AG4 IMG4); [clear - EPB3; lia| cbn; clear - EPB3; lia]. }
          pose proof (DEND L RNGS d1 sS (LB ++ LBL) NL (FKBo 2 F :: FK) M4 (zw ZcC2LoopA2.pcz_c2der) (zw FA) gp tp t0x t1x
                        t2x (zw SP) (zw FA) (OP.getr R4 11) a2x a3x a4x a5x a6x a7x (zw F) (zw dlc)
                        (zw (c2_err X mod 2 ^ 64))
                        (zw (c2_left X)) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                        (zw (dlc / 2 ^ 3 + 2147450880)) t3x t4x t5x t6x FRx fcx lo (fun _ => None) (c2_s X) (c2_z X)
                        (F + 32)) as H1E.
          rewrite UFA in H1E.
          specialize (H1E SR4 HP4 ltac:(rewrite DB1; exact LBR1) ltac:(rewrite DB1; exact NDB) MI4 RT4 ERRM4 ST4 ATL
                          ltac:(unfold HIGHMEM_LO; exact HHI')
                          ltac:(unfold A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK;
                                unfold ZcDeflStmtA.DEFL_STACK_A in LOD; clear - LOD; lia)
                          ltac:(clear - Fa1 SPT; lia) ltac:(clear - Fa2; Z.div_mod_to_equations; lia) SZ4 TP
                          ltac:(vm_compute; reflexivity) FRMX FRE ltac:(clear - F64; Z.div_mod_to_equations; lia)
                          ltac:(clear - FB; lia) ltac:(unfold A_i2wStmt.ZSTRM_SIZE_A; clear - FB ATL; lia)
                          ltac:(exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                                cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; unfold A_i2wStmt.ZSTRM_SIZE_A;
                                clear - F0; lia)
                          (proj1 RNG1) (proj1 (proj2 RNG1)) (proj1 (proj2 (proj2 RNG1))) (proj2 (proj2 (proj2 RNG1)))
                          RS112 RSV').
          eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                    (fun hk => deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X)))
                    (fun _ _ => ZIface.sret RES)
                    (fun hk => ZIface.sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => ZIface.sret RES))
                    d1 _ _ RES (d_alloc_n d1) []);
            [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)| | reflexivity
            | exact H1E| ].
          * rewrite (ZLogFacts.sbind_run _ _ _ _ _
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
            reflexivity.
          * intros dE sE RNGE msE POSTE. cbv beta iota in POSTE.
            destruct POSTE as (FPE & t0E & t1E & t2E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E & FRe
                               & fcE & mE & -> & FRME & EZR & EDE & HPE & SOE & MIE & RTE & ERRE & STE & SZE & SCE & KPE).
            apply ZcLiftA.zliftD_retA.
            replace (ret_pc (zw ZcC2LoopA2.pcz_c2der)) with (zw ZcC2LoopA2.pcz_c2der)
              by (apply bv_eq; vm_compute; reflexivity).
            (* deflateEnd freed every block of the stream *)
            assert (PERMF : Permutation (ZcHkStmtA.zc_de_freesA (c2_s X)) (map fst nb)).
            { assert (EZ : ZcHkStmtA.zc_de_freesA (c2_s X) = rev (LibRepA.def_blksA (c2_s X))).
              { unfold ZcHkStmtA.zc_de_freesA, LibRepA.def_blksA, LibRepA.oblkA.
                destruct (ds_window_blk (c2_s X)), (ds_prev_blk (c2_s X)), (ds_head_blk (c2_s X)),
                  (ds_pending_buf_blk (c2_s X)); reflexivity. }
              assert (EB : LibRepA.def_blksA (c2_s X) = LibRepA.def_blksA SOK) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_blks _ _ _ CX).
              rewrite EZ, EB. etransitivity; [apply Permutation_sym, Permutation_rev| apply Permutation_sym; exact PERM]. }
            destruct (ZcLiftA.rems_allA _ _ _ LBR1 PERMF) as [LR0 BR0].
            rewrite DB1, LR0, app_nil_r in HPE, KPE. rewrite DB1, BR0 in EDE.
            (* ---- compress2's rc (+0x274 .. +0x284) ---- *)
            match goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) =>
              destruct (@ZcC2LoopA2.c2_rc (OP.mkFP FRe fcE) RNGE mE R (c2_err X mod 2 ^ 64) eq_refl
                          ltac:(apply Z.mod_pos_bound; lia)) as (R5 & MS5 & G510 & KEEP5) end.
            rewrite !BK.mkst_MS in MS5. apply (ZcC2LoopA3.evtF_pre _ _ _ _ MS5).
            pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGE _ _ MS5)
                          ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR5.
            cbn [ms_regs MS] in RFR5.
            (* ---- what the release reads, at mE: kept from M along the run ---- *)
            assert (HP5 : AHEAPa L RNGE (psa_m sE) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) mE).
            { eapply (AM.AI_perm AI); [| exact HPE]. first [apply Permutation_middle| apply Permutation_sym, Permutation_middle]. }
            assert (NLF : forall blk, In blk NL -> In (to_ablock blk) LBk /\ to_ablock blk <> FKBo 2 F).
            { intros blk H. split; [exact (proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk H))|].
              unfold to_ablock. discriminate. }
            assert (INF : In (FKBo 2 F) LBk) by (unfold LBk; apply in_or_app; right; left; reflexivity).
            assert (FKF : forall x : word, F <= bv_unsigned x < F + 256 -> ~ (F + 32 <= bv_unsigned x < F + 144) ->
                            mE x = M x).
            { intros x Hx Nx.
              assert (HCx : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                              (bv_unsigned x)).
              { right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
                cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia. }
              assert (E1 : m' x = M x).
              { rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HCx _)).
                unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx Nx FB EPB2. lia. }
              assert (E2 : M1 x = m' x) by (apply AG1; cbn [in_franges]; clear - Nx; lia).
              assert (E3 : mc x = M1 x).
              { rewrite <- (zw_u x). refine (FKX (bv_unsigned x) (OP.u64_range x) _ _).
                - unfold ZcC2LoopA3.WLk. intros Hin. cbn [in_franges] in Hin.
                  rewrite ZcC2TopA0.in_franges_appZ in Hin. cbn [in_franges] in Hin.
                  destruct Hin as [Hin|[Hin|[Hin|[]]]].
                  + clear - Hin Nx. lia.
                  + refine (nl_apartA AI _ _ _ _ _ NL (FKBo 2 F) _ HPX INF NLF _ Hin).
                    cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia.
                  + clear - Hin Hx HHd Hd1 Hd2 FIN1 FIN2. lia.
                - left. exists (FKBo 2 F). split; [exact INF|]. cbn [AB.ab_addr AB.ab_size].
                  rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia. }
              assert (E4 : M4 x = mc x) by (apply AG4; cbn [in_franges]; clear - Hx FB EDLC LOSP' ATL; lia).
              assert (E5 : mE x = M4 x).
              { rewrite <- (zw_u x). refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
                - right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
                  cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia.
                - clear - Nx. lia. }
              rewrite E5, E4, E3, E2, E1. reflexivity. }
            assert (SVC : forall x : word, FA <= bv_unsigned x < SP -> mE x = M x).
            { intros x Hx.
              assert (HCx : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                              (bv_unsigned x)) by (left; clear - Hx SPT Ly3; lia).
              assert (E1 : m' x = M x).
              { rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HCx _)).
                unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx FB ATL LOSP' Fa1 EPB2 IH0 HHI'. lia. }
              assert (E2 : M1 x = m' x) by (apply AG1; cbn [in_franges]; clear - Hx FB ATL LOSP' Fa1; lia).
              assert (E3 : mc x = M1 x).
              { apply AWX. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk. intros Hin.
                repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
                assert (N1 : ~ (F + 32 <= bv_unsigned x < F + 32 + 112)) by (clear - Hx FB ATL LOSP' Fa1; lia).
                assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) (bv_unsigned x)).
                { intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX (fun blk Hb => proj1 (NLF blk Hb)) H) as B.
                  clear - B Hx ATL LOSP' Fa1. lia. }
                assert (N3 : ~ (dst <= bv_unsigned x < dst + dlen)) by (clear - Hx Hd2 Bd3 ATL LOSP' Fa1; lia).
                assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned x
                                < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A)) by (clear - Hx; lia).
                assert (N5 : ~ in_franges (FrameA.fake_out L) (bv_unsigned x)).
                { unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ in *.
                  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                  clear - Hx AF2 ATL LOSP' Fa1 HHI' Ly3 SPT AHi. intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
                clear - Hin N1 N2 N3 N4 N5. tauto. }
              assert (E4 : M4 x = mc x) by (apply AG4; cbn [in_franges]; clear - Hx EDLC; lia).
              assert (E5 : mE x = M4 x).
              { rewrite <- (zw_u x). refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
                - left. clear - Hx SPT Ly3. lia.
                - clear - Hx FB ATL LOSP' Fa1. lia. }
              rewrite E5, E4, E3, E2, E1. reflexivity. }
            assert (SV5 : forall r o, In (r, o) ZcC2EntA1.c2_saved ->
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mE (bv_unsigned sp - ZcKitA.ZC_SAVE + o) 8
                        (bv_unsigned (getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9
                                               s10 s11 ra ra ra ra) (Z_to_bv 5 r)))).
            { intros r o Hro. pose proof (ZcC2EntA4.c2_saved_off r o Hro) as Ho.
              rewrite <- (c2_saved_regs ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level)
                            a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r o Hro).
              apply (ZcC2TopA1.cell_keep_pw M mE);
                [clear - Ho LOSP' HHI'; unfold ZcKitA.ZC_SAVE; lia| clear - Ho SPT Ly3; unfold ZcKitA.ZC_SAVE; lia
                | | exact (SV r o Hro)].
              intros x Hx. unfold ZcKitA.ZC_SAVE in Hx. apply SVC. clear - Hx Fa1 Ho. lia. }
            assert (FLW5 : rw_cells psegs mE (F + 248) [C8 (Z_to_bv 64 (AF.fflag L 2 F))]).
            { apply (ZcC2KeepA.rw_cells_keep_pw M mE); [clear - F0; lia| cbn; clear - FB AHi; lia| | exact FLW].
              intros x Hx. cbn in Hx. apply FKF; clear - Hx; lia. }
            assert (WF5 : forall x : word, F <= bv_unsigned x < F + 8 -> mE x <> None).
            { intros x Hx. rewrite (FKF x ltac:(clear - Hx; lia) ltac:(clear - Hx; lia)). apply FMP. clear - Hx. lia. }
            assert (WS5 : forall x : word, ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> mE x <> None).
            { intros x Hx.
              assert (EZ : ZcC2EntA2.zfsh F = shadow_of F) by (rewrite ShadowSym.shadow_of_div; reflexivity).
              assert (NZ : Z.of_nat (nshz F 256) = 32).
              { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - F64 F0.
                Z.div_mod_to_equations. lia. }
              assert (MX : M x <> None).
              { unfold ShadowWrA.shw in SWF. rewrite NZ in SWF.
                exact (ZdDeflRepA.mapped_of_wr_atA M _ 32 SWF ltac:(right; rewrite <- EZ; unfold ZcC2EntA2.zfsh;
                         change (2 ^ 3) with 8; clear - F0 IH0; Z.div_mod_to_equations; lia) x
                         ltac:(rewrite <- EZ; exact Hx)). }
              assert (HCs : forall SPx (LBx : list AB.ablock), In (FKBo 2 F) LBx ->
                              AM.aclient_addr (AM.aci AI) LBx SPx (bv_unsigned x)).
              { intros SPx LBx HIn. right. right. right.
                exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
                split; [| symmetry; apply AM.shad_unshad].
                right. right. exists 2, F, (AF.fk_fsize 2). split; [exact HIn|].
                rewrite ZcC2TopA1.fk_fsize2.
                unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
                change (2 ^ 3) with 8 in Hx. clear - Hx F64. Z.div_mod_to_equations. lia. }
              assert (E1 : m' x = M x).
              { rewrite <- (zw_u x).
                refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x)
                                (HCs FA (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK)
                                     ltac:(apply in_or_app; right; left; reflexivity)) _)).
                unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. unfold ZcC2EntA2.zfsh in Hx. change (2 ^ 3) with 8 in Hx.
                pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
                clear - Hx DAF' FIN1 FIN2 EPB2 IH0. Z.div_mod_to_equations. lia. }
              assert (MC : mc x <> None) by (apply GRX; apply GR1; rewrite E1; exact MX).
              assert (E5 : mE x = M4 x).
              { rewrite <- (zw_u x).
                refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x)
                                (HCs FA (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK)
                                     ltac:(apply in_or_app; right; left; reflexivity)) _)).
                unfold ZcC2EntA2.zfsh in Hx. change (2 ^ 3) with 8 in Hx.
                pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
                clear - Hx DAF' FIN1 FIN2. Z.div_mod_to_equations. lia. }
              rewrite E5. apply GR4. exact MC. }
            (* release path: deflateInit2_'s and deflateEnd's fpk compose; the stack and F's frame and shadow are
               zone-apart by numbers *)
            assert (FPT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNGE)
              by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPL FPE).
            assert (RSP : rng RNGE (SP - 160) 160).
            { apply (ZcC2KeepA.rng_fpk_atop L RNG RNGE _ _ FPT); [clear - LOSP' SPT ATL; lia|].
              apply (rng_sub _ _ _ _ _ RLO); clear - LOSP' SPT; lia. }
            assert (RFF : rng RNGE F 256).
            { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGE _ _ FPT); [exact ABK|].
              apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
            assert (RFS : rng RNGE (ZcC2EntA2.zfsh F) 32).
            { apply (ZcC2KeepA.rng_fpk_fake L RNG RNGE _ _ FPT);
                [clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                 rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
                |clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                 rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
              apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
                unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
            (* ---- the release and the epilogue (+0x284 ..) ---- *)
            pose proof (ZcC2TopA5.c2_release AI FREL FFA L RNGE (psa_m sE) (map to_ablock (LB ++ LBL) ++ FK) mE R5 FRe fcE
                          ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                          (if c2_err X mod 2 ^ 64 =? 1 then 0 else c2_err X mod 2 ^ 64) RFR5
                          (eq_trans (KEEP5 8%bv eq_refl) (zw_u sp)) G510
                          (KEEP5 25%bv eq_refl) (KEEP5 26%bv eq_refl) (KEEP5 18%bv eq_refl)
                          (KEEP5 3%bv eq_refl) (KEEP5 4%bv eq_refl)
                          ltac:(clear - LOSP' HHI' SPT Ly3; lia) SP16 RA2
                          ltac:(destruct (c2_err X mod 2 ^ 64 =? 1); [lia| apply Z.mod_pos_bound; lia])
                          HP5 F0 F64 ABK ltac:(clear - FB ATL LOSP'; lia) ltac:(clear - ATL LOSP'; lia)
                          ltac:(clear - HHI' LOSP' SPT Ly3; unfold amem_rng, SHB, HIGHMEM_LO; lia)
                          FLW5 SV5 MIE RTE WF5 WS5 RSP RFF RFS) as REL.
            eapply evtF_mono; [exact REL|]. intros ms2 Q2.
            destruct Q2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                            & m'' & -> & HP6 & AG6 & G6 & MI6 & RT6).
            destruct (FFA L RNGE (psa_m sE) _ mE 2 F (AF.fk_fsize 2) HP5 (or_introl eq_refl))
              as (_ & _ & _ & FLtop & FLdis & _ & FLbnd & _ & _).
            assert (IMGR : forall A n, 0 <= A -> A + n <= AddrAU.img_hi ->
                             disj_franges [(F, 8); (ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] A n).
            { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. unfold ZcC2EntA2.zfsh in Hin.
              change (2 ^ 3) with 8 in Hin. clear - Hx Hin FB FLbnd AF1 HA0 HAn F0. Z.div_mod_to_equations. lia. }
            (* ---- every client byte of the caller off the outputs, the hook's cells and errno: kept ---- *)
            assert (NDk : List.NoDup LBk) by exact (AM.AI_blocks_nodup AI _ _ _ _ _ HPX).
            assert (BLK : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) -> In b LBk).
            { intros b Hb. unfold LBk. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb].
              - left. rewrite (map_app to_ablock (LB ++ LBL) (NL ++ [])). apply in_or_app. left. exact Hb.
              - right. right. exact Hb. }
            assert (BNL : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) -> forall blk, In blk NL ->
                            In (to_ablock blk) LBk /\ to_ablock blk <> b).
            { intros b Hb blk Hblk. split; [exact (proj1 (NLF blk Hblk))|]. intros EQ. subst b.
              unfold LBk in NDk. rewrite (map_app to_ablock (LB ++ LBL) (NL ++ [])), <- app_assoc in NDk.
              apply in_app_or in Hb. destruct Hb as [Hb|Hb].
              - apply (nodup_app_disj _ _ _ NDk Hb). apply in_or_app. left. apply in_map. apply in_or_app. left.
                exact Hblk.
              - pose proof (NoDup_app_remove_l _ _ NDk) as ND2. apply (nodup_app_disj _ _ (to_ablock blk) ND2).
                + apply in_map. apply in_or_app. left. exact Hblk.
                + right. exact Hb. }
            assert (BFK : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) -> b <> FKBo 2 F).
            { intros b Hb EQ. subst b. apply in_app_or in Hb. destruct Hb as [Hb|Hb].
              - apply in_map_iff in Hb. destruct Hb as (y & Ey & _). unfold to_ablock in Ey. discriminate.
              - unfold LBk in NDk. pose proof (NoDup_app_remove_l _ _ NDk) as ND1.
                apply NoDup_cons_iff in ND1 as [NI _]. exact (NI Hb). }
            pose proof (AM.AI_block AI _ _ _ _ _ pd Ad kd HPX INd') as (_ & (BKd & _) & _).
            unfold AB.ablk, AB.AIMG_HI, AB.KLS in BKd.
            pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2, AF2, HHd.
            (* a shadow byte is in none of the loop's amem ranges *)
            assert (SHO : forall y, 2147450880 <= y < 17594333495296 ->
                            ~ (F + 32 <= y < F + 32 + 112)
                            /\ ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y
                            /\ ~ (dst <= y < dst + dlen) /\ ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y < FA)).
            { intros y Hy. split; [clear - Hy DAF' FIN1 FIN2; lia|]. split.
              - intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX (fun blk Hb => proj1 (NLF blk Hb)) H) as B.
                unfold AB.KLS in B. clear - B Hy. lia.
              - split; [clear - Hy BKd Hd1 Hd2; lia| clear - Hy HHI' LOD; lia]. }
            assert (WLO : forall y, ~ (F + 32 <= y < F + 32 + 112) ->
                            ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y ->
                            ~ (dst <= y < dst + dlen) -> ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y < FA) ->
                            ~ in_franges (FrameA.fake_out L) y -> ~ in_franges (ZcC2LoopA3.WL dst dlen L NL F FA) y).
            { intros y N1 N2 N3 N4 N5 Hin. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk in Hin.
              repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
              assert (N4' : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y
                               < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A)) by (clear - N4; lia).
              clear - Hin N1 N2 N3 N4' N5. tauto. }
            assert (WLKO : forall y, ~ (F + 32 <= y < F + 32 + 112) ->
                             ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y ->
                             ~ (dst <= y < dst + dlen) -> ~ in_franges (ZcC2LoopA3.WLk dst dlen NL F) y).
            { intros y N1 N2 N3 Hin. unfold ZcC2LoopA3.WLk in Hin. cbn [in_franges] in Hin.
              rewrite ZcC2TopA0.in_franges_appZ in Hin. cbn [in_franges] in Hin. clear - Hin N1 N2 N3. tauto. }
            assert (KMC : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) ->
                            ~ (dst <= bv_unsigned x < dst + dlen) -> mc x = M1 x).
            { intros x HC NDx. pose proof (OP.u64_range x) as XR.
              destruct HC as [HC|[HC|[HC|(a' & Ha' & EX)]]].
              - apply AWX. apply WLO.
                + clear - HC FB ATL LOSP' Fa1. lia.
                + intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX (fun blk Hb => proj1 (NLF blk Hb)) H) as B.
                  clear - B HC ATL LOSP' Fa1. lia.
                + exact NDx.
                + clear - HC Fa1. lia.
                + unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ. rewrite Z.shiftr_div_pow2 by lia.
                  change (2 ^ 3) with 8. clear - HC AF2 ATL LOSP' Fa1 HHI' AHi. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
              - destruct HC as (iv & Hiv & Hx). pose proof (AM.AI_aci_img AI iv Hiv) as I1. unfold AB.AIMG_HI in I1.
                apply AWX.   (*                Hx / I1 alone first (2.0 s u) *)
                exact (IMGWL (bv_unsigned x) 1 ltac:(first [ (clear - Hx I1; lia) | idtac "FB24-L1745"; lia ])
                         ltac:(clear - Hx I1; lia) (bv_unsigned x) ltac:(first [ (clear; lia) | idtac "FB25-L1745"; lia ])).
              - destruct HC as (b & Hb & Hx). rewrite <- (zw_u x). refine (FKX (bv_unsigned x) XR _ _).
                + apply WLKO.
                  * intros H. pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPX (BLK b Hb) INF (BFK b Hb)) as D.
                    cbn [AB.ab_addr AB.ab_size] in D. rewrite ZcC2TopA1.fk_fsize2 in D. clear - D Hx H. lia.
                  * exact (nl_apartA AI _ _ _ _ _ NL b _ HPX (BLK b Hb) (BNL b Hb) Hx).
                  * exact NDx.
                + left. exists b. split; [exact (BLK b Hb)| exact Hx].
              - assert (ESH : bv_unsigned x = shadow_of a').
                { rewrite EX. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, shadow_of, SHB,
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. ring. }
                destruct Ha' as [Ha'|[Ha'|Ha']].
                + assert (XB : 2147450880 <= bv_unsigned x < 17594333495296).
                  { rewrite ESH. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                    clear - Ha' ALo. Z.div_mod_to_equations. lia. }
                  destruct (SHO _ XB) as (V1 & V2 & V3 & V4). apply AWX. apply (WLO _ V1 V2 V3 V4).
                  unfold FrameA.fake_out. cbn [in_franges]. rewrite ESH. unfold shadow_of, SHB, AF.FAKESZ.
                  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                  clear - Ha' AF2 DAF' DA8. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
                + destruct Ha' as (iv & Hiv & Hx). pose proof (AM.AI_aci_img AI iv Hiv) as I1.
                  pose proof (AM.AI_aci_lo AI iv Hiv) as I0. unfold AB.AIMG_HI in I1.
                  assert (XB : 2147450880 <= bv_unsigned x < 17594333495296).
                  { rewrite ESH. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                    clear - Hx I0 I1 IH0. Z.div_mod_to_equations. lia. }
                  destruct (SHO _ XB) as (V1 & V2 & V3 & V4). apply AWX. apply (WLO _ V1 V2 V3 V4).
                  unfold FrameA.fake_out. cbn [in_franges]. rewrite ESH. unfold shadow_of, SHB, AF.FAKESZ.
                  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                  clear - Hx I0 I1 AF1 DAF' IH0. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
                + destruct Ha' as (cls & A & n & Hin & Ha').
                  pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HPX (BLK _ Hin)) as (Bf1 & _ & Bf3).
                  cbn [AB.ab_addr AB.ab_size] in Bf1, Bf3. unfold AB.AIMG_HI in Bf1.
                  assert (XB : 2147450880 <= bv_unsigned x < 17594333495296).
                  { rewrite ESH. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                    clear - Ha' Bf1 Bf3 AHi IH0. Z.div_mod_to_equations. lia. }
                  destruct (SHO _ XB) as (V1 & V2 & V3 & _). rewrite <- (zw_u x). refine (FKX (bv_unsigned x) XR _ _).
                  * exact (WLKO _ V1 V2 V3).
                  * right. exists a'. split; [| exact ESH]. exists cls, A, n. split; [exact (BLK _ Hin)| exact Ha']. }
            assert (DFN : AddrAU.d_fa_n + 4 <= AddrAU.img_hi) by (vm_compute; discriminate).
            assert (KALLS : forall a, 0 <= a < 2 ^ 64 ->
                              AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                              ~ ZcStmtA.zcXA dst dlen dlc 0 a -> m'' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
            { intros a Ha HC HX.
              assert (NX : ~ (dst <= a < dst + dlen) /\ ~ (dlc <= a < dlc + 8) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)
                           /\ ~ (RERRNO_A <= a < RERRNO_A + 4)).
              { unfold ZcStmtA.zcXA, A_hookStmt.hook_XA in HX. clear - HX. tauto. }
              destruct NX as (N0 & N1 & N2 & N3).
              pose proof (ZcC2KeepA.frame_notclient AI FFA L RNG (psa_m s) _ M SP F a HA1 DAF FIN1 FIN2 F64
                            ltac:(clear - ATL LOSP'; lia) HC) as (NF1 & NF2).
              rewrite (ZcC2KeepA.c2_keep_rel AI FFA L RNGE (psa_m sE) _ mE m'' SP F a HP5 DAF FIN1 FIN2 F64
                         ltac:(clear - ATL LOSP'; lia) AG6 Ha HC).
              assert (HCF : AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA a).
              { eapply aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA a ltac:(clear - Fa1; lia) HC)].
                intros b Hb. apply in_app_or in Hb. apply in_or_app.
                destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
              transitivity (M4 (Z_to_bv 64 a)).
              { exact (proj1 (KPE a Ha HCF ltac:(clear - NF1; lia))). }
              assert (XU : bv_unsigned (Z_to_bv 64 a) = a)
                by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
              rewrite (AG4 (Z_to_bv 64 a) ltac:(rewrite XU; cbn [in_franges]; clear - N1; lia)).
              rewrite (KMC (Z_to_bv 64 a) ltac:(rewrite XU; exact HC) ltac:(rewrite XU; exact N0)).
              apply KM1; rewrite XU; [exact HC| exact N1| unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA; clear - NF1 N2 N3; lia
                                     | cbn [in_franges]; clear - NF1; lia]. }
            (* the stack window's shadow: the caller's, kept *)
            assert (KSH : forall P n, ATOP <= P -> P mod 8 = 0 -> 0 < n -> P + n <= 2 ^ 47 ->
                            shz0 Segs6a.s6a_segs m P n -> shz0 Segs6a.s6a_segs m'' P n).
            { intros P n HPa HP8 Hn HPn S.
              apply (ZcC2KeepA.shz0_keep_pw m m'' P n); [| | | exact S].
              - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - HPa ALo. Z.div_mod_to_equations. lia.
              - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - HPa ALo Hn HPn. Z.div_mod_to_equations. lia.
              - intros x Hx. rewrite <- (zw_u x).
                assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47
                             /\ 2147450880 <= bv_unsigned x < 17594333495296).
                { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
                  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
                  clear - Hx HPa HP8 Hn HPn ALo AHi. Z.div_mod_to_equations. lia. }
                apply KALLS; [apply OP.u64_range| |].
                + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
                  split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
                + unfold ZcStmtA.zcXA, A_hookStmt.hook_XA. unfold amem_rng, SHB, HIGHMEM_LO in DAM.
                  clear - XB DAM BKd Hd1 Hd2 EPB2 DFN IH0. lia. }
            (* ---- compress2's post ---- *)
            assert (EAE : d_alloc_n dE = d_alloc_n d1) by (rewrite EDE; destruct d1; reflexivity).
            assert (EDD : sd_blocks dE (d_blocks dE ++ d_blocks d) = sd_alloc_n d (d_alloc_n dE)).
            { rewrite EDE, ED1. destruct d. cbn. reflexivity. }
            assert (EA : forall k, d_alloc_n (sd_alloc_n d k) = k) by (intros k; destruct d; reflexivity).
            assert (SAN : forall k, d_sched32 (sd_alloc_n d k) = d_sched32 d /\ d_cfg (sd_alloc_n d k) = d_cfg d)
              by (intros k; destruct d; split; reflexivity).
            assert (SD1 : d_sched32 d1 = d_sched32 d /\ d_cfg d1 = d_cfg d)
              by (clear - ED1; rewrite ED1; destruct d; split; reflexivity).
            assert (ERC : zw (if c2_err X mod 2 ^ 64 =? 1 then 0 else c2_err X mod 2 ^ 64)
                          = Z_to_bv 64 (if c2_err X =? Z_STREAM_END then Z_OK else c2_err X)).
            { unfold Z_STREAM_END, Z_OK. pose proof ERRX as EB.
              destruct (Z.eqb_spec (c2_err X) 1) as [E1|E1].
              - rewrite E1. reflexivity.
              - replace (c2_err X mod 2 ^ 64 =? 1) with false.
                + rewrite zw_mod. reflexivity.
                + symmetry. apply Z.eqb_neq. intros E. apply E1. clear - E EB. Z.div_mod_to_equations. lia. }
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_len _ _ _ CX) as CL. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_ao _ _ _ CX) as CAO'.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_left _ _ _ CX) as CLF.
            assert (ZO : zlength (ZcC2LoopA3.LU.c2_out X) = zlength (c2_out_rev X)).
            { unfold ZcC2LoopA3.LU.c2_out. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.zlength_rev_append.
              replace (zlength (@nil Z)) with 0 by reflexivity. apply Z.add_0_r. }
            unfold QT, RES. cbv beta iota. unfold ZcC2WrapA.zc_postK.
            split; [exact FPT|].
            exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', FRe, fcE, m'', junkX.
            split; [rewrite ERC; reflexivity|].
            split; [exact FRME|].
            rewrite EDD, !EA.
            split; [reflexivity|].
            split; [rewrite EAE; clear - TK1; unfold A_d2wStmt.D2W_TICKS, ZcStmtA.ZC_TICKS_A in *; lia|].
            split; [exact HP6|]. split; [rewrite SOE; exact SO2|].
            split.
            { assert (EPBX : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK
                             /\ 0 <= PAEF_EXT) by (vm_compute; repeat split; discriminate).
              pose proof (aef_cells_agreeA M1 mc d1 _ (aef_cells_agreeA m' M1 d1 _ AEF2 AG1 IMG1) AWX IMGWL) as A3.
              pose proof (aef_cells_agreeA mc M4 d1 _ A3 AG4 IMG4) as A4.
              destruct HCI as (_ & (iv2 & Hiv2 & I2a & I2b) & (iv3 & Hiv3 & I3a & I3b)).
              unfold PAEF_EXT_MAX in I3b.
              assert (KCI : forall A n iv, In iv (AM.aci AI) -> fst iv <= A -> A + n <= snd iv -> A + n <= AddrAU.img_hi ->
                              forall x : word, A <= bv_unsigned x < A + n -> mE x = M4 x).
              { intros A n iv Hiv Ia Ib Ic x Hx. rewrite <- (zw_u x).
                refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
                - right. left. exists iv. split; [exact Hiv| clear - Ia Ib Hx; lia].
                - clear - Hx Ic FB. lia. }
              destruct A4 as (B1 & B2 & B3 & (rest & Hr & B4)).
              assert (A5 : aef_cells psegs PAEF_BLOCK PAEF_EXT mE d1).
              { refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj Hr _))))).
                - apply (ZcC2KeepA.rw_cells_keep_pw M4 mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B1].
                  intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia.
                - apply (ZcC2KeepA.rw_cells_keep_pw M4 mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B2].
                  intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia.
                - apply (ZcC2KeepA.rw_cells_keep_pw M4 mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B3].
                  intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia.
                - (*               (as ZcU2MainA): the 4096-byte cell's size by change, not cbn (1.9 + 1.6 s u) *)
                  apply (ZcC2KeepA.rw_cells_keep_pw M4 mE);
                    [clear - EPBX; lia
                    | first [ (clear - EPBX; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                            | idtac "FB26-L1883"; (cbn; clear - EPBX; lia) ]
                    | | exact B4].
                  intros x Hx.
                  first [ change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z in Hx
                        | idtac "FB27-L1884"; cbn in Hx ].
                  apply (KCI PAEF_EXT 4096 iv3 Hiv3 I3a I3b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia. }
              apply (aef_cells_eqdA m'' d1); [exact (aef_cells_agreeA mE m'' d1 _ A5 AG6 IMGR)| | |].
              - rewrite (proj1 (SAN _)). exact (eq_sym (proj1 SD1)).
              - rewrite EA. exact EAE.
              - rewrite (proj2 (SAN _)). exact (eq_sym (proj2 SD1)). }
            split; [exact MI6|]. split; [exact RT6|].
            split.
            { destruct ERRE as (ev & HE). exists ev.
              exact (img_cells_agreeA mE m'' _ _ _ HE AG6 IMGR ltac:(clear - EPB3; lia) ltac:(cbn; clear - EPB3; lia)). }
            split.
            { assert (STKM : stk psegs M FA SP).
              { pose proof (ZcC2TopA0.stk_growZ m M lo SP SP STK G1 ltac:(clear - HHI' IH0; lia) (Z.le_refl _))
                  as (S0 & S1 & S2).
                split; [clear - S0 S1 Fa1 LOSP'; lia|]. split; [clear - S0 S1 Fa1 LOSP'; lia|].
                intros y Hy. apply S2. clear - Hy Fa1 LOSP'. lia. }
              assert (STKmE : stk psegs mE FA SP).
              { apply (ZcC2KeepA.stk_keep_pw M mE FA SP STKM ltac:(clear - FB ATL LOSP' Fa1 HHI' IH0; lia)).
                intros x Hx. apply SVC. exact Hx. }
              apply (ZcC2TopA0.stk_growZ mE m'' lo SP SP); [| exact G6| clear - HHI' IH0; lia| apply Z.le_refl].
              exact (stk_merge psegs mE lo FA SP STE STKmE ltac:(clear - Fa1 LOSP'; lia)). }
            split.
            { change ZcC2WrapA.ZC_STACK_Z with 65472. unfold stk_shz0. unfold stk_shz0 in SZ.
              unfold stk_shz0, A_d2wStmt.D2W_STACK_A in SZE.
              assert (SA : shz0 Segs6a.s6a_segs m (SP - 65472) (FA - 8192 - (SP - 65472))).
              { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
                  clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
              assert (SC : shz0 Segs6a.s6a_segs m FA (SP - FA)).
              { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
                  clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
              assert (SB : shz0 Segs6a.s6a_segs m'' (FA - 8192) 8192).
              { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ mE m''); [exact AG6| | exact SZE].
                intros x Hx Hin. cbn [in_franges] in Hin.
                assert (EN : Z.of_nat (nshz (FA - 8192) 8192) = 1024).
                { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI' Fa1; lia). change (2 ^ 3) with 8.
                  clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
                rewrite EN in Hx. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by (clear - LOSP' HHI' Fa1; lia).
                change (2 ^ 3) with 8 in Hx. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
                clear - Hx Hin FB FLbnd DAF' FIN1 FIN2 Fa1 LOSP' ATL HHI' F0 SPT Ly3. Z.div_mod_to_equations. lia. }
              assert (E65 : 65472 = (FA - 8192 - (SP - 65472)) + 8192 + (SP - FA)) by lia.
              rewrite E65 at 2.
              apply (ShadowKitA.shz0_app psegs m'' (SP - 65472) (FA - 8192 - (SP - 65472) + 8192) (SP - FA));
                [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| clear - Fa1; lia| clear - SP16; Z.div_mod_to_equations; lia
                | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3; lia| |].
              - apply (ShadowKitA.shz0_app psegs m'' (SP - 65472) (FA - 8192 - (SP - 65472)) 8192);
                  [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| lia| clear - SP16; Z.div_mod_to_equations; lia
                  | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3 Fa1; lia| |].
                + apply KSH; [clear - LOSP' ATL; lia| clear - SP16; Z.div_mod_to_equations; lia| clear - Fa1 LOSP'; lia
                             | clear - Fa1 SPT Ly3; lia| exact SA].
                + replace (SP - 65472 + (FA - 8192 - (SP - 65472))) with (FA - 8192) by lia. exact SB.
              - replace (SP - 65472 + (FA - 8192 - (SP - 65472) + 8192)) with FA by lia.
                apply KSH; [clear - LOSP' ATL Fa1; lia| clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1; lia
                           | clear - SPT Ly3; lia| exact SC]. }
            split.
            { intros a Ha HC HX. assert (E : m'' (Mem.wa a) = m (Mem.wa a)) by exact (KALLS a Ha HC HX).
              split; [exact E|]. intros W. rewrite (ZcC2KeepA.wview_eqA m m'' _ E). exact W. }
            split.
            { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.zlength_rev_append. replace (zlength (@nil Z)) with 0 by reflexivity.
              clear - CL CAO' CLF. lia. }
            split.
            { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.bytes_rev_append; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_out _ _ _ CX)| constructor]. }
            split.
            { assert (DSC : rw_cells psegs mc dst ([CB (length (ZcC2LoopA3.LU.c2_out X))
                                                       (Stdio.to_bytes (ZcC2LoopA3.LU.c2_out X))]
                                                   ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopA3.LU.c2_out X))) junkX])).
              { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs mc dst _ _)). split; [exact OUTX|].
                cbn [Lib.Cells.cells_size Cells.csize].
                replace (dst + Z.of_nat (length (ZcC2LoopA3.LU.c2_out X) + 0)) with (dst + zlength (ZcC2LoopA3.LU.c2_out X))
                  by (unfold zlength; rewrite Nat.add_0_r; ring).
                exact ROOMX. }
              assert (CSZ : Z.of_nat (Lib.Cells.cells_size ([CB (length (ZcC2LoopA3.LU.c2_out X))
                                                                 (Stdio.to_bytes (ZcC2LoopA3.LU.c2_out X))]
                                                             ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopA3.LU.c2_out X))) junkX]))
                            = dlen).
              { cbn [Lib.Cells.cells_size Cells.csize app]. rewrite !Nat.add_0_r. clear - CL CAO' CLF ZO.
                unfold zlength in *. lia. }
              apply (ZcC2KeepA.rw_cells_keep_pw mc m''); [clear - DSTI IH0; lia| rewrite CSZ; clear - DST47; lia| | exact DSC].
              rewrite CSZ. intros x Hx.
              assert (HCd : AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA (bv_unsigned x)).
              { right. right. left. exists (AB.mkABlock (AB.ABHeap pd) Ad kd). split; [|cbn [AB.ab_addr AB.ab_size]; clear - Hx Hd1 Hd2; lia].
                apply in_or_app. left. apply (in_map to_ablock (LB ++ LBL) (pd, Ad, kd)). apply in_or_app. left. exact INd. }
              pose proof (FLdis (AB.mkABlock (AB.ABHeap pd) Ad kd)
                            ltac:(right; apply in_or_app; left; apply (in_map to_ablock (LB ++ LBL) (pd, Ad, kd));
                                  apply in_or_app; left; exact INd)) as FLd.
              cbn [AB.ab_addr AB.ab_size] in FLd.
              rewrite (AG6 x ltac:(cbn [in_franges]; unfold ZcC2EntA2.zfsh; change (2 ^ 3) with 8;
                                   clear - Hx HHd Hd1 Hd2 FIN1 FIN2 FLd BKd FB AHi; Z.div_mod_to_equations; lia)).
              transitivity (M4 x).
              - rewrite <- (zw_u x).
                exact (proj1 (KPE (bv_unsigned x) (OP.u64_range x) HCd ltac:(clear - Hx HHd Hd1 Hd2 FIN1 FIN2; lia))).
              - apply AG4. cbn [in_franges]. clear - Hx AP2. lia. }
            split.
            { assert (WRD : Mem.wr_at psegs M4 dlc 8) by exact (wr_at_transport psegs mc M4 _ _ WRc WM4).
              pose proof (rw8_of_wrA M4 dlc (zs_total_out (c2_z X)) WRD CT4) as D4.
              apply (ZcC2KeepA.rw_cells_keep_pw M4 m''); [clear - DLCI IH0; lia| cbn; clear - DLC47; lia| | exact D4].
              intros x Hx. cbn in Hx.
              assert (HCc : AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA (bv_unsigned x))
                by (left; clear - Hx EDLC Fa1 DLC47; lia).
              rewrite (AG6 x ltac:(cbn [in_franges]; unfold ZcC2EntA2.zfsh; change (2 ^ 3) with 8;
                                   clear - Hx EDLC LOSP' ATL HHI' FB FLtop AHi; Z.div_mod_to_equations; lia)).
              rewrite <- (zw_u x).
              exact (proj1 (KPE (bv_unsigned x) (OP.u64_range x) HCc ltac:(clear - Hx EDLC LOSP' ATL FB; lia))). }
            split; [intros C; exfalso; exact (C eq_refl)|].
            split; [destruct (c2_err X =? Z_STREAM_END); [clear; unfold Z_OK; lia| exact ERRX]|].
            split.
            { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.zlength_rev_append. replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.add_0_r.
              apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_tot _ _ _ CX). clear - DL. lia. }
            split; [apply Z.le_refl| reflexivity].
  Qed.

  Theorem compress2z_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2WrapA.compress2z_stmtA AI RESV.
  Proof.
    unfold ZcC2WrapA.compress2z_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen level inb junk PRE TT DC CK BUF LV.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    change ZcC2WrapA.ZC_STACK_Z with 65472 in LOSP, SZ, SW.
    destruct BUF as (INB & INBB & INL & SRC0 & DSTC & DL & DST0 & DLC & D8 & CSRC & CDST & CDLC & AP1 & AP2 & AP3
                     & SRCI & DSTI & DLCI & SRC47 & DST47 & DLC47 & SLS & SLD & (DSZ0 & DAM & DRNG & DRDS) & HBS & HBD
                     & EDLC).
    pose proof (HFAKE _ _ _ _ _ AH) as (DAF & DA8 & DAK).
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
    assert (DLC0 : 0 <= dlc).
    { let v := eval vm_compute in AddrAU.img_hi in assert (Eih0 : AddrAU.img_hi = v) by reflexivity. lia. }
    (* zlib 1.4: compress2_z's argument checks want src, dst < 2^47 strictly: both buffers lie in heap blocks, below
       ATOP *)
    assert (SDL : src < 2 ^ 47 /\ dst < 2 ^ 47).
    { pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (_ & _ & Lt47 & _).
      pose proof HBS as (ps0 & As0 & ks0 & INs0 & _ & Hs02).
      pose proof HBD as (pd0 & Ad0 & kd0 & INd0 & _ & Hd02).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH
                    (in_or_app _ _ _ (or_introl (in_map to_ablock (LB ++ LBL) (ps0, As0, ks0)
                                                   (in_or_app _ _ _ (or_introl INs0)))))) as (_ & _ & Bs03).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH
                    (in_or_app _ _ _ (or_introl (in_map to_ablock (LB ++ LBL) (pd0, Ad0, kd0)
                                                   (in_or_app _ _ _ (or_introl INd0)))))) as (_ & _ & Bd03).
      cbn [to_ablock AB.ab_addr AB.ab_size fst snd] in Bs03, Bd03.
      clear - Bs03 Bd03 Hs02 Hd02 ZIN DL ATL LOSP SPT Lt47. cbv beta delta [ZIface.zlength Prelim.zlength] in *.
      lia. }
    (* the whole run, at the empty table *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.compress2_run (d_alloc_n d) (d_sched32 d) (d_cfg d) dlen inb level)
      as (aR & gR & E & _ & _ & _ & es & fr & HA & _ & _ & _ & HL & HB).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) in E.
    destruct (HB ltac:(lia) INBB) as (Hfr & _ & _). subst fr.
    apply (ZcLiftA.zliftD_tblA (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d aR gR
             RNG s _ _ E).
    { rewrite HL, <- (app_nil_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.frees_of es)). apply (proj2 (frees_ok_lifoA es [] [] HA)). exact I. }
    (* the prologue, to deflateInit2_'s entry *)
    eapply ZcLiftA.implMDA_evtF.
    { exact (ZcC2TopA1.c2_to_dinit AI HSM2 AMEMSET FFA L RNG (psa_m s) _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src (zlength inb) level dlen AH SMF MI RT STK ATL HHI
               LOSP SPT SP16 SZ TP RLO RIM RFK ltac:(lia) DAF DLC D8 DLCI DLC47 DL
               (ShadowA.shz0_shz psegs m dlc 8 DLC0 ltac:(clear; lia) DSZ0) DAM DRNG DRDS
               ltac:(intros x Hx; exact (aclient_addr_mono _ _ _ _ x (lbk_sub LB LBL FK) (CDLC x Hx)))
               (conj SRC0 (proj1 SDL))
               ltac:(clear - INL ZIN; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
               (conj DST0 (proj2 SDL))). }
    intros ms1 POST1.
    destruct POST1 as (F & R & M & a & b & -> & RFR & K1 & K2 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K8 & K9
                       & K18 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K3 & K4 & HA1 & F0 & F64 & ABK
                       & FIN1 & FIN2 & SV & C24 & C48 & ZS & SZS & FLW & SWF & FMP & CDL & MI1 & RT1 & SZ1 & AGM & FKK & G1).
    set (SP := bv_unsigned sp) in *. set (FA := ZcKitA.fz_of SP) in *.
    pose proof (ZcKitA.fz_of_bounds SP) as (Fa1 & Fa2). fold FA in Fa1, Fa2. unfold ZcKitA.ZC_SAVE in Fa1.
    assert (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                              ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M).
    { intros x Hx. cbn [in_franges] in Hx. apply AGM; [lia| intros Y; apply Hx; right; exact Y]. }
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi. unfold AB.AIMG_HI in AF1.
    (* the image cells deflateInit2_ reads, across the prologue *)
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges ((FA - 4096, SP - FA + 4096)
                     :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      unfold shadow_of, SHB, AF.FAKESZ, HIGHMEM_LO, ZcStmtA.ZC_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
      Z.div_mod_to_equations. lia. }
    (* the register file at deflateInit2_'s entry, in mkR form *)
    destruct RFR as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                     & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->).
    assert (E1 : x1 = zw ZcC2EntA3.pcz_c2di_ret) by exact K1. assert (E2 : x2 = zw FA) by exact K2.
    assert (E10 : x10 = zw (F + 32)) by exact K10. assert (E11 : x11 = zw level) by exact K11.
    assert (E12 : x12 = zw 8) by exact K12. assert (E13 : x13 = zw 15) by exact K13.
    assert (E14 : x14 = zw 8) by exact K14. assert (E15 : x15 = zw 0) by exact K15.
    assert (E16 : x16 = zw AddrAU.d_compress____str) by exact K16. assert (E17 : x17 = zw 112) by exact K17.
    assert (E8 : x8 = zw SP) by exact K8. assert (E9 : x9 = zw FA) by exact K9.
    assert (E18 : x18 = zw F) by exact K18. assert (E19 : x19 = zw dlc) by exact K19.
    assert (E20 : x20 = zw (zlength inb)) by exact K20. assert (E21 : x21 = zw dlen) by exact K21.
    assert (E22 : x22 = zw src) by exact K22. assert (E23 : x23 = zw level) by exact K23.
    assert (E24 : x24 = zw (F + 32)) by exact K24. assert (E25 : x25 = zw (ZcC2EntA2.zfsh F)) by exact K25.
    assert (E26 : x26 = zw F) by exact K26. assert (E27 : x27 = zw (dlc / 2 ^ 3 + 2147450880)) by exact K27.
    assert (E3 : x3 = gp) by exact K3. assert (E4 : x4 = tp) by exact K4.
    clear K1 K2 K10 K11 K12 K13 K14 K15 K16 K17 K8 K9 K18 K19 K20 K21 K22 K23 K24 K25 K26 K27 K3 K4.
    subst x1 x2 x3 x4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    (* ---- what deflateInit2_zcA takes, at M ---- *)
    assert (RWM : forall A cs, rw_cells psegs m A cs -> 0 <= A -> A + Z.of_nat (Lib.Cells.cells_size cs) <= AddrAU.img_hi ->
                    rw_cells psegs M A cs).
    { intros A cs H HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegs _ m M); [exact H| exact AGM'|].
      intros x Hx. apply (IMGK A (Z.of_nat (Lib.Cells.cells_size cs)) HA0 HAn). lia. }
    assert (EPB : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
      by (vm_compute; repeat split; discriminate).
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT M (sd_blocks d [])).
    { destruct AEF as (A1 & A2 & A3 & (rest & Hr & A4)).
      (*               (as ZcU2MainA): EPB / Hr alone (2.1 s u each); the 4096-byte cell's size by change, not cbn (4.0 s u) *)
      assert (B1 := RWM _ _ A1 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB3-L387"; lia ])
                               ltac:(first [ (cbn; clear - EPB Hr; lia) | idtac "FB4-L387"; (cbn; lia) ])).
      assert (B2 := RWM _ _ A2 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB5-L387"; lia ])
                               ltac:(first [ (cbn; clear - EPB Hr; lia) | idtac "FB6-L387"; (cbn; lia) ])).
      assert (B3 := RWM _ _ A3 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB7-L388"; lia ])
                               ltac:(first [ (cbn; clear - EPB Hr; lia) | idtac "FB8-L388"; (cbn; lia) ])).
      assert (B4 := RWM _ _ A4 ltac:(first [ (clear - EPB Hr; lia) | idtac "FB9-L388"; lia ])
        ltac:(first [ (clear - EPB Hr; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                    | idtac "FB10-L388"; (cbn; lia) ])).
      destruct d. exact (conj B1 (conj B2 (conj B3 (ex_intro _ rest (conj Hr B4))))). }
    assert (ERR1 : exists errv, rw_cells psegs M RERRNO_A [C4 errv]).
    { destruct ERR as (errv & HE). exists errv. apply RWM; [exact HE | vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    assert (EVP : 0 <= ZcStmtA.ZC_VER_C /\ ZcStmtA.ZC_VER_C + 1 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
    assert (VB1 : bytes_at psegs M ZcStmtA.ZC_VER_C [Z_to_bv 8 49]).
    { eapply (ShadowKitA.bytes_at_agree psegs _ m M); [exact VB| exact AGM'|]. intros i Hi. cbn in Hi.
      apply (IMGK ZcStmtA.ZC_VER_C 1); lia. }
    assert (VS1 : exists vk, u8ro psegs M (shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk]
                             /\ addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256).
    { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
      eapply (ShadowKitA.bytes_at_agree psegs _ m M); [exact HU| exact AGM'|]. intros i Hi. cbn in Hi.
      replace i with 0%nat by lia. rewrite Z.add_0_r. intros Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      pose proof DAM as DA.
      (*               (as ZcU2MainA): the frame / layout facts alone first (was 3.8 s u) *)
      (* HHI' / LOSP' come later in this proof (l.470): their folded forms here *)
      first [ (clear - Hin DA DAF EVP Fa1 Fa2 LOSP ATL ALo AHi HHI AF1 AF2 SPT Ly3;
               unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, ZcStmtA.ZC_STACK_A in *;
               rewrite !Z.shiftr_div_pow2 in Hin by lia; change (2 ^ 3) with 8 in Hin;
               Z.div_mod_to_equations; lia)
            | idtac "FB11-L404";
              (unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, ZcStmtA.ZC_STACK_A in *;
               rewrite !Z.shiftr_div_pow2 in Hin by lia; change (2 ^ 3) with 8 in Hin;
               Z.div_mod_to_equations; lia) ]. }
    (* the stack below deflateInit2_'s sp: mapped, and its 8 KiB shadow zero *)
    assert (STK1 : stk psegs M lo FA)
      by (apply (ZcC2TopA0.stk_growZ m M lo SP FA STK G1); unfold HIGHMEM_LO in HHI; lia).
    assert (SZD : stk_shz0 psegs M FA 8192).
    { unfold stk_shz0 in SZ, SZ1 |- *. replace (FA - 8192) with (FA - 8192) by lia.
      assert (S0 : shz0 psegs m (FA - 8192) 4096).
      { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | reflexivity | lia];
          unfold ZcStmtA.ZC_STACK_A in *; Z.div_mod_to_equations; lia. }
      assert (S0' : shz0 psegs M (FA - 8192) 4096).
      { eapply (ShadowE1.shz0_agree psegs _ m M); [exact AGM' | | exact S0].
        assert (EN : Z.of_nat (nshz (FA - 8192) 4096) = 512).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        pose proof DAM as DA.
        intros x Hx Hin. rewrite EN in Hx. cbn [in_franges app FrameA.fake_out] in Hin.
        rewrite !ShadowSym.shadow_of_div in Hx, Hin. change (2 ^ 3) with 8 in Hx, Hin.
        clear - Hx Hin DA DAF Fa1 Fa2 LOSP ATL HHI AF2 AF1 ALo AHi SPT Ly3.
        unfold amem_rng, shadow_of, SHB, AF.FAKESZ, HIGHMEM_LO, ZcStmtA.ZC_STACK_A in *.
        rewrite ?Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia. }
      replace 8192 with (4096 + 4096) by lia.
      apply (ShadowKitA.shz0_app psegs M (FA - 8192) 4096 4096); [clear - Fa1 LOSP HHI; unfold HIGHMEM_LO, ZcStmtA.ZC_STACK_A in *; lia | lia | lia
        | clear - Fa2; Z.div_mod_to_equations; lia | clear - Fa2; Z.div_mod_to_equations; lia
        | clear - Fa1 SPT Ly3; lia | exact S0' |].
      replace (FA - 8192 + 4096) with (FA - 4096) by lia. exact SZ1. }
    (* the heap in deflateInit2_zcA's list shape: the caller's blocks as LB, no library list, the frame in FK *)
    assert (HAP : AHEAPa L RNG (psa_m s) (map to_ablock ((LB ++ LBL) ++ []) ++ (FKBo 2 F :: FK)) M).
    { eapply (AM.AI_perm AI); [| exact HA1]. rewrite app_nil_r. apply Permutation_middle. }
    (* the image's tables, across the prologue (it writes no image shadow) *)
    assert (IOT : ZcC2KeepA.img_sh_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                                          ++ [(shadow_of (FA - 4096), 512); (dlc, 8)])).
    { intros x Hx Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      clear - Hx Hin DAF DAM AF1 Fa1 LOSP HHI.
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, ZcStmtA.ZC_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    pose proof (ZcC2KeepA.trees_tab_agreeA _ m M AGM' IOT TT) as TT1.
    pose proof (ZcC2KeepA.ck_tabs_agreeA _ m M AGM' IOT CK) as CK1.
    assert (DC1 : DeflPremA.dcfg_okA M).
    { pose proof DC as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HA1)|].
      eapply (ZcC2KeepA.img_shz0_agree _ m M); [exact AGM'| exact IOT| vm_compute; discriminate| reflexivity
                                               | vm_compute; discriminate| exact DCS]. }
    (* ---- W2: deflateInit2_(F + 32, level, Z_DEFLATED, 15, 8, 0, compress.c's version, 112) ---- *)
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'. pose proof LOSP as LOSP'. unfold ZcStmtA.ZC_STACK_A in LOSP'.
    assert (UFA : bv_unsigned (zw FA) = FA) by (apply u_zw_small; clear - Fa1 LOSP' HHI' SPT Ly3; lia).
    assert (SDB : d_blocks (sd_blocks d []) = [] /\ d_sched32 (sd_blocks d []) = d_sched32 d
                  /\ d_alloc_n (sd_blocks d []) = d_alloc_n d /\ d_cfg (sd_blocks d []) = d_cfg d)
      by (destruct d; repeat split).
    destruct SDB as (SB1 & SB2 & SB3 & SB4).
    pose proof RFK as (RF1 & RF2 & RF3).
    assert (RPV : rng RNG (F + 32) A_i2wStmt.ZSTRM_SIZE_A).
    { apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia. }
    assert (RSV : rng RNG (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))).
    { apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
        unfold nshz, shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB, A_i2wStmt.ZSTRM_SIZE_A,
          AF.FAKESZ in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations;
        lia. }
    (* r4 (deflateInit2_zcA's slice premise, unit-d's YES       ): the z_stream's slice at deflateInit2_'s entry *)
    assert (SLZ0 : ZdStmtA.slice_okA RNG M (F + 32) 112).
    { apply (ZcDeflA1K.slice_of_frameZ RNG M F 256 (F + 32) 112 SZS SWF).
      - exact F64.
      - reflexivity.
      - lia.
      - lia.
      - lia.
      - lia.
      - clear - DAF FIN1 FIN2. unfold amem_rng, AF.FAKESZ in *. lia.
      - apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia.
      - apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, AF.FAKESZ in *;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    pose proof (DINIT L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) M (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp
                  tp x5 x6 x7 (zw SP) (zw FA) (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level)
                  (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) x28 x29 x30 x31 FR fc lo
                  (F + 32) level MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY AddrAU.d_compress____str a b) as H1.
    rewrite UFA, SB1, SB2, SB3, SB4 in H1.
    specialize (H1 HAP ARS HCI I AEF1 DS32 DAN
                   ltac:(clear - DAT; unfold A_d2wStmt.D2W_TICKS, ZcStmtA.ZC_TICKS_A in *; lia) DCF
                   (ids_ok_nil _) MI1 RT1 ERR1 STK1 ATL HHI
                   ltac:(clear - Fa1 LOSP'; unfold A_d2wStmt.D2W_LO_A,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia) ltac:(clear - Fa1 SPT; lia)
                   ltac:(clear - Fa2; Z.div_mod_to_equations; lia) ltac:(unfold A_d2wStmt.D2W_STACK_A; exact SZD) TP
                   ltac:(vm_compute; reflexivity) FRM TT1 DC1 CK1 MAL MAL0 FRE ltac:(clear - LV; lia) VB1 VS1 ZS
                   ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(clear - F0; lia) SZS
                   ltac:(clear - DAF FIN1 FIN2; unfold amem_rng, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ, SHB, HIGHMEM_LO in *;
                         lia)
                   ltac:(clear - FIN1 AF1; lia)
                   ltac:(clear - FIN2 AF2 ATL; unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia)
                   ltac:(exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                         cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; unfold A_i2wStmt.ZSTRM_SIZE_A;
                         clear - F0; lia)
                   RLO RLS RIM RIS RPV RSV SLZ0 ltac:(clear - LV; lia) ltac:(clear - LV; unfold MAX_WBITS; lia)
                   ltac:(clear - LV; unfold DEF_MEM_LEVEL; lia) ltac:(clear - LV; unfold Z_DEFAULT_STRATEGY; lia)).
    match type of H1 with implMDA _ _ _ ?Q _ => set (Q1 := Q) in H1 end.
    match goal with |- implMDA _ _ _ ?Q _ => set (QT := Q) end.
    pose proof (di_bad_c2A level LV) as Hbad.
    (* the failure tail: deflateInit2_ refused, nothing granted is kept (proved last) *)
    assert (FAILK : forall r1 d1 sF RNGF msF, Q1 ((None, r1), d1) sF RNGF msF ->
              implMDA RNGF (zliftD (amallocD RESV) afreeD req_zc G0 (fun _ => ZIface.sret (zr_rc r1, @nil Z, 0)) d1)
                sF QT msF).
    { intros r1 d1 sF RNGF msF POSTF.
      clear - POSTF UFA SB3 AH DAF DA8 FIN1 FIN2 F0 F64 ABK HA1 AF1 AF2 ALo AHi Ly3 Fa1 Fa2 AGM' FKK SZ SZ1 STK G1 SV FLW
        SWF FMP CDL DLC D8 DSTC DL CDST CDLC DSTI DLCI DST47 DLC47 AP2 LOSP' HHI' ATL SPT SP16 RA2 RLO RLS RF1 RF2 FFA FREL DAM.
      exact (c2m_failA L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src dlen level inb junk AH STK ATL SPT SP16 SZ RA2 RLO RLS DSTC DL DLC D8 CDST CDLC AP2 DSTI DLCI DST47 DLC47 DAM DAF DA8 F M HA1 F0 F64 ABK FIN1 FIN2 SV FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB3 RF1 RF2 r1 d1 sF RNGF msF POSTF). }
    (* ---- the ghost runs of deflateInit2_m, by the schedule's five bits; then ONE zliftD from two ---- *)
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 0) eqn:FD0.
      { (* the state block denied: Z_MEM_ERROR, nothing granted *)
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.init_fail0 (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level [] Hbad FD0)
          as E1.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
          in E1.
        eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                  (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                               Z_DEFAULT_STRATEGY)
                  (fun ri _ => ZIface.sret (zr_rc (snd ri), @nil Z, 0)) (fun hk => compress2_m hk dlen inb level)
                  (sd_blocks d []));
          [rewrite SB3, SB2, SB4; exact E1| | rewrite SB2, SB4; reflexivity| exact H1| ].
        - rewrite SB3, SB2, SB4. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). cbv beta iota zeta.
          reflexivity.
        - intros d1 sF RNGF msF POSTF. exact (FAILK _ d1 sF RNGF msF POSTF). }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.init_granted (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level [] Hbad FD0)
        as HI.
      rewrite app_nil_r in HI.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 0 []) with (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
        in HI.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 1 || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 2
                || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 3
                || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.den (d_alloc_n d) (d_sched32 d) (d_cfg d) 4) eqn:FDx.
      { (* an array block denied: deflateInit2_ frees what it got, Z_MEM_ERROR *)
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.k5_fail (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level FDx
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.dinit_evs (d_alloc_n d) (d_sched32 d) (d_cfg d))) in HI.
        match type of HI with _ = Prog.MRet ((None, ?R), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh _ _ _ 5 ?LL) =>
          revert HI; generalize LL as L5; generalize R as R2; intros R2 L5 HI end.
        eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                  (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                               Z_DEFAULT_STRATEGY)
                  (fun ri _ => ZIface.sret (zr_rc (snd ri), @nil Z, 0)) (fun hk => compress2_m hk dlen inb level)
                  (sd_blocks d []) (None, R2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh (d_alloc_n d) (d_sched32 d) (d_cfg d) 5 L5)
                  (zr_rc R2, @nil Z, 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.tk (d_alloc_n d) 5) []);
          [rewrite SB3, SB2, SB4; exact HI| | rewrite SB2, SB4; reflexivity| exact H1| ].
        - rewrite SB3, SB2, SB4. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ HI). cbv beta iota zeta.
          reflexivity.
        - intros d1 sF RNGF msF POSTF. exact (FAILK _ d1 sF RNGF msF POSTF). }
      (* all five granted: the stream, the loop, deflateEnd *)
      apply Bool.orb_false_elim in FDx as [FDx FD4]. apply Bool.orb_false_elim in FDx as [FDx FD3].
      apply Bool.orb_false_elim in FDx as [FD1 FD2].
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.k5_ok (d_alloc_n d) (d_sched32 d) (d_cfg d) (mkZCall [] 0 zstrm0) level FD1 FD2 FD3 FD4
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.dinit_evs (d_alloc_n d) (d_sched32 d) (d_cfg d))) in HI.
      set (SOK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.sOK (d_alloc_n d) (mkZCall [] 0 zstrm0) level) in HI.
      set (x0 := mkC2 SOK (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) dlen (ZIface.zlength inb) 0 0 0 [] Z_OK).
      set (X := compress2_loop (Z.to_nat (dlen + ZIface.zlength inb + 2)) inb x0).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.CI_init (d_alloc_n d) dlen inb level Hbad ltac:(lia)) as C0.
      assert (CX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.CI (LibInvD.def_blks SOK) dlen X) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.c2_loop_CI; [exact INBB| exact C0]).
      pose proof (DeflateInv.cf_check _ (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_DI _ _ _ CX))) as CHK.
      set (RES := ((if c2_err X =? Z_STREAM_END then Z_OK else c2_err X), List.rev_append (c2_out_rev X) [],
                   zs_total_out (c2_z X))).
      eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED MAX_WBITS DEF_MEM_LEVEL
                             Z_DEFAULT_STRATEGY)
                (fun _ hk => ZIface.sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => ZIface.sret RES))
                (fun hk => compress2_m hk dlen inb level) (sd_blocks d []) _ _ RES _ (ZLogFacts.dend_frees (c2_s X)));
        [rewrite SB3, SB2, SB4; exact HI| | | exact H1| ].
      - rewrite SB3, SB2, SB4. unfold compress2_m. rewrite (ZLogFacts.sbind_run _ _ _ _ _ HI). cbv beta iota zeta.
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
        reflexivity.
      - rewrite SB2, SB4.
        rewrite (ZLogFacts.sbind_run _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
        cbn [zg_tick zg_sched32 zg_cfg zg_log ZIface.sret]. rewrite app_nil_r. reflexivity.
      - intros d1 sS RNGS msS POSTS.
        clear - POSTS UFA SB1 SB2 SB3 SB4 AH DAF DA8 FIN1 FIN2 F0 F64 ABK HA1 AF1 AF2 ALo AHi Ly3 Fa1 Fa2 AGM' FKK SZ SZ1 STK G1
          SV FLW SWF FMP CDL DLC D8 DSTC DL DST0 CDST CDLC DSTI DLCI DST47 DLC47 AP1 AP2 AP3 LOSP' HHI' ATL SPT SP16 RA2 RLO
          RLS RIM RIS RF1 RF2 RF3 FFA FREL DAM C24 INB INBB INL SRC0 SRCI SRC47 CSRC HBS HBD EDLC DSZ0 DRNG DRDS DLC0 DEF DEND HHB CHK CX C0 SW
          TP FRE FRM HCI DAK SZS.
        unfold Q1, ZcHkStmtA.d2z_postA in POSTS. cbv beta iota zeta in POSTS.
        destruct POSTS as (FPL & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                           & fc' & m' & nb & NL & -> & FRM' & ED1 & TK1 & IDB & NDB & LBR1 & HP2 & SO2 & AEF2 & MI2 & RT2
                           & ERR2 & ST2 & SZ2 & KP2 & WR2 & TT2 & DC2 & CK2 & RCB & RC0 & PERM & SREP & GZ0).
        rewrite UFA in ST2, SZ2, KP2. rewrite SB3 in TK1.
        set (IMP := fun ms' => implMDA RNGS (zliftD (amallocD RESV) afreeD req_zc G0
                       (fun hk => sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => sret RES)) d1) sS QT ms').
        apply (ZcLiftA.implMDA_evtF RNGS _ sS QT IMP); [| intros ms' H; exact H].
        rewrite RC0.
        replace (ret_pc (zw ZcC2EntA3.pcz_c2di_ret)) with (zw ZcC2LoopA1.pcz_c2di_r)
          by (apply bv_eq; vm_compute; reflexivity).
        assert (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK
                       /\ 0 <= RERRNO_A) by (vm_compute; repeat split; discriminate).
        assert (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP) by (clear - FIN1 FIN2 AF1 AF2; unfold AF.FAKESZ in *; lia).
        (* W2 kept the frame above its sp and the fake frame outside the stream *)
        assert (FRAMEK : forall x : word, FA <= bv_unsigned x < SP -> m' x = M x).
        { intros x Hx. rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _)).
          - left. clear - Hx SPT Ly3. lia.
          - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx FB EPB2 ATL LOSP' Fa1. lia. }
        assert (FM' : forall x : word, F <= bv_unsigned x < F + 256 -> m' x <> None).
        { intros x Hx.
          (* BOTH (b3), rule 14: the memory hypothesis M named once here, so the `all:` sentences below hold no
             bare `M` (Spec.Monad declares a global of that name) *)
          pose (Mem0_b3 := M).
          destruct (Z_lt_le_dec (bv_unsigned x) (F + 32)) as [C1|C1];
            [| destruct (Z_lt_le_dec (bv_unsigned x) (F + 32 + 112)) as [C2|C2]].
          2: { apply (ZdDeflRepA.mapped_of_wr_atA m' (F + 32) 112 WR2 ltac:(right; clear - FB; lia)). lia. }
          all: rewrite <- (zw_u x); intros EN0; apply (FMP x Hx); rewrite <- (zw_u x).
          all: assert (KX : Mem0_b3 (Z_to_bv 64 (bv_unsigned x)) = m' (Z_to_bv 64 (bv_unsigned x)))
                 by (symmetry; refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _));
                     [right; right; left; exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                      cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; lia
                     | unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA; first [clear - Hx C1 FB EPB2; lia | clear - Hx C1 C2 FB EPB2; lia]]).
          all: unfold Mem0_b3 in KX; change (Z_to_bv 64 (bv_unsigned x)) with (zw (bv_unsigned x)) in KX;
               rewrite KX; exact EN0. }
        (* ---- the cursors (+0x1c4 .. +0x208) ---- *)
        assert (C24' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs m' (FA + 24) 8 dst).
        { apply (ZcC2TopA1.cell_keep_pw M m'); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; cbn; lia| | exact C24].
          intros x Hx. cbn in Hx. apply FRAMEK. clear - Hx Fa1. lia. }
        (* release path: deflateInit2_'s fpk; F's frame (an ablk) and the stack are zone-apart *)
        assert (RS40 : rng RNGS (F + 32) 40).
        { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
            [eapply AB.ablk_sub; [exact ABK| clear; lia| clear; lia]|].
          apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
        assert (R24 : rng RNGS (FA + 24) 8).
        { apply (ZcC2KeepA.rng_fpk_atop L RNG RNGS _ _ FPL); [clear - Fa1 LOSP' ATL; lia|].
          apply (rng_sub _ _ _ _ _ RLO); clear - Fa1 LOSP' SPT; lia. }
        pose proof (ZIface.zlength_nonneg inb) as ZIN.
        destruct (@ZcC2LoopA1.c2_setup (OP.mkFP FR' fc') RNGS m'
                    (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 0) a1' a2' a3' a4'
                         a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32))
                         (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6')
                    FA (F + 32) src dst eq_refl eq_refl eq_refl eq_refl ltac:(clear - Fa1 LOSP' HHI'; lia)
                    ltac:(clear - Fa1 SPT Ly3; lia) ltac:(clear - FB; lia) ltac:(clear - FB AHi; lia)
                    ltac:(clear - F64; Z.div_mod_to_equations; lia)
                    ltac:(clear - SRC0 SRC47 ZIN; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                    ltac:(clear - DSTI DST47 DL; lia) ltac:(left; clear - FB ATL LOSP' Fa1; lia)
                    C24' ltac:(intros y Hy; apply FM'; lia) R24 RS40)
          as (R1 & M1 & MS1 & G22 & KEEP1 & CNI & CAI & CNO & CAO & AG1 & GR1).
        rewrite !BK.mkst_MS in MS1. apply (ZcC2LoopA3.evtF_pre _ _ _ _ MS1).
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGS _ _ MS1)
                      ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR1.
        cbn [ms_regs MS] in RFR1.
        rewrite (ZcC2LoopA3.rfull_getr_eq R1 (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0)
                   (OP.getr R1 11) a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen)
                   (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                   (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6' RFR1
                   (KEEP1 1%bv eq_refl) (KEEP1 2%bv eq_refl) (KEEP1 3%bv eq_refl) (KEEP1 4%bv eq_refl) (KEEP1 5%bv eq_refl)
                   (KEEP1 6%bv eq_refl) (KEEP1 7%bv eq_refl) (KEEP1 8%bv eq_refl) (KEEP1 9%bv eq_refl)
                   (KEEP1 10%bv eq_refl) eq_refl (KEEP1 12%bv eq_refl) (KEEP1 13%bv eq_refl) (KEEP1 14%bv eq_refl)
                   (KEEP1 15%bv eq_refl) (KEEP1 16%bv eq_refl) (KEEP1 17%bv eq_refl) (KEEP1 18%bv eq_refl)
                   (KEEP1 19%bv eq_refl) (KEEP1 20%bv eq_refl) (KEEP1 21%bv eq_refl) G22 (KEEP1 23%bv eq_refl)
                   (KEEP1 24%bv eq_refl) (KEEP1 25%bv eq_refl) (KEEP1 26%bv eq_refl) (KEEP1 27%bv eq_refl)
                   (KEEP1 28%bv eq_refl) (KEEP1 29%bv eq_refl) (KEEP1 30%bv eq_refl) (KEEP1 31%bv eq_refl)).
        (* ---- the loop's Section facts: the heap list after W2, the stream's blocks, the buffers' blocks ---- *)
        set (LBk := map to_ablock ((LB ++ LBL) ++ NL ++ []) ++ FKBo 2 F :: FK) in HP2.
        rewrite SB1, !app_nil_r in SREP.
        assert (NLD : forall q, In q (LB ++ LBL) -> forall blk, In blk NL ->
                        In (to_ablock blk) LBk /\ to_ablock blk <> to_ablock q).
        { intros q Hq blk Hb. split.
          - unfold LBk. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. left. exact Hb.
          - intros EQ. pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND. unfold LBk in ND.
            rewrite (map_app to_ablock (LB ++ LBL) (NL ++ [])), <- app_assoc in ND.
            apply (nodup_app_disj _ _ (to_ablock q) ND); [apply in_map; exact Hq|].
            rewrite <- EQ. apply in_or_app. left. apply in_map. apply in_or_app. left. exact Hb. }
        destruct HBS as (ps & As & ks & INs & Hs1 & Hs2).
        destruct HBD as (pd & Ad & kd & INd & Hd1 & Hd2).
        assert (INs' : In (AB.mkABlock (AB.ABHeap ps) As ks) LBk).
        { unfold LBk. apply in_or_app. left. apply (in_map to_ablock ((LB ++ LBL) ++ NL ++ []) (ps, As, ks)).
          apply in_or_app. left. apply in_or_app. left. exact INs. }
        assert (INd' : In (AB.mkABlock (AB.ABHeap pd) Ad kd) LBk).
        { unfold LBk. apply in_or_app. left. apply (in_map to_ablock ((LB ++ LBL) ++ NL ++ []) (pd, Ad, kd)).
          apply in_or_app. left. apply in_or_app. left. exact INd. }
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP2 INs') as (Bs1 & _ & Bs3).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP2 INd') as (Bd1 & _ & Bd3).
        cbn [AB.ab_addr AB.ab_size] in Bs1, Bs3, Bd1, Bd3.
        assert (LOD : lo + ZcDeflStmtA.DEFL_STACK_A <= FA)
          by (unfold ZcDeflStmtA.DEFL_STACK_A; clear - LOSP' Fa1; lia).
        assert (SRCW : forall y, src - 1 <= y < src + zlength inb -> ~ in_franges (ZcC2LoopA3.WL dst dlen L NL F FA) y).
        { intros y Hy Hin.
          destruct (hblk_outA AI L RNGS (psa_m sS) LBk m' ps As ks NL F FA lo y HP2 INs'
                      (NLD _ (in_or_app _ _ _ (or_introl INs))) (HHB _ _ _ _ _ _ _ _ HP2 INs') FIN1 FIN2 DAF ATL LOD
                      ltac:(clear - Hy Hs1 Hs2; lia)) as (O1 & O2 & O3).
          unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk in Hin.
          repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
          assert (N1 : ~ (F + 32 <= y < F + 32 + 112)) by (intros H; apply O1; left; exact H).
          assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y)
            by (intros H; apply O1; right; exact H).
          assert (N3 : ~ (dst <= y < dst + dlen)) by (clear - Hy AP1; lia).
          assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A))
            by (intros H; apply O3; clear - H; lia).
          clear - Hin N1 N2 N3 N4 O2. tauto. }
        assert (DSTW : forall y, dst - 1 <= y < dst + dlen ->
                         ~ in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y
                         /\ ~ in_franges (FrameA.fake_out L) y /\ ~ (src - 1 <= y < src + zlength inb)).
        { intros y Hy.
          destruct (hblk_outA AI L RNGS (psa_m sS) LBk m' pd Ad kd NL F FA lo y HP2 INd'
                      (NLD _ (in_or_app _ _ _ (or_introl INd))) (HHB _ _ _ _ _ _ _ _ HP2 INd') FIN1 FIN2 DAF ATL LOD
                      ltac:(clear - Hy Hd1 Hd2; lia)) as (O1 & O2 & _).
          split; [exact O1|]. split; [exact O2|]. clear - Hy AP1; lia. }
        assert (SLS1 : forall mc, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < zlength inb ->
                         ZdStmtA.slice_okA RNGS mc src (zlength inb)).
        { intros mc HPm Hn P n H1 H2 H3.
          exact (A_ksiteA.blk_factsK AI L RNGS (psa_m sS) LBk mc ps As ks P n HPm INs' ltac:(clear - H1 Hs1; lia)
                   ltac:(clear - H2 Hs2; lia) H3). }
        assert (SLD1 : forall mc, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < dlen -> ZdStmtA.slice_okA RNGS mc dst dlen).
        { intros mc HPm Hn P n H1 H2 H3.
          exact (A_ksiteA.blk_factsK AI L RNGS (psa_m sS) LBk mc pd Ad kd P n HPm INd' ltac:(clear - H1 Hd1; lia)
                   ltac:(clear - H2 Hd2; lia) H3). }
        (* release path: deflateInit2_'s fpk; the fake region (one ablk), its shadow, the dtls page, the stack and the
           image are zone-apart by numbers *)
        assert (FAKE1 : AF.afake_rng L RNGS /\ amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0).
        { split; [| exact (conj DAF DA8)].
          pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (DT & _).
          exact (ZcC2KeepA.afake_rng_fpk L RNG RNGS FPL DAK DT (conj RF1 (conj RF2 RF3))). }
        assert (RNG1 : rng RNGS lo (AB.al_top L - lo) /\ rng RNGS (shadow_of lo) (shadow_of (AB.al_top L) - shadow_of lo)
                       /\ rng RNGS AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
                       /\ rng RNGS (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)).
        { exact (ZcC2KeepA.rng4_fpk L RNG RNGS lo (AB.al_top L) FPL ltac:(clear - ATL; lia)
                   (conj RLO (conj RLS (conj RIM RIS)))). }
        (* ---- the loop's entry memory M1: what it keeps of the caller's m ---- *)
        pose proof (HHB _ _ _ _ _ _ _ _ HP2 INs') as HHs.
        pose proof (HHB _ _ _ _ _ _ _ _ HP2 INd') as HHd.
        assert (KM1 : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) ->
                        ~ (dlc <= bv_unsigned x < dlc + 8) -> ~ ZcHkStmtA.d2zX (F + 32) (bv_unsigned x) ->
                        ~ in_franges [(F + 32, 12); (F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x).
        { intros x HC N1 N2 N3. rewrite (AG1 x N3).
          assert (HC2 : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                          (bv_unsigned x)).
          { eapply aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA _ ltac:(clear - Fa1; lia) HC)].
            intros b Hb. rewrite ?app_nil_r. apply in_app_or in Hb. apply in_or_app.
            destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
          rewrite <- (zw_u x). transitivity (M (zw (bv_unsigned x))).
          - exact (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HC2 N2)).
          - exact (ZcC2KeepA.c2_keep_tK AI L RNG (psa_m s) _ m M SP FA lo dlc (bv_unsigned x) 65472 AH DAF AGM' FKK SZ
                     ltac:(clear; lia) SZ1 ATL
                     LOSP' ltac:(clear - SPT Ly3; lia) ltac:(clear - Fa1; lia) Fa2 (OP.u64_range x) HC N1). }
        assert (INB1 : Mem.bytes_at psegs M1 src (Stdio.to_bytes inb)).
        { apply (bytes_at_pwA m M1 src _ INB). intros x Hx.
          assert (LZ : Z.of_nat (length (Stdio.to_bytes inb)) = zlength inb)
            by (unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
          rewrite LZ in Hx.
          apply KM1.
          - exact (aclient_addr_mono _ _ _ _ _ (lbk_sub LB LBL FK) (CSRC (bv_unsigned x) ltac:(clear - Hx; lia))).
          - clear - Hx AP3. lia.
          - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx HHs Hs1 Hs2 FIN1 FIN2 EPB2 SRCI. lia.
          - cbn [in_franges]. clear - Hx HHs Hs1 Hs2 FIN1 FIN2. lia. }
        assert (FM1 : forall x : word, F <= bv_unsigned x < F + 256 -> M1 x <> None)
          by (intros x Hx; apply GR1; apply FM'; exact Hx).
        assert (STW1 : ShadowWrA.stk_shw psegs M1 FA ZcDeflStmtA.DEFL_STACK_A).
        { unfold ShadowWrA.stk_shw, ShadowWrA.shw in SW |- *.
          assert (EN1 : Z.of_nat (nshz (FA - ZcDeflStmtA.DEFL_STACK_A) ZcDeflStmtA.DEFL_STACK_A) = 4096).
          { unfold nshz, ZcDeflStmtA.DEFL_STACK_A. rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8. clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
          assert (EN0 : Z.of_nat (nshz (SP - 65472) 65472) = 8184).
          { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI'; lia).
            change (2 ^ 3) with 8. clear - SP16 LOSP' HHI'. Z.div_mod_to_equations. lia. }
          rewrite EN1. rewrite EN0 in SW.
          assert (W0 : Mem.wr_at psegs m (shadow_of (FA - ZcDeflStmtA.DEFL_STACK_A)) 4096).
          { apply (wr_at_subA m _ _ _ _ SW);
              unfold shadow_of, SHB, ZcDeflStmtA.DEFL_STACK_A, ZcStmtA.ZC_STACK_A;
              rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia); change (2 ^ 3) with 8;
              clear - Fa1 Fa2 LOSP' HHI' SP16; Z.div_mod_to_equations; lia. }
          assert (W1 : Mem.wr_at psegs M (shadow_of (FA - ZcDeflStmtA.DEFL_STACK_A)) 4096)
            by exact (wr_at_transport psegs m M _ _ W0 (ShadowKitA.wmono_grow psegs m M G1)).
          assert (IH : AddrAU.img_hi < 2147450880) by (vm_compute; reflexivity).
          assert (W2' : Mem.wr_at psegs m' (shadow_of (FA - ZcDeflStmtA.DEFL_STACK_A)) 4096).
          { apply (wr_at_pw M m' _ _ W1). intros x Hx WV. rewrite <- (zw_u x). rewrite <- (zw_u x) in WV.
            assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47
                         /\ 2147450880 <= bv_unsigned x < 17594333495296).
            { unfold shadow_of, SHB, ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF
                in Hx |- *.
              rewrite Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8 in Hx.
              clear - Hx Fa1 Fa2 LOSP' HHI' ATL SPT Ly3 ALo AHi. Z.div_mod_to_equations. lia. }
            refine (proj2 (KP2 (bv_unsigned x) (OP.u64_range x) _ _) WV).
            - right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
              split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
            - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. pose proof DAF as DAF'.
              unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
              clear - XB DAF' FIN1 FIN2 EPB2 IH. lia. }
          exact (wr_at_transport psegs m' M1 _ _ W2' (ShadowKitA.wmono_grow psegs m' M1 GR1)). }
        (* ---- the loop invariant at its entry (x0, both cursors' avail 0, M1 its own anchor) ---- *)
        assert (IH0 : AddrAU.img_hi < 2147450880) by (vm_compute; reflexivity).
        assert (WM1 : wmono psegs m' M1) by exact (ShadowKitA.wmono_grow psegs m' M1 GR1).
        pose proof (A_zallocA.agree_out_munch _ _ _ AG1) as MU1.
        assert (OLDC : exists ni ai no ao : word,
                   rw_cells psegs m' (F + 32 + AddrAUo.o_z_stream__next_in) [C8 ni]
                   /\ rw_cells psegs m' (F + 32 + AddrAUo.o_z_stream__avail_in) [C4 ai]
                   /\ rw_cells psegs m' (F + 32 + AddrAUo.o_z_stream__next_out) [C8 no]
                   /\ rw_cells psegs m' (F + 32 + AddrAUo.o_z_stream__avail_out) [C4 ao]).
        { pose proof (SREP (fun _ => None)) as (ds' & _ & (S0 & p0 & gh0 & SA) & _).
          pose proof SA as (ZS & _).
          destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & _) & _).
          exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))). }
        destruct OLDC as (ni0 & ai0 & no0 & ao0 & O1 & O2 & O3 & O4).
        assert (CUR1 : ZdDeflRepA.zs_cursorsA M1 (F + 32) src 0 dst 0).
        { unfold ZdDeflRepA.zs_cursorsA. split; [| split; [| split]].
          - change (F + 32 + AddrAUo.o_z_stream__next_in) with (F + 32 + 0) in O1 |- *. rewrite Z.add_0_r in O1 |- *.
            exact (ZdDeflRepA.rw8_of_cellA m' M1 _ src _ O1 WM1 CNI).
          - change (F + 32 + AddrAUo.o_z_stream__avail_in) with (F + 32 + 8) in O2 |- *.
            exact (ZdDeflRepA.rw4_of_cellA m' M1 _ 0 _ O2 WM1 CAI).
          - change (F + 32 + AddrAUo.o_z_stream__next_out) with (F + 32 + 24) in O3 |- *.
            exact (ZdDeflRepA.rw8_of_cellA m' M1 _ dst _ O3 WM1 CNO).
          - change (F + 32 + AddrAUo.o_z_stream__avail_out) with (F + 32 + 32) in O4 |- *.
            exact (ZdDeflRepA.rw4_of_cellA m' M1 _ 0 _ O4 WM1 CAO). }
        assert (SR1 : ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                        (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) M1 (LibRepA.bmapA nb NL) (fun _ => None) (F + 32)
                        (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK).
        { apply (ZcC2CurA.srep_cursA _ _ _ m' M1 _ _ _ _ _ _ src 0 dst 0 (SREP (fun _ => None)) MU1 WM1).
          - (*                each curz goal is arithmetic in F alone (3.0 s u with the whole context) *)
            repeat constructor; unfold ZcC2CurA.curz; cbn [fst snd]; first [ (clear; lia) | idtac "FB23-L1048"; lia ].
          - unfold amem_rng in *. clear - DAF FIN1 FIN2. lia.
          - exact CUR1. }
        assert (DST1 : rw_cells psegs M1 dst [CB (Z.to_nat dlen) junk]).
        { apply (ZcC2KeepA.rw_cells_keep_pw m M1); [clear - DSTI; lia| cbn; clear - DL DST47; lia| | exact DSTC].
          intros x Hx. cbn [Lib.Cells.cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
          apply KM1.
          - exact (aclient_addr_mono _ _ _ _ _ (lbk_sub LB LBL FK) (CDST (bv_unsigned x) ltac:(clear - Hx; lia))).
          - clear - Hx AP2. lia.
          - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx HHd Hd1 Hd2 FIN1 FIN2 EPB2 DSTI. lia.
          - cbn [in_franges]. clear - Hx HHd Hd1 Hd2 FIN1 FIN2. lia. }
        assert (DSP : rw_cells psegs M1 dst ([CB 0 []] ++ [CB (Z.to_nat dlen) junk])).
        { apply (ZcC2KeepA.rw_cells_recastA M1 dst [CB (Z.to_nat dlen) junk]); [exact DST1| |reflexivity].
          destruct DST1 as [[W _] _]. exact (conj eq_refl (conj (proj1 W) I)). }
        apply (proj1 (Malloc_ifaceP.rw_cells_app psegs M1 dst _ _)) in DSP. destruct DSP as [DS0 DS1].
        assert (MI1' : Mem.mem_inv psegs M1).
        { apply (IbRt6a.mem_inv_agree _ m' M1 AG1); [| exact MI2].
          intros y Hy. apply FM'. cbn [in_franges] in Hy. clear - Hy. lia. }
        assert (RT1' : RtCellsA.rt_cellsA M1).
        { apply (IbRt6a.rt_cellsA_agree _ m' M1 AG1); [| exact RT2].
          intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin FB. lia. }
        assert (ST1 : stk psegs M1 lo FA).
        { apply (ZcC2KeepA.stk_keep_pw m' M1 lo FA ST2); [clear - HHI' IH0; lia|].
          intros y Hy. apply AG1. cbn [in_franges]. clear - Hy FB ATL. lia. }
        assert (SZ1' : stk_shz0 psegs M1 FA ZcDeflStmtA.DEFL_STACK_A).
        { unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A. unfold stk_shz0, ZcStmtA.ZC_STACK_A in SZ.
          unfold stk_shz0, A_d2wStmt.D2W_STACK_A in SZ2.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
          assert (SA : shz0 Segs6a.s6a_segs m (FA - 32768) 24576).
          { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
              clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
          assert (SA1 : shz0 Segs6a.s6a_segs M1 (FA - 32768) 24576).
          { apply (ZcC2KeepA.shz0_keep_pw m M1 (FA - 32768) 24576); [| | | exact SA].
            - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8.
              clear - Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia.
            - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia).
              change (2 ^ 3) with 8. clear - Fa1 Fa2 LOSP' HHI' SPT Ly3. Z.div_mod_to_equations. lia.
            - intros x Hx.
              assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47
                           /\ 2147450880 <= bv_unsigned x < 17594333495296).
              { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
                rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8 in Hx.
                clear - Hx Fa1 Fa2 LOSP' HHI' ATL SPT Ly3 ALo AHi. Z.div_mod_to_equations. lia. }
              apply KM1.
              + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
                split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
              + clear - XB DAM. unfold amem_rng, SHB, HIGHMEM_LO in DAM. lia.
              + unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - XB DAF' FIN1 FIN2 EPB2 IH0. lia.
              + cbn [in_franges]. clear - XB DAF' FIN1 FIN2. lia. }
          assert (SB1' : shz0 Segs6a.s6a_segs M1 (FA - 8192) 8192).
          { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ m' M1); [exact AG1| | exact SZ2].
            intros x Hx Hin. cbn [in_franges] in Hin.
            unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8 in Hx. clear - Hx Hin DAF' FIN1 FIN2 Fa1 Fa2 LOSP' HHI' SPT Ly3.
            Z.div_mod_to_equations. lia. }
          replace 32768 with (24576 + 8192) by reflexivity.
          apply (ShadowKitA.shz0_app psegs M1 (FA - (24576 + 8192)) 24576 8192);
            [clear - Fa1 LOSP' HHI'; lia| lia| lia| clear - Fa2; Z.div_mod_to_equations; lia
            | clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1 SPT Ly3; lia| exact SA1|].
          replace (FA - (24576 + 8192) + 24576) with (FA - 8192) by lia. exact SB1'. }
        assert (HP1 : AHEAPa L RNGS (psa_m sS) LBk M1).
        { apply (AM.AI_frame AI L RNGS (psa_m sS) LBk m' M1 _ HP2 MU1 WM1).
          apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; right; left;
            exists (FKBo 2 F); (split; [unfold LBk; apply in_or_app; right; left; reflexivity|]);
            cbn [AB.ab_addr AB.ab_size]; change (AF.fk_fsize 2) with 256; clear - F0; lia. }
        assert (ISO1 : ZcC2KeepA.img_sh_out [(F + 32, 12); (F + 32 + 24, 12)]).
        { intros z Hz Hin. cbn [in_franges] in Hin. pose proof DAF as DAF'.
          unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
          unfold shadow_of, SHB in Hz. rewrite Z.shiftr_div_pow2 in Hz by (vm_compute; discriminate).
          change (2 ^ 3) with 8 in Hz. clear - Hz Hin DAF' FIN1 FIN2 IH0. Z.div_mod_to_equations. lia. }
        assert (DC1' : DeflPremA.dcfg_okA M1).
        { pose proof DC2 as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HP1)|].
          eapply (ZcC2KeepA.img_shz0_agree _ m' M1); [exact AG1| exact ISO1| vm_compute; discriminate| reflexivity
                                                     | vm_compute; discriminate| exact DCS]. }
        assert (MM0 : ZcC2LoopA3.c2_memA AI src dst dlen L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA lo M1 x0 0 0
                        M1).
        { unfold ZcC2LoopA3.c2_memA, x0. cbn [c2_s c2_z c2_in_pos c2_avail_in c2_avail_out c2_out_rev].
          refine (conj SR1 (conj GZ0 (conj _ (conj _ (conj _ (conj MI1' (conj RT1' (conj ST1 (conj SZ1' (conj HP1
                    (conj (ZcC2KeepA.trees_tab_agreeA _ m' M1 AG1 ISO1 TT2) (conj DC1'
                    (conj (ZcC2KeepA.ck_tabs_agreeA _ m' M1 AG1 ISO1 CK2) (conj (agree_out_refl _ _)
                    (conj (ZcC2LoopA3.fk_of_agree _ _ _ _ (agree_out_refl _ _)) (fun y H => H)))))))))))))))).
          - unfold ZcC2LoopA3.LU.c2_out. cbn [c2_in_pos c2_out_rev List.rev_append].
            replace (zlength (@nil Z)) with 0 by reflexivity. rewrite !Z.add_0_r. exact CUR1.
          - unfold ZcC2LoopA3.LU.c2_out. cbn [c2_out_rev List.rev_append]. exact DS0.
          - exists junk. unfold ZcC2LoopA3.LU.c2_out. cbn [c2_out_rev List.rev_append].
            replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.sub_0_r. exact DS1. }
        (* ---- the loop (W4 at each pass), to its exit with the model's final state X ---- *)
        (* ---- r3: deflate_hkA r1's extra facts for the loop: lb_ablk, the buffers' heap blocks, the z_stream's slice
           at the loop's entry memory ---- *)
        assert (LBA1 : forall b, In b LBk -> AB.ablk (AB.ab_addr b) (AB.ab_addr b + AB.ab_size b)).
        { intros b Hb. destruct b as [[p | c] A n].
          - pose proof (AM.AI_block AI _ _ _ _ _ p A n HP1 Hb) as (_ & (AB1 & _) & _). exact AB1.
          - pose proof (FFA _ _ _ _ _ c A n HP1 Hb) as (_ & _ & _ & _ & _ & _ & _ & FF1 & FF2).
            cbn [AB.ab_addr AB.ab_size]. eapply AB.ablk_sub; [exact DAK | lia | lia]. }
        assert (SBk : exists p A n, In (AB.mkABlock (AB.ABHeap p) A n) LBk /\ A <= src - 1 /\ src + zlength inb <= A + n)
          by (exists ps, As, ks; exact (conj INs' (conj Hs1 Hs2))).
        assert (DBk : exists p A n, In (AB.mkABlock (AB.ABHeap p) A n) LBk /\ A <= dst - 1 /\ dst + dlen <= A + n)
          by (exists pd, Ad, kd; exact (conj INd' (conj Hd1 Hd2))).
        assert (SLZ1 : ZdStmtA.slice_okA RNGS M1 (F + 32) 112).
        { assert (KS : forall x, F <= x < F + 256 ->
                    M1 (Mem.wa (shadow_of x)) = M (Mem.wa (shadow_of x))
                    /\ (wview psegs M (Mem.wa (shadow_of x)) <> None -> wview psegs M1 (Mem.wa (shadow_of x)) <> None)).
          { intros x Hx.
            assert (XB : SHB <= shadow_of x < HIGHMEM_LO).
            { pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO, shadow_of in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - Hx DAF' FIN1 FIN2. unfold SHB.
              Z.div_mod_to_equations. lia. }
            assert (US : bv_unsigned (Mem.wa (shadow_of x)) = shadow_of x).
            { change (Mem.wa (shadow_of x)) with (zw (shadow_of x)). apply u_zw_small. unfold SHB, HIGHMEM_LO in XB. lia. }
            destruct (KP2 (shadow_of x) ltac:(unfold SHB, HIGHMEM_LO in XB; lia)) as [K1 K2].
            - right. right. right. exists x. split.
              + right. right. do 3 eexists. split; [apply in_or_app; right; left; reflexivity|].
                rewrite ZcC2TopA1.fk_fsize2. lia.
              + unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, SHB,
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. lia.
            - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. pose proof DAF as DAF'.
              unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2, XB.
              clear - XB DAF' FIN1 FIN2 EPB2 IH0. lia.
            - split.
              + rewrite (AG1 (Mem.wa (shadow_of x))); [exact K1|]. rewrite US. cbn [in_franges]. pose proof DAF as DAF'.
                unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2, XB. clear - XB DAF' FIN1 FIN2. lia.
              + intros WV. apply WM1. exact (K2 WV). }
          destruct (ZcDeflA1K.frame_shadow_keepZ M M1 F 256 (F + 32) 112 SZS SWF
                      ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                      ltac:(clear - FIN1 FIN2 DAF; unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in *; lia) KS)
            as (SZM & SWM).
          apply (ZcDeflA1K.slice_of_frameZ RNGS M1 F 256 (F + 32) 112 SZM SWM).
          - exact F64.
          - reflexivity.
          - lia.
          - lia.
          - lia.
          - lia.
          - clear - DAF FIN1 FIN2. unfold amem_rng, AF.FAKESZ in *. lia.
          - (* release path: inside the fake region (one ablk) *)
            apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
              [eapply AB.ablk_sub; [exact DAK| clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia
                                  | clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia]|].
            apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia.
          - (* release path: inside the fake region's shadow *)
            apply (ZcC2KeepA.rng_fpk_fake L RNG RNGS _ _ FPL);
              [clear - FIN1 FIN2 F64 DA8; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
              |clear - FIN1 FIN2 F64 DA8; unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia|].
            apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, AF.FAKESZ in *;
              rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
        refine (ZcC2LoopA3.c2_loopA AI DEF HHB inb src dst dlen dlc L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA SP lo
                  level gp tp M1 _ _ _ _ _ INBB _ SRCW DSTW SLS1 SLD1 LBA1 SBk DBk SLZ1 FAKE1 RNG1 (conj INB1 (conj STW1 FM1))
                  (Z.to_nat (dlen + zlength inb + 2)) (LibInvD.def_blks SOK) IMP x0 M1 FR' fc'
                  (zw ZcC2EntA3.pcz_c2di_ret) t0' t1' t2' (zw 0) (OP.getr R1 11) a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                  _ C0 _ _ MM0 FRM' TP _).
        + intros b blk H. exact (LibRepAP.bmapA_In _ _ _ _ H).
        + intros blk H. exact (proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk H)).
        + unfold LBk. apply in_or_app. right. left. reflexivity.
        + exact (conj F0 (conj F64 (conj (proj1 FB) (conj (proj2 FB) (conj FIN1 FIN2))))).
        + unfold HIGHMEM_LO. clear - ATL HHI' LOD Fa1 Fa2 SPT Ly3. repeat split; lia.
        + clear - INL SRC0 SRCI Hs2 Bs3 ATL DL DST0 DSTI Hd2 Bd3. repeat split; lia.
        + unfold ZcC2LoopA3.LU.c2M, x0. cbn [c2_avail_in c2_sourceLen c2_avail_out c2_left]. clear - DL ZIN.
          cbv beta delta [ZIface.zlength Prelim.zlength] in *. rewrite Z2Nat.id by lia. lia.
        + unfold x0, SOK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.sOK. cbn [c2_s]. apply ZcHwlU.HWL_LM.
        + unfold ZcC2LoopA3.c2_bookA, ZcC2LoopA3.LU.c2_out, x0.
          cbn [c2_in_pos c2_avail_in c2_sourceLen c2_avail_out c2_left c2_out_rev List.rev_append]. clear - DL ZIN.
          replace (zlength (@nil Z)) with 0 by reflexivity. cbv beta delta [ZIface.zlength Prelim.zlength] in *.
          repeat split; try lia; try (left; reflexivity); try constructor.
        + (* ---- the loop's exit (+0x258): *destLen = next_out - dest (zlib 1.4), then deflateEnd (W3) ---- *)
          exact (c2m_exitA L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fc lo dst dlc src dlen level inb junk AH HCI STK ATL SPT SP16 SZ SW TP RA2 FRM FRE RLO RLS RIM RIS INB INBB INL SRC0 DSTC DL DST0 DLC D8 CSRC CDST CDLC AP1 AP2 AP3 SRCI DSTI DLCI SRC47 DST47 DLC47 DSZ0 DAM DRNG DRDS ps As ks INs Hs1 Hs2 pd Ad kd INd Hd1 Hd2 EDLC DAF DA8 DAK DLC0 F M HA1 F0 F64 ABK FIN1 FIN2 SV C24 SZS FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB1 SB2 SB3 SB4 RF1 RF2 RF3 C0 CX CHK d1 sS RNGS FPL t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 HP2 SO2 AEF2 MI2 RT2 ERR2 ST2 SZ2 KP2 WR2 TT2 DC2 CK2 RCB RC0 PERM SREP GZ0 EPB2 FB FRAMEK FM' C24' RS40 R24 ZIN R1 M1 MS1 G22 KEEP1 CNI CAI CNO CAO AG1 GR1 RFR1 NLD INs' INd' Bs1 Bs3 Bd1 Bd3 LOD SRCW DSTW SLS1 SLD1 FAKE1 RNG1 HHs HHd KM1 INB1 FM1 STW1 IH0 WM1 MU1 ni0 ai0 no0 ao0 O1 O2 O3 O4 CUR1 SR1 DST1 DS0 DS1 MI1' RT1' ST1 SZ1' HP1 ISO1 DC1' MM0 LBA1 SBk DBk SLZ1). }
  Qed.

  (** zlib 1.4: compress2 and compress, from the inner statement by their 32-byte wrappers (ZcC2WrapA) *)
  Theorem compress2_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.compress2_stmtA AI RESV.
  Proof. exact (ZcC2WrapA.compress2_of_z AI RESV compress2z_proofA). Qed.

  Theorem compress_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.compress_stmtA AI RESV.
  Proof. exact (ZcC2WrapA.compress_of_z AI RESV compress2z_proofA). Qed.
End MainA.
