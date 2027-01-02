(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2MainA.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2MainA.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged):      /     Qed: the placed ASan twin's proof-only     edits word for word (hunks 3 15-19 26, my                 ; the AU `Abbreviation DS` line kept, hunk 3 carries the ASan one); the theorem's Qed cut REGENERATED on this AU text (not ported: the ASan cut's moved lines hold ASan register / frame lines) by          's mk_ctxprobe / au_cutgen / a12_cutatop / a12_cutapply into three Section lemmas: u2z_genA (the GEN block), u2z_refA (the inflateInit_-refused branch), u2z_xA (the u2_XA bullet, given braces first); their statements are the goal contexts as Rocq printed them, the ATOP bounds by `@ATOP_lo rc` / `@ATOP_hi rc`; two proof-only edits: AEF1's B4 (the 4096-byte cell's size by change, the old closer as fallback) and the nshz count of FA - 8192 from the frame facts first (old sentence as fallback); DECIMALS (                   /        rules):                                               and r17          (image bounds, sentence-end literals, shadow sums) and a hand grep of the 11-15 and AU img_hi and image-length values: 0 hits, no 11-15 image / shadow / .got value written in decimal; no disassembly line in the comments; PROOF-USING PINS (           ): `Proof using <list>` on its 6 Section lemmas (the 3 cut lemmas and the 3 theorems), each list the one `Set Suggest Proof Using` printed for the unpinned text (the closed arity unchanged).
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                7 border Require(s) re-pointed at the twin's D17b/ texts, 37 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (13 patches). The proof over my both uncompress2 texts: the one unwinder row of the both uncompress2z_stmtA goes to the loop as it stands (no uchain is built; the four walk premises are not introduced), and the register rows name the both plan (x19 = destLen's cell, x21 = left, x22 = err after the exit, FA + 16 = sourceLen's shadow address). The theorems' statements are the template's names. *)
(* unit-d            (ZC on ASan, W5 top): uncompress2_stmtA (ZcStmtA r5b) from the walks (ZcU2TopA1 / A5, ZcU2LoopA1 /
   A2, ZcU2ExitA, ZcU2EpiA), the loop (ZcU2LoopA3.u2_loopA) and the callee contracts as Section hypotheses: inflateInit_
   (ZcHkStmtIA.inflateInit__zcA), inflate (inflate_zcA), inflateEnd (inflateEnd_hkA), the runtime's stack_malloc_2 /
   release / flag laws, __asan_memset; inflate's image premise INF_IMG with IMG_FACTS / IMG_FRAME (the arms' glob_shzA /
   GS_FRAME). The model as on U (DU/Zc/ZcU2MainU): the whole run's ghost (ZcU2TopModelU.u2_hm_frees), the table carried
   from empty (ZcLiftA.zliftD_tblA), the splits at inflateInit2_m's and inflateEnd_m's returns (ZcU2ModelA). The
   exit (u2_XA): the exit walks (ZcU2ExitA), inflateEnd, the rc and the release, with the post's frame rule from
   the caller's m. r1 (ZcHkStmtIA r3): inflateInit_'s call also passes `s0 <> sp + 8` (from Fa1), vp in the image,
   and inflateReset's memset window (F + 72, 16) inside uncompress2's frame (H_SLF's recipe at M); the loop takes
   the new Section hypothesis IMG_TREES (inftrees.c's tables' shadow at the image premise). NEW.
   Release path (          ,               ): inflateInit2_'s post is AFpZone.fpk, with fp_le in its success branch
   (ZcHkStmtIA), so the loop keeps fp_le; its failure branch and inflateEnd's fpk are crossed by zone-apart ranges. *)
(* zlib 1.4 (              ,           ): uncompress2's body is uncompress2_z's (a 160-byte frame at the entry sp, the
   fake frame F with the z_stream at F + 32 and no one-byte buffer). This text proves the INNER statement
   ZcU2WrapA.uncompress2z_stmtA (uncompress2z_proofA) over the 1.4 walks: ZcU2TopA1.u2_to_iinit (destLen's cell untouched,
   the length cells any client cells with ZcU2WrapA.len_cellA facts), inflateInit_ at ZcHkStmtIA's 1.4 contract (the
   state's ZALLOC trace stops at once), ZcU2LoopA1.u2_setup (dest read back from FA + 24, the cap dlen, also 0),
   ZcU2LoopA3.u2_loopA, ONE exit (ZcU2ExitA.u2_exit: *sourceLen -= len + avail_in, *destLen -= left + avail_out),
   inflateEnd, ZcU2ExitA.u2_rc14 and ZcU2TopA5.u2_release; then the two wrappers uncompress2_proofA /
   uncompress_proofA (the ruled names) by ZcU2WrapA's wrapper walks. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate Uncompr GzHeader InflateHead.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_initRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LogU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2StepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LoopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2TopModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtRunU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2MainU.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcMainKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2TopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2TopA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2EpiA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LoopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LoopA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LoopA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2EntA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2CurA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2WrapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2WrapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.dlia.
(*                a structural disjunct pick for `H : P |- .. \/ P \/ ..` goals (tauto took 9.4 s on them): find H's
   statement as a node of the goal's disjunction tree; else split H and pick each case; tauto as the last resort. *)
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
Local Notation wz z := (Z_to_bv 64 z).

(** an 8-byte cell as the unwinder reads it *)
Lemma cell8_bytes_atA : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a 8 v -> 0 <= a -> a + 8 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 v)).
Proof.
  intros m a v H H0 H1. pose proof (CellBridge.cell_ro_cells_C8 Segs6a.s6a_segs m a v H H0 H1) as R.
  unfold ro_cells, cells_at in R. destruct R as [_ R]. cbn [cells_bytes cbytes] in R. rewrite app_nil_r in R. exact R.
Qed.

(** a chain from a frame at or below the previous one is empty *)
Lemma uchain_le_nilA : forall (m : mem) top pc prev frame k tr, AB.uchain m top pc prev frame k tr -> frame <= prev ->
  tr = [].
Proof. intros m top pc prev frame k tr H. destruct H; intros; [reflexivity | reflexivity | lia]. Qed.

(** one frame record pushed onto a chain (ABase.uc_step at a return address that is not the stop pc) *)
Lemma uchain_pushA : forall (m : mem) top pc prev frame k fp ra tr,
  prev < frame -> frame < top - 16 -> frame mod 8 = 0 -> (0 < k)%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (frame - 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 fp)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (frame - 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le8 (Z_to_bv 64 ra)) ->
  4096 <= ra < 2 ^ 64 -> 0 <= fp < 2 ^ 64 -> ra <> pc ->
  AB.uchain m top pc frame fp (Nat.pred k) tr -> AB.uchain m top pc prev frame k (ra :: tr).
Proof.
  intros m top pc prev frame k fp ra tr H1 H2 H3 H4 B1 B2 R F N U.
  replace (ra :: tr) with ((if ra =? pc then [] else [ra]) ++ tr) by (rewrite (proj2 (Z.eqb_neq _ _) N); reflexivity).
  eapply AB.uc_step; [exact H1 | exact H2 | exact H3 | exact H4 | exact B1 | exact B2 | exact R | exact F |].
  rewrite (proj2 (Z.eqb_neq _ _) N). exact U.
Qed.

(** the shadow byte of an 8-aligned 8-byte slice whose shadow is zero *)
Lemma shz8_byteA : forall (m : mem) P, P mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= P -> P + 8 <= 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P 8 ->
  m (Z_to_bv 64 (P / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0).
Proof.
  intros m P P8 PI P47 (r & Hr & U).
  assert (Ei : 0 <= AddrAU.img_hi) by lia.
  assert (DD : 0 <= P / 2 ^ 3 /\ P / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold shz_bytes in U.
  replace (nshz P 8) with 1%nat in U
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  cbn [Nat.pred repeat app] in U.
  assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia).
  subst r. destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
  rewrite Z.add_0_r, ShadowSym.shadow_of_div in U.
  rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
  exact U.
Qed.

(** uncompress2_z's result register (zlib 1.4: ZcU2ExitA.u2_rcZ14 on the 64-bit err and len) is the model's rc *)
Lemma u2_rcZ14_eqA : forall err ln, -2^31 <= err < 2^31 -> 0 <= ln < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2ExitA.u2_rcZ14 (err mod 2 ^ 64) ln) =
  Z_to_bv 64 (if err =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK else if err =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_NEED_DICT then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DATA_ERROR
              else if (err =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) && (ln =? 0) then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DATA_ERROR else err).
Proof.
  intros err ln H HL. unfold ZcU2ExitA.u2_rcZ14, Z_STREAM_END, Z_OK, Z_NEED_DICT, Z_DATA_ERROR, Z_BUF_ERROR.
  destruct (Z.eqb_spec err 1) as [->|N1]; [reflexivity|].
  destruct (Z.eqb_spec err 2) as [->|N2]; [apply bv_eq; vm_compute; reflexivity|].
  destruct (Z.eqb_spec err (-5)) as [->|N5].
  - destruct (ln =? 0); apply bv_eq; vm_compute; reflexivity.
  - assert (M1 : (err mod 2 ^ 64 =? 1) = false) by (apply Z.eqb_neq; intros E; apply N1; Z.div_mod_to_equations; lia).
    assert (M2 : (err mod 2 ^ 64 =? 2) = false) by (apply Z.eqb_neq; intros E; apply N2; Z.div_mod_to_equations; lia).
    assert (M5 : (err mod 2 ^ 64 =? 2 ^ 64 - 5) = false)
      by (apply Z.eqb_neq; intros E; apply N5; Z.div_mod_to_equations; lia).
    rewrite M2, M1, M5. cbn [andb]. apply zw_mod.
Qed.

Section MainA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).
  (* the runtime's contracts *)
  Hypothesis HSM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 2.
  Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  (* the inflate side's contracts at the zc hooks *)
  Hypothesis INFINIT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.inflateInit__zcA AI RESV.
  Hypothesis INF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.inflate_zcA AI RESV.
  Hypothesis INFEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.inflateEnd_hkA AI RESV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc.
  (* the model's facts (U's ZcU2MainU Section hypotheses) *)
  Hypothesis STUCK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcU2StuckU.INF_STUCK.
  Hypothesis CARI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.CAR_INFLATE.
  Hypothesis UIINF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.UI_INFLATE.
  Hypothesis TOTI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LoopU.TOT_INFLATE.
  Hypothesis U2DT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2DtRunU.U2_DT.
  Hypothesis CARINIT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2MainU.CAR_INIT2.
  Hypothesis UIINIT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.UI_INIT2.
  (* inflate's image premise: the arms' glob_shzA, with the four facts inflate_zcA reads and GS_FRAME's frame law *)
  Variable INF_IMG : mem -> Prop.
  Hypothesis IMG_FACTS : forall m, INF_IMG m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INF_LENFIX_A 2048 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INF_DISTFIX_A 128
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.INF_ORDER_A 38 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (* r1 (ZcHkStmtIA r3 (d)): inftrees.c's four static tables through their shadow (A_infwStmt's rH line) *)
  Hypothesis IMG_TREES : forall m, INF_IMG m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__lbase 62 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__lext 62
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__dbase 64 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_inflate_table__dext 64.
  Hypothesis IMG_FRAME : forall m m', INF_IMG m ->
    (forall a, AB.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    INF_IMG m'.
  (* the fake region is application memory, 8-aligned (as compress2's main), and one ablk (AFake_iface.afake_geom's,
     FrameShA.frame_geo_AI_of at the instance) *)
  Hypothesis HFAKE : forall L RNG st LB m, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0 /\ AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ).

  (* a live fake frame is 64-aligned and a multiple of 64 long (AFake_iface.fk_frame_al64 at the instance) *)
  Hypothesis HFKB : forall L RNG st LB m c F n, AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.

  (*               Qed cut (      the theorem below had one slow Qed), made with          's tools (              ,
                 ,               ,                ): a piece of its proof as a Section lemma over the context at the cut,
     the statement from a Show dump of that context; the moved proof lines unchanged *)
  Lemma u2z_genA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo dst dlc src slc dlen : Z)
      (inb : list Z)
      (junk : list byte)
      (AH : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m)
      (ARS : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA CI)
      (LBR : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (DS32 : 0 <= d_sched32 d < 2 ^ 32)
      (DAN : 0 <= d_alloc_n d)
      (DAT : d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2 ^ 31)
      (DCF : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (RFK : AFake_iface.afake_rng L RNG)
      (UAR : uar_on psegs m)
      (SMF : FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 2)
      (MI : mem_inv psegs m)
      (RT : RtCellsA.rt_cellsA m)
      (ERR : exists errv : word, rw_cells psegs m RERRNO_A [C4 errv]),
    let SP : Z := bv_unsigned sp in
    forall (STK : stk psegs m lo SP)
      (ATL : ATOP + 4096 <= lo)
      (HHI : HIGHMEM_LO <= lo)
      (LOSP : lo + 65472 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 65472)
      (SW : ShadowWrA.stk_shw psegs m SP 65472)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (MAL : Forall (fun r : Z => In [ABase.AMALLOC_PC; r] (ABase.al_U L)) ZcStmtA.UNZ_MALLOCS)
      (MAL0 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (FRE : Forall (fun r : Z => In [ABase.AFREE_PC; r] (ABase.al_U L)) ZcStmtA.UNZ_FREE_RAS)
      (VB : bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49])
      (VS : exists vk : Z, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RLS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (RIM : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (RIS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (IMG0 : INF_IMG m)
      (INB : bytes_at psegs m src (Stdio.to_bytes inb))
      (INBB : Forall (fun b : Z => 0 <= b < 256) inb)
      (INL : zlength inb + 4 < 2 ^ 31)
      (SRC0 : 0 < src)
      (PAD : bytes_at psegs m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]))
      (DSTC : rw_cells psegs m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DST0 : 0 < dst)
      (DLC : rw_cells psegs m dlc [C8 (wz dlen)])
      (D8 : dlc mod 8 = 0)
      (SLC : rw_cells psegs m slc [C8 (wz (zlength inb))])
      (S8 : slc mod 8 = 0)
      (SLC0 : 0 < slc)
      (CSRC : ZcStmtA.zc_clientA AI LB FK SP (src - 4) (zlength inb + 4))
      (CDST : ZcStmtA.zc_clientA AI LB FK SP dst dlen)
      (CDLC : ZcStmtA.zc_clientA AI LB FK SP dlc 8)
      (CSLC : ZcStmtA.zc_clientA AI LB FK SP slc 8)
      (HBS : A_infwStmt.in_blocksA LB (src - 4) (zlength inb + 4))
      (HBD : A_infwStmt.in_blocksA LB dst dlen \/ ZiBackStmtA.in_fake_listA FK dst dlen)
      (AP1 : src + zlength inb <= dst \/ dst + dlen <= src - 4)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (AP3 : dlc + 8 <= src - 4 \/ src + zlength inb <= dlc)
      (AP4 : slc + 8 <= dst \/ dst + dlen <= slc)
      (AP5 : slc + 8 <= src - 4 \/ src + zlength inb <= slc)
      (AP6 : slc + 8 <= dlc \/ dlc + 8 <= slc)
      (SRCI : AddrAU.img_hi <= src - 4)
      (DSTI : AddrAU.img_hi <= dst)
      (DLCI : AddrAU.img_hi <= dlc)
      (SLCI : AddrAU.img_hi <= slc)
      (SRC47 : src + zlength inb <= 2 ^ 47)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (SLC47 : slc + 8 <= 2 ^ 47)
      (SLS : ZdStmtA.slice_okA RNG m (src - 4) (zlength inb + 4))
      (SLD : ZdStmtA.slice_okA RNG m dst (1 `max` dlen))
      (DSZ0 : shz0 psegs m dlc 8)
      (DAM0 : amem_rng dlc 8)
      (DRNG : rng RNG dlc 8)
      (DRDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1)
      (SSZ0 : shz0 psegs m slc 8)
      (SAM0 : amem_rng slc 8)
      (SRNG : rng RNG slc 8)
      (SRDS : rng RNG (slc / 2 ^ 3 + 2147450880) 1)
      (SMF0 : FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0)
      (UCHW : In [ABase.AMALLOC_PC; AddrAU.f_updatewindow + 244] (ABase.al_U L))
      (MAL1 : In [AB.AMALLOC_PC; ZcHkStmtIA.IIZ_MRA] (AB.al_U L))
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0)
      (DAB : AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ))
      (ZIN : 0 <= zlength inb)
      (aR : Z * list Z * Z * Z)
      (gR : zghost)
      (E : uncompress2_hm ivar_16 (hooksD req_zc G0) dlen inb (zlength inb) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (aR, gR))
      (HF : ZcLift.frees_ok (rev (zg_log gR)) []),
    let QT : Z * list Z * Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen', slen') := r.1 in ZcU2WrapA.zc_postuK AI ZcC2WrapA.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc slc rcv out dlen' slen' (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    forall (SRCT : src + zlength inb <= ATOP)
      (DSTT : dst + dlen <= ATOP)
      (F : Z)
      (M : mem)
      (ja jb : list byte)
      (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcU2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcU2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcU2TopA1.AB.al_fake L + ZcU2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (CF8 : cell Segs6a.s6a_segs M (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880))
      (C16 : cell Segs6a.s6a_segs M (FA + 16) 8 (slc / 2 ^ 3 + 2147450880))
      (C24 : cell Segs6a.s6a_segs M (FA + 24) 8 dst)
      (C48 : cell Segs6a.s6a_segs M (FA + 48) 8 F)
      (ZS : rw_cells psegs M (F + 32) [C8 (zw src); C4 (zw 0); CB 52 ja; C8 (zw 0); C8 (zw 0); C8 (zw 0); CB 24 jb])
      (SZS : shz0 Segs6a.s6a_segs M (F + 32) 112)
      (FLW : rw_cells psegs M (F + 248) [C8 (wz (ZcU2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 dlen)
      (MI1 : mem_inv Segs6a.s6a_segs M)
      (RT1 : RtCellsA.rt_cellsA M)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (AGM : forall x : word, ~ FA - 4096 <= bv_unsigned x < SP -> ~ in_franges (FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) (bv_unsigned x) -> M x = m x)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (LOSP' : lo + 65472 <= SP)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Eih : AddrAU.img_hi = AddrAU.img_hi)
      (Ly1 : ABase.al_bot L + 8388608 = ABase.al_top L)
      (Ly2 : ABase.al_top L mod 4096 = 0)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (Ly4 : ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)
      (AF1 : AddrAU.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (IMGK : forall A n : Z, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) A n)
      (RWM : forall (A : Z) (cs : list Cells.cell), rw_cells psegs m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi -> rw_cells psegs M A cs)
      (EPB : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
      (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT M (sd_blocks d []))
      (ERR1 : exists errv : word, rw_cells psegs M RERRNO_A [C4 errv])
      (EVP : 0 <= ZcStmtA.ZC_VER_U /\ ZcStmtA.ZC_VER_U + 1 <= AddrAU.img_hi)
      (VB1 : bytes_at psegs M ZcStmtA.ZC_VER_U [Z_to_bv 8 49])
      (VS1 : exists vk : Z, u8ro psegs M (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256)
      (STK1 : stk psegs M lo FA)
      (SZD : stk_shz0 psegs M FA 8192)
      (HAP : AHEAPa L RNG (psa_m s) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) M)
      (RAR : 0 <= bv_unsigned ra < 2 ^ 64)
      (S0R : 0 <= bv_unsigned s0 < 2 ^ 64)
      (HHI' : 17594333495296 <= lo)
      (UFA : bv_unsigned (zw FA) = FA)
      (USP : bv_unsigned (zw SP) = SP)
      (SB1 : d_blocks (sd_blocks d []) = [])
      (SB2 : d_sched32 (sd_blocks d []) = d_sched32 d)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (SB4 : d_cfg (sd_blocks d []) = d_cfg d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ))
      (RF3 : rng RNG (ALayout.al_dtls L) 4096)
      (RPV : rng RNG (F + 32) A_i2wStmt.ZSTRM_SIZE_A)
      (RSV : rng RNG (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))),
    let Q1 : option inflate_state * ZRet * DS -> PStateA -> footprint -> machine_state -> Prop := ZcHkStmtIA.iiz_postA AI (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp (zw SP) (zw FA) (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) ZcU2LoopA3.HA0A lo (F + 32) jb M in
    forall (H1 : implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk : zhooks zghost => inflateInit2_m ivar_16 hk {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} DEF_WBITS) (sd_blocks d [])) s Q1 (MS (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp x5 x6 x7 (zw SP) (zw FA) (wz (F + 32)) (wz AddrAU.d_uncompr____str) (wz A_i2wStmt.ZSTRM_SIZE_A) x13 x14 x15 x16 x17 (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) x28 x29 x30 x31) FR (wz AddrAU.f_inflateInit_) fc None M (seg_rom psegs)))
      (ist : inflate_state)
      (r : ZRet)
      (g1 : zghost)
      (d1 : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (EI : inflateInit2_m ivar_16 (hooksD req_zc G0) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} DEF_WBITS {| zg_tick := d_alloc_n (sd_blocks d []); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some ist, r, g1))
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m' : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM' : frm0 fc')
      (ED1 : d1 = sd_alloc_n (sd_blocks (sd_blocks d []) nb) (d_alloc_n d1))
      (TK1 : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + 1)
      (IDB : forall b : N, In b (map fst nb) -> d_alloc_n (sd_blocks d []) <= Z.of_N b < d_alloc_n d1)
      (NDB : List.NoDup (map fst nb))
      (LBR1 : LibRepA.lbl_relA nb NL)
      (HP2 : AHEAPa L RNG1 (psa_m s1') (map to_ablock ((LB ++ LBL) ++ NL) ++ FKBo 2 F :: FK) m')
      (SO2 : psa_so s1' = psa_so s)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d1)
      (MI2 : mem_inv psegs m')
      (RT2 : RtCellsA.rt_cellsA m')
      (ERR2 : exists errv' : word, rw_cells psegs m' RERRNO_A [C4 errv'])
      (ST2 : stk psegs m' lo FA)
      (SZ2 : stk_shz0 psegs m' FA ZcHkStmtIA.IIZ_STACK_A)
      (KP2 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a -> ~ ZcHkStmtIA.iizX (F + 32) a -> m' (wa a) = M (wa a) /\ (wview psegs M (wa a) <> None -> wview psegs m' (wa a) <> None))
      (WR2 : wr_at psegs m' (F + 32) A_i2wStmt.ZSTRM_SIZE_A)
      (RCB : - 2 ^ 31 <= zr_rc r < 2 ^ 31)
      (FPL : ITreeAU2.fp_le RNG RNG1)
      (RC0 : zr_rc r = Z_OK)
      (PNB : Permutation (map fst nb) (LibRepA.inf_blksA ist)),
    let z1 : zstrm := InflateIeqApi.zs_with_dt (zr_strm r) 0 in
    forall (SREP : ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m' (LibRepA.bmapA nb (NL ++ [])) ZcU2LoopA3.HA0A (F + 32) z1 ist)
      (HD0 : is_head ist = 0)
      (CAR0 : InflateCarDef.CAR ist)
      (Et : d_alloc_n d1 = zg_tick g1)
      (Es : d_sched32 d1 = d_sched32 d)
      (Ec : d_cfg d1 = d_cfg d)
      (JS : ZLogUncompress.JST (is_self_blk ist) ist)
      (WIN : is_window_blk ist = None)
      (TKI : zg_tick g1 = ZLiftFacts.ticks 1 (d_alloc_n (sd_blocks d [])))
      (CR0 : InflateCarDef.CAR ist)
      (UI0 : InflateInvCall.UI ist)
      (TOT0 : zs_total_out (zr_strm r) = 0)
      (EZ1 : z1 = zr_strm r)
      (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= RERRNO_A)
      (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP)
      (FAF : F + 256 <= FA)
      (FRC : forall a : Z, F <= a < F + 256 -> AM.aclient_addr CI (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a)
      (C24m : cell Segs6a.s6a_segs m' (FA + 24) 8 dst)
      (RFAm : rng RNG1 (FA + 24) 8)
      (CSH : cell Segs6a.s6a_segs m' ((F + 32 + 24) / 2 ^ 3 + 2147450880) 1 0)
      (MSO : forall x : word, F + 32 + 24 <= bv_unsigned x < F + 32 + 36 -> m' x <> None)
      (RSO : rng RNG1 (F + 32 + 24) 12)
      (RSS : rng RNG1 ((F + 32 + 24) / 2 ^ 3 + 2147450880) 1)
      (R1 : bvmap 5 word)
      (M1 : mem)
      (MS1 : mstepsF Segs6a.s6a_segs RNG1 (MS (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6') FR' (zw ZcU2LoopA1.pcz_u2ii_r) fc' None m' Segs6a.s6a_rom) (MS R1 FR' (zw ZcU2LoopA1.pcz_u2out) fc' None M1 Segs6a.s6a_rom))
      (G22 : PropExec.getr R1 22 = zw ZcU2LoopA1.U2MAXZ)
      (KEEP1 : forall q : reg, SymEx2Tac.reg_in q [10%bv; 11%bv; 22%bv] = false -> PropExec.getr R1 q = PropExec.getr (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6') q)
      (CNO : cell Segs6a.s6a_segs M1 (F + 32 + 24) 8 dst)
      (CAO : cell Segs6a.s6a_segs M1 (F + 32 + 32) 4 0)
      (AG1 : agree_out [(F + 32 + 24, 12)] m' M1)
      (GR1 : forall x : word, m' x <> None -> M1 x <> None)
      (RFR1 : RF.rfull R1)
      (T0R : 0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2 ^ 31)
      (BK0 : ZcU2StepU.u2_bk inb dlen {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |})
      (PRM0 : ZcU2StepU.u2_prime {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |})
      (MD0 : ZcU2StepU.u2_mdl (is_self_blk ist) {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |})
      (TK0 : ZcU2StepU.u2_tk (d_alloc_n d) {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |} (d_alloc_n d + 1))
      (M0 : ZcU2StepU.u2M {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |} = zlength inb + dlen)
      (DISJB : forall b : ABase.ablock, In b (map to_ablock (LB ++ LBL) ++ FK) -> AB.ab_addr b + AB.ab_size b <= F \/ F + 256 <= AB.ab_addr b)
      (BLKB : forall b : ABase.ablock, In b (map to_ablock (LB ++ LBL) ++ FK) -> AddrAU.img_hi <= AB.ab_addr b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
      (SRCB' : (src + zlength inb <= F \/ F + 256 <= src - 4) /\ src + zlength inb <= ATOP)
      (DSTB' : (dst + dlen <= F \/ F + 256 <= dst) /\ dst + dlen <= ATOP)
      (KM1 : forall x : word, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) -> ~ dlc <= bv_unsigned x < dlc + 8 -> ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x)
      (OAM : amem_rng dst dlen /\ AddrAU.img_hi <= dst)
      (SHNX : forall a : Z, 2147450880 <= a < 17594333495296 -> ~ (F + 32 <= a < F + 32 + 112 \/ dst <= a < dst + dlen \/ ZcHkStmtIA.zcXA a) /\ ~ ZcHkStmtIA.iizX (F + 32) a /\ ~ in_franges [(F + 32 + 24, 12)] a)
      (FKS : forall (mc : mem) (x : word), (forall a : Z, 0 <= a < 2 ^ 64 -> AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA a -> ~ (F + 32 <= a < F + 32 + 112 \/ dst <= a < dst + dlen \/ ZcHkStmtIA.zcXA a) -> mc (wa a) = M1 (wa a) /\ (wview psegs M1 (wa a) <> None -> wview psegs mc (wa a) <> None)) -> ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> mc x = M x /\ (wview psegs M x <> None -> wview psegs mc x <> None))
      (y : u2st)
      (dX : DS)
      (sX : PStateA)
      (RNGX : footprint)
      (LBLX : list ablk3)
      (mX : mem)
      (FRX : bvmap 5 word)
      (fcX : bv 32)
      (raX c0 c1 c2 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 : word)
      (BKY : ZcU2LoopA3.SU.u2_bk inb dlen y)
      (MDLY : ZcU2LoopA3.SU.u2_mdl (is_self_blk ist) y)
      (TKY : d_alloc_n d + 1 <= d_alloc_n dX <= d_alloc_n d + 2)
      (ERRY : u2_err y <> Z_OK)
      (ERNG : - 2 ^ 31 <= u2_err y < 2 ^ 31)
      (SRX : ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) mX (LibRepA.bmapA (d_blocks dX) LBLX) ZcU2LoopA3.HA0A (F + 32) (u2_z y) (u2_s y))
      (CNIX : rw_cells psegs mX (F + 32 + 0) [C8 (wz (src + u2_in_pos y))])
      (CAIX : rw_cells psegs mX (F + 32 + 8) [C4 (wz (u2_avail_in y))])
      (CNOX : rw_cells psegs mX (F + 32 + 24) [C8 (wz (dst + zlength (ZcU2LoopA3.SU.u2_out y)))])
      (CAOX : rw_cells psegs mX (F + 32 + 32) [C4 (wz (u2_avail_out y))])
      (OPX : rw_cells psegs mX dst [CB (length (ZcU2LoopA3.SU.u2_out y)) (Stdio.to_bytes (ZcU2LoopA3.SU.u2_out y))])
      (junkX : list byte)
      (ORX : rw_cells psegs mX (dst + zlength (ZcU2LoopA3.SU.u2_out y)) [CB (Z.to_nat (dlen - zlength (ZcU2LoopA3.SU.u2_out y))) junkX])
      (HPX : AHEAPa L RNGX (psa_m sX) (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK) mX)
      (LRX : LibRepA.lbl_relA (d_blocks dX) LBLX)
      (AEFX : aef_cells psegs PAEF_BLOCK PAEF_EXT mX dX)
      (ERRX : exists errv : word, rw_cells psegs mX RERRNO_A [C4 errv])
      (MIX : mem_inv psegs mX)
      (RTX : RtCellsA.rt_cellsA mX)
      (STX : stk psegs mX lo FA)
      (SZX : stk_shz0 psegs mX FA ZcHkStmtIA.INFZ_STACK_A)
      (IDSX : ids_ok (d_blocks dX) (d_alloc_n dX))
      (SCX : d_sched32 dX = d_sched32 d)
      (CFX : d_cfg dX = d_cfg d)
      (DFRX : sd_alloc_n (sd_blocks dX (d_blocks (sd_blocks d []))) (d_alloc_n (sd_blocks d [])) = sd_blocks d [])
      (SOX : psa_so sX = psa_so s)
      (TOTX : zs_total_out (u2_z y) = zlength (ZcU2LoopA3.SU.u2_out y))
      (PBX : Permutation (map fst (d_blocks dX)) (LibRepA.inf_blksA (u2_s y)))
      (FPX : ITreeAU2.fp_le RNG1 RNGX)
      (KPX : forall a : Z, 0 <= a < 2 ^ 64 -> ZcU2LoopA3.AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA a -> ~ ZcU2LoopA3.u2X dst dlen F a -> mX (wa a) = M1 (wa a) /\ (wview psegs M1 (wa a) <> None -> wview psegs mX (wa a) <> None))
      (FRMY : frm0 fcX)
      (BY1 : 0 <= u2_in_pos y)
      (BY2 : 0 <= u2_avail_in y)
      (BY3 : 0 <= u2_len y)
      (BY4 : u2_in_pos y + u2_avail_in y + u2_len y = zlength inb)
      (BY5 : 0 <= u2_avail_out y)
      (BY6 : 0 <= u2_left y)
      (BY7 : zlength (ZcU2LoopA3.SU.u2_out y) + u2_avail_out y + u2_left y = dlen)
      (BY8 : u2_avail_out y = 0 \/ u2_left y = 0)
      (BY9 : u2_avail_in y = 0 \/ u2_len y = 0)
      (BY10 : Forall (fun b : Z => 0 <= b < 256) (ZcU2LoopA3.SU.u2_out y))
      (ZOY : 0 <= zlength (ZcU2StepU.u2_out y))
      (EVR : 0 <= u2_err y mod 2 ^ 64 < 2 ^ 64)
      (LNR : 0 <= u2_len y < 2 ^ 64)
      (AIR : 0 <= u2_avail_in y < 2 ^ 32)
      (LAIR : u2_len y + u2_avail_in y < 2 ^ 64)
      (LNAI : 0 <= u2_len y + u2_avail_in y < 2 ^ 64)
      (LFR0 : 0 <= u2_left y < 2 ^ 64)
      (AOR : 0 <= u2_avail_out y < 2 ^ 32)
      (DVE : dlen - (u2_left y + u2_avail_out y) = zlength (ZcU2StepU.u2_out y))
      (RMX : forall A n : Z, rng RNG A n -> rng RNGX A n)
      (CIBd : forall iv : Z * Z, In iv CI -> 0 <= iv.1 /\ iv.2 <= AB.AIMG_HI)
      (HBC : forall b : ABase.ablock, In b (map to_ablock (LB ++ LBL) ++ FK) -> AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
      (SZs : shz psegs m slc 8)
      (SZd : shz psegs m dlc 8)
      (SLAM : amem_rng slc 8)
      (DLAM : amem_rng dlc 8)
      (RGs : rng RNG slc 8)
      (RGd : rng RNG dlc 8)
      (AMS : forall a : Z, slc <= a < slc + 8 -> a < SHB \/ HIGHMEM_LO <= a)
      (AMD : forall a : Z, dlc <= a < dlc + 8 -> a < SHB \/ HIGHMEM_LO <= a)
      (CSL' : forall x : Z, slc <= x < slc + 8 -> AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP x)
      (CDL' : forall x : Z, dlc <= x < dlc + 8 -> AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP x)
      (NFR : forall x : Z, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP x -> ~ F <= x < F + 256)
      (SLF : slc + 8 <= F \/ F + 256 <= slc)
      (DLF : dlc + 8 <= F \/ F + 256 <= dlc)
      (CLX : forall x : Z, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP x -> x < SHB \/ HIGHMEM_LO <= x -> SP <= x \/ x < ATOP)
      (SLA : SP <= slc \/ slc + 8 <= ATOP)
      (DLA : SP <= dlc \/ dlc + 8 <= ATOP)
      (S2F : forall a : Z, F <= a < F + 32 \/ F + 248 <= a < F + 256 -> ~ dst <= a < dst + dlen)
      (S2B : dst + dlen <= ATOP)
      (S2S : dst + dlen <= slc \/ slc + 8 <= dst)
      (S2L : dst + dlen <= dlc \/ dlc + 8 <= dst)
      (HCFA : forall x : Z, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP x -> AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA x)
      (KMMX : forall x : word, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA (bv_unsigned x) -> ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) -> ~ (F + 32 <= bv_unsigned x < F + 32 + 112 \/ dst <= bv_unsigned x < dst + dlen \/ ZcHkStmtIA.zcXA (bv_unsigned x)) -> mX x = M x /\ (wview psegs M x <> None -> wview psegs mX x <> None))
      (SVX : forall x : word, FA <= bv_unsigned x < SP -> mX x = M x)
      (KMX : forall x : word, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) -> ~ dlc <= bv_unsigned x < dlc + 8 -> ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) -> ~ (F + 32 <= bv_unsigned x < F + 32 + 112 \/ dst <= bv_unsigned x < dst + dlen \/ ZcHkStmtIA.zcXA (bv_unsigned x)) -> mX x = m x)
      (KSHX : forall x : word, 2147450880 <= bv_unsigned x < 17594333495296 -> (exists a' : Z, (ATOP <= a' < 2 ^ 47 \/ AB.in_fake (map to_ablock (LB ++ LBL) ++ FK) a') /\ bv_unsigned x = AsanEmbed.shad a') -> mX x = m x)
      (KSLX : forall x : word, slc <= bv_unsigned x < slc + 8 -> mX x = m x)
      (KDLX : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> mX x = M x)
      (SHXS : mX (wz (slc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0))
      (SHXD : mX (wz (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0))
      (CSSX : cell Segs6a.s6a_segs mX (slc / 2 ^ 3 + 2147450880) 1 0)
      (CSDX : cell Segs6a.s6a_segs mX (dlc / 2 ^ 3 + 2147450880) 1 0)
      (SLCX : cell Segs6a.s6a_segs mX slc 8 (zlength inb))
      (DLX0 : cell Segs6a.s6a_segs mX dlc 8 dlen)
      (WRSX : wr_at psegs mX slc 8)
      (WRDX : wr_at psegs mX dlc 8)
      (MSX : forall x : word, slc <= bv_unsigned x < slc + 8 -> mX x <> None)
      (MDX : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> mX x <> None)
      (CF8X : cell Segs6a.s6a_segs mX (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880))
      (C16X : cell Segs6a.s6a_segs mX (FA + 16) 8 (slc / 2 ^ 3 + 2147450880))
      (CAI4 : cell Segs6a.s6a_segs mX (F + 32 + 8) 4 (u2_avail_in y))
      (CAO4 : cell Segs6a.s6a_segs mX (F + 32 + 32) 4 (u2_avail_out y))
      (TOC : cell Segs6a.s6a_segs mX (F + 32 + 40) 8 (zs_total_out (u2_z y)))
      (RSSX : rng RNGX (slc / 2 ^ 3 + 2147450880) 1)
      (RDSX : rng RNGX (dlc / 2 ^ 3 + 2147450880) 1)
      (RAIX : rng RNGX (F + 32 + 8) 4)
      (RAOX : rng RNGX (F + 32 + 32) 4)
      (RTOX : rng RNGX (F + 32 + 40) 8)
      (RFAX : rng RNGX (FA + 8) 16)
      (RSLX : rng RNGX slc 8)
      (RDLX : rng RNGX dlc 8)
      (NLC : forall a : Z, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP a -> a < SHB \/ HIGHMEM_LO <= a -> forall blk : ablk3, In blk LBLX -> ~ ab3_addr blk <= a < ab3_addr blk + ab3_size blk),
    forall (MW : mem) (w11 w12 : word), cell Segs6a.s6a_segs MW slc 8 (zlength inb - (u2_len y + u2_avail_in y)) -> cell Segs6a.s6a_segs MW dlc 8 (zlength (ZcU2StepU.u2_out y)) -> agree_out [(slc, 8); (dlc, 8)] mX MW -> (forall x : word, mX x <> None -> MW x <> None) -> implMDA RNGX (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk : zhooks zghost => ZcU2TopModelU.REST_hm dlen (zlength inb) hk y) dX) sX QT (MS (mkR (zw ZcU2LoopA2.pcz_u2ier) (zw FA) gp tp c0 c1 c2 (zw SP) (zw FA) (zw (F + 32)) w11 w12 e3 e4 e5 e6 e7 (zw F) (zw dlc) (zw slc) (zw (u2_left y)) (zw (u2_err y mod 2 ^ 64)) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (u2_len y + u2_avail_in y)) c3 c4 c5 c6) FRX (zw ZcU2LoopA2.pcz_iend) fcX None MW (seg_rom psegs)).
  Proof using FFA FREL INFEND.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk AH ARS HCI LBR AEF DS32 DAN DAT DCF IDS RFK UAR SMF MI RT ERR SP STK ATL HHI LOSP SPT SP16 SZ SW TP RA2 FRM MAL MAL0 FRE VB VS RLO RLS RIM RIS IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0 CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47 SLS SLD DSZ0 DAM0 DRNG DRDS SSZ0 SAM0 SRNG SRDS SMF0 UCHW MAL1 DAF DA8 DAB ZIN aR gR E HF QT SRCT DSTT F M ja jb x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 FA HA1 F0 F64 ABK FIN1 FIN2 SV CF8 C16 C24 C48 ZS SZS FLW SWF FMP CDL MI1 RT1 SZ1 AGM FKK G1 Fa1 Fa2 LOSP' AGM' Eih Ly1 Ly2 Ly3 Ly4 AF1 AF2 IMGK RWM EPB AEF1 ERR1 EVP VB1 VS1 STK1 SZD HAP RAR S0R HHI' UFA USP SB1 SB2 SB3 SB4 RF1 RF2 RF3 RPV RSV Q1 H1 ist r g1 d1 s1' RNG1 EI t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 HP2 SO2 AEF2 MI2 RT2 ERR2 ST2 SZ2 KP2 WR2 RCB FPL RC0 PNB z1 SREP HD0 CAR0 Et Es Ec JS WIN TKI CR0 UI0 TOT0 EZ1 EPB2 FB FAF FRC C24m RFAm CSH MSO RSO RSS R1 M1 MS1 G22 KEEP1 CNO CAO AG1 GR1 RFR1 T0R BK0 PRM0 MD0 TK0 M0 DISJB BLKB SRCB' DSTB' KM1 OAM SHNX FKS y dX sX RNGX LBLX mX FRX fcX raX c0 c1 c2 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 BKY MDLY TKY ERRY ERNG SRX CNIX CAIX CNOX CAOX OPX junkX ORX HPX LRX AEFX ERRX MIX RTX STX SZX IDSX SCX CFX DFRX SOX TOTX PBX FPX KPX FRMY BY1 BY2 BY3 BY4 BY5 BY6 BY7 BY8 BY9 BY10 ZOY EVR LNR AIR LAIR LNAI LFR0 AOR DVE RMX CIBd HBC SZs SZd SLAM DLAM RGs RGd AMS AMD CSL' CDL' NFR SLF DLF CLX SLA DLA S2F S2B S2S S2L HCFA KMMX SVX KMX KSHX KSLX KDLX SHXS SHXD CSSX CSDX SLCX DLX0 WRSX WRDX MSX MDX CF8X C16X CAI4 CAO4 TOC RSSX RDSX RAIX RAOX RTOX RFAX RSLX RDLX NLC.
    pose proof (@ATOP_hi rc) as AHi0. pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      intros MW w11 w12 CSW CDW AGW GRW.
        pose proof (ShadowKitA.wmono_grow psegs mX MW GRW) as WMW.
        assert (KSW : forall x : word, ~ (slc <= bv_unsigned x < slc + 8) -> ~ (dlc <= bv_unsigned x < dlc + 8) ->
                        MW x = mX x)
          by (intros x N1 N2; apply AGW; cbn [in_franges]; clear - N1 N2; tauto).
        assert (KFW : forall x : word, F <= bv_unsigned x < F + 256 -> MW x = mX x)
          by (intros x Hx; apply KSW; clear - Hx SLF DLF; lia).
        (* ---- inflateEnd's premises at MW ---- *)
        assert (SRW : ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                        (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) MW (LibRepA.bmapA (d_blocks dX) LBLX) ZcU2LoopA3.HA0A (F + 32)
                        (u2_z y) (u2_s y)).
        { apply (ZcU2CurA.srep_infA_hz_curA (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                   (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) mX MW _ _ _ _ _ ltac:(unfold ZcHkStmtA.HKA_ZC; cbn; clear; lia) SRX).
          - intros a Ha HP0. split; [| intros Hw; exact (WMW _ Hw)].
            apply AGW. rewrite Mem.wa_unsigned by exact Ha. cbn [in_franges]. intros Hin.
            destruct HP0 as [[HS _]|[(b & blk & _ & Hb & Hr)|(a' & HR & Ea)]].
            + unfold LibRepA.fp_strmA in HS. clear - HS Hin SLF DLF. lia.
            + pose proof (LibRepAP.bmapA_In _ _ _ _ Hb) as INBk.
              destruct Hin as [Hin|[Hin|[]]].
              * exact (NLC a (CSL' a Hin) (AMS a Hin) blk INBk Hr).
              * exact (NLC a (CDL' a Hin) (AMD a Hin) blk INBk Hr).
            + subst a.
              assert (A47 : 0 <= a' < 2 ^ 47).
              { destruct HR as [HS'|(b' & blk' & _ & Hb' & Hr')].
                - unfold LibRepA.fp_strmA in HS'. clear - HS' FB AHi. lia.
                - pose proof (LibRepAP.bmapA_In _ _ _ _ Hb') as INB'.
                  assert (IB' : In (to_ablock blk') (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK)).
                  { apply in_or_app. left. apply in_map. apply in_or_app. right. exact INB'. }
                  pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HPX IB') as (QB1 & _ & QB2).
                  destruct blk' as [[p' A'] k']. unfold to_ablock in QB1, QB2.
                  cbn [AB.ab_addr AB.ab_size fst snd] in QB1, QB2.
                  unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. unfold AB.AIMG_HI in QB1.
                  clear - QB1 QB2 Hr' AHi. lia. }
              unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by (clear; lia). change (2 ^ 3) with 8 in Hin.
              pose proof SLAM as SLAM'. pose proof DLAM as DLAM'. unfold amem_rng, SHB, HIGHMEM_LO in SLAM', DLAM'.
              clear - Hin SLAM' DLAM' A47. Z.div_mod_to_equations. lia.
          - exists (zw (src + u2_in_pos y)), (zw (u2_avail_in y)), (zw (dst + zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))),
              (zw (u2_avail_out y)).
            unfold LibRepA.zs_curwA.
            split; [| split; [| split]].
            + apply (ZcC2KeepA.rw_cells_keep_pw mX MW); [clear - F0; lia| cbn [Lib.Cells.cells_size csize Z.of_nat];
                                                         clear - FB AHi; lia| | exact CNIX].
              intros x Hx. cbn [Lib.Cells.cells_size csize Z.of_nat] in Hx. apply KFW. clear - Hx. lia.
            + apply (ZcC2KeepA.rw_cells_keep_pw mX MW); [clear - F0; lia| cbn [Lib.Cells.cells_size csize Z.of_nat];
                                                         clear - FB AHi; lia| | exact CAIX].
              intros x Hx. cbn [Lib.Cells.cells_size csize Z.of_nat] in Hx. apply KFW. clear - Hx. lia.
            + apply (ZcC2KeepA.rw_cells_keep_pw mX MW); [clear - F0; lia| cbn [Lib.Cells.cells_size csize Z.of_nat];
                                                         clear - FB AHi; lia| | exact CNOX].
              intros x Hx. cbn [Lib.Cells.cells_size csize Z.of_nat] in Hx. apply KFW. clear - Hx. lia.
            + apply (ZcC2KeepA.rw_cells_keep_pw mX MW); [clear - F0; lia| cbn [Lib.Cells.cells_size csize Z.of_nat];
                                                         clear - FB AHi; lia| | exact CAOX].
              intros x Hx. cbn [Lib.Cells.cells_size csize Z.of_nat] in Hx. apply KFW. clear - Hx. lia. }
        assert (HPW : AHEAPa L RNGX (psa_m sX) (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK) MW).
        { apply (AM.AI_frame AI L RNGX (psa_m sX) _ mX MW
                   (map (fun i => (slc + i, slc + i + 1)) [0; 1; 2; 3; 4; 5; 6; 7]
                    ++ map (fun i => (dlc + i, dlc + i + 1)) [0; 1; 2; 3; 4; 5; 6; 7]) HPX).
          - intros x Hx. apply AGW. cbn [outside map app] in Hx. cbn [in_franges]. clear - Hx. lia.
          - exact WMW.
          - assert (HBX : forall b, In b (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK) ->
                            AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
              by (intros b Hb; exact (AM.AI_block_bounds AI _ _ _ _ _ b HPX Hb)).
            assert (LBX : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) ->
                            In b (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK)).
            { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left| right; right; exact Hb].
              rewrite map_app. apply in_or_app. left. exact Hb. }
            apply Forall_app. split; apply Forall_forall; intros iv Hiv; apply in_map_iff in Hiv;
              destruct Hiv as (i & <- & Hi); cbn [fst snd]; assert (Hi8 : 0 <= i < 8) by (cbn in Hi; clear - Hi; lia).
            + replace (slc + i + 1 - (slc + i)) with 1 by (clear; lia).
              exact (ZcC2TopA0.ac_byte _ _ SP (slc + i) CIBd HBX ltac:(clear - ATL LOSP'; lia)
                       (ZcMainKitA.aclient_addr_mono _ _ _ _ _ LBX (CSL' (slc + i) ltac:(clear - Hi8; lia)))
                       (AMS (slc + i) ltac:(clear - Hi8; lia))).
            + replace (dlc + i + 1 - (dlc + i)) with 1 by (clear; lia).
              exact (ZcC2TopA0.ac_byte _ _ SP (dlc + i) CIBd HBX ltac:(clear - ATL LOSP'; lia)
                       (ZcMainKitA.aclient_addr_mono _ _ _ _ _ LBX (CDL' (dlc + i) ltac:(clear - Hi8; lia)))
                       (AMD (dlc + i) ltac:(clear - Hi8; lia))). }
        assert (MIW : Mem.mem_inv psegs MW).
        { apply (IbRt6a.mem_inv_agree _ mX MW AGW); [| exact MIX].
          intros z Hz. cbn [in_franges] in Hz. destruct Hz as [Hz|[Hz|[]]]; [apply MSX| apply MDX]; clear - Hz; lia. }
        assert (RTW : RtCellsA.rt_cellsA MW).
        { apply (IbRt6a.rt_cellsA_agree _ mX MW AGW); [| exact RTX].
          intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin SLCI DLCI. lia. }
        assert (ERRW : exists errv, rw_cells psegs MW RERRNO_A [C4 errv]).
        { destruct ERRX as (errv0 & HE). exists errv0.
          apply (ZcMainKitA.img_cells_agreeA mX MW _ _ _ HE AGW); [| clear - EPB2; lia| cbn; clear - EPB2; lia].
          intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin HAn SLCI DLCI. lia. }
        assert (STW : stk psegs MW lo FA).
        { apply (ZcC2KeepA.stk_keep_pw mX MW lo FA STX); [clear - HHI' Eih; lia|].
          intros x Hx. apply KSW; clear - Hx SLA DLA ATL LOSP' Fa1; lia. }
        assert (SZW : stk_shz0 psegs MW FA ZcHkStmtIA.IEZ_STACK_A).
        { unfold stk_shz0, ZcHkStmtIA.IEZ_STACK_A, A_d2wStmt.D2W_STACK_A.
          pose proof SZX as SZX'. unfold stk_shz0, ZcHkStmtIA.INFZ_STACK_A, A_infwStmt.INFW_STACK_A in SZX'.
          assert (SB8 : shz0 Segs6a.s6a_segs mX (FA - 8192) 8192).
          { eapply (ZcC2EntA4.zc_shz0_mid mX (FA - 17152) 17152); [exact SZX' | | | | | | reflexivity | |];
              clear - Fa1 Fa2 LOSP' HHI'; Z.div_mod_to_equations; lia. }
          eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ mX MW); [exact AGW| | exact SB8].
          intros x Hx Hin. cbn [in_franges] in Hin.
          unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia).
          change (2 ^ 3) with 8 in Hx. pose proof SLAM as SLAM'. pose proof DLAM as DLAM'.
          unfold amem_rng, SHB, HIGHMEM_LO in SLAM', DLAM'.
          clear - Hx Hin SLAM' DLAM' Fa1 Fa2 LOSP' HHI' SPT Ly3. Z.div_mod_to_equations. lia. }
        (* ---- inflateEnd(S) ---- *)
        pose proof (INFEND L RNGX dX sX (LB ++ LBL) LBLX (FKBo 2 F :: FK) MW (zw ZcU2LoopA2.pcz_u2ier) (zw FA) gp tp
                      c0 c1 c2 (zw SP) (zw FA) w11 w12 e3 e4 e5 e6 e7 (zw F) (zw dlc) (zw slc)
                      (zw (u2_left y)) (zw (u2_err y mod 2 ^ 64)) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                      (zw SHB) (zw (u2_len y + u2_avail_in y)) c3 c4 c5 c6 FRX fcX lo
                      ZcU2LoopA3.HA0A (u2_s y) (u2_z y) (F + 32)) as H1E.
        rewrite UFA in H1E.
        specialize (H1E SRW HPW LRX (proj2 IDSX) MIW RTW ERRW STW ATL HHI
                        ltac:(clear - Fa1 LOSP'; unfold ZcHkStmtIA.IEZ_LO_A, A_d2wStmt.D2W_LO_A,
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia)
                        ltac:(clear - Fa1 SPT; lia) ltac:(clear - Fa2; Z.div_mod_to_equations; lia)
                        SZW TP ltac:(vm_compute; reflexivity) FRMY FRE
                        ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(clear - FB; lia)
                        ltac:(unfold A_i2wStmt.ZSTRM_SIZE_A; clear - FB ATL; lia)
                        ltac:(exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                              cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; unfold A_i2wStmt.ZSTRM_SIZE_A;
                              clear - F0; lia)
                        (RMX _ _ RLO) (RMX _ _ RLS) (RMX _ _ RIM) (RMX _ _ RIS) (RMX _ _ RPV) (RMX _ _ RSV)).
        apply (ZcU2ModelA.u2_rest_splitA (amallocD RESV) afreeD dlen (zlength inb) y dX RNGX sX _ QT _ H1E).
        intros rE dE sE RNGE msE POSTE. cbv beta iota in POSTE.
        destruct POSTE as (FPE & t0E & t1E & t2E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E & FRe
                           & fcE & mE & -> & FRME & EZR & EDE & HPE & SOE & MIE & RTE & ERRE & STE & SZE & SCE & KPE).
        (* inflateEnd freed every block of the loop's table *)
        assert (PERMF : Permutation (ZcHkStmtIA.zc_ie_freesA (u2_s y)) (map fst (d_blocks dX))).
        { etransitivity; [| apply Permutation_sym; exact PBX].
          unfold ZcHkStmtIA.zc_ie_freesA, LibRepA.inf_blksA, LibRepA.oblkA.
          destruct (is_window_blk (u2_s y)); [apply perm_swap| reflexivity]. }
        destruct (ZcLiftA.rems_allA _ _ _ LRX PERMF) as [LR0 BR0].
        rewrite LR0, app_nil_r in HPE, KPE. rewrite BR0 in EDE.
        replace (ret_pc (zw ZcU2LoopA2.pcz_u2ier)) with (zw ZcU2LoopA2.pcz_u2ier) by (apply bv_eq; vm_compute; reflexivity).
        (* release path: inflateEnd's fpk after the loop's fp_le; a range crosses it when zone-apart *)
        assert (FPT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNGE)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _
                      (fun b j Hq => FPX b j (FPL b j Hq)) FPE).
        assert (RME : forall A n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart L A n -> rng RNG A n ->
                                  rng RNGE A n)
          by (intros A n Z Rq; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk _ _ _ _ _ FPT Rq Z)).
        assert (KFE : forall x : word, F <= bv_unsigned x < F + 256 -> ~ (F + 32 + 56 <= bv_unsigned x < F + 32 + 64) ->
                        mE x = MW x).
        { intros x Hx N. rewrite <- (zw_u x). refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
          - right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
            cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia.
          - clear - N. lia. }
        (* ---- the rc (zlib 1.4: +0x448 .. the epilogue, on err and len + avail_in) ---- *)
        match goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) =>
          destruct (@ZcU2ExitA.u2_rc14 (OP.mkFP FRe fcE) RNGE mE R (u2_err y mod 2 ^ 64) (u2_len y + u2_avail_in y)
                      eq_refl eq_refl EVR ltac:(clear - LNR AIR LAIR; lia))
            as (R5 & MS5 & G510 & KEEP5) end.
        rewrite !BK.mkst_MS in MS5.
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGE _ _ MS5)
                      ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR5.
        cbn [ms_regs MS] in RFR5.
        (* ---- what the release reads, at mE: kept from M along the run ---- *)
        assert (FKF : forall x : word, (F <= bv_unsigned x < F + 32 \/ F + 248 <= bv_unsigned x < F + 256) -> mE x = M x).
        { intros x Hx. assert (Hx' : F <= bv_unsigned x < F + 256) by (clear - Hx; lia).
          rewrite (KFE x Hx' ltac:(clear - Hx; lia)), (KFW x Hx').
          refine (proj1 (KMMX x _ _ _ _)).
          - right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
            cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx'. lia.
          - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx EPB2 FB. lia.
          - cbn [in_franges]. clear - Hx. lia.
          - unfold ZcHkStmtIA.zcXA. pose proof (S2F _ Hx) as N2. clear - Hx N2 EPB2 FB. lia. }
        assert (SVC : forall x : word, FA <= bv_unsigned x < SP -> mE x = M x).
        { intros x Hx.
          assert (E5 : mE x = MW x).
          { rewrite <- (zw_u x). refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
            - left. clear - Hx SPT Ly3. lia.
            - clear - Hx FAF FB. lia. }
          rewrite E5, (KSW x ltac:(clear - Hx SLA ATL LOSP' Fa1; lia) ltac:(clear - Hx DLA ATL LOSP' Fa1; lia)).
          exact (SVX x Hx). }
        assert (SV5 : forall r o, In (r, o) ZcC2EntA1.c2_saved ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mE (SP - ZcKitA.ZC_SAVE + o) 8
                    (bv_unsigned (getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9
                                           s10 s11 ra ra ra ra) (Z_to_bv 5 r)))).
        { intros r0 o Hro. pose proof (ZcC2EntA4.c2_saved_off r0 o Hro) as Ho.
          rewrite <- (ZcMainKitA.c2_saved_regs ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4
                        a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r0 o Hro).
          apply (ZcC2TopA1.cell_keep_pw M mE); [unfold ZcKitA.ZC_SAVE; clear - Ho LOSP' HHI'; lia
                                               | unfold ZcKitA.ZC_SAVE; clear - Ho SPT Ly3; lia| | exact (SV r0 o Hro)].
          intros x Hx. unfold ZcKitA.ZC_SAVE in Hx. apply SVC. clear - Hx Fa1 Ho. lia. }
        assert (FLW5 : rw_cells psegs mE (F + 248) [C8 (Z_to_bv 64 (AF.fflag L 2 F))]).
        { apply (ZcC2KeepA.rw_cells_keep_pw M mE); [clear - F0; lia| cbn; clear - FB AHi; lia| | exact FLW].
          intros x Hx. cbn in Hx. apply FKF. clear - Hx. lia. }
        assert (WF5 : forall x : word, F <= bv_unsigned x < F + 8 -> mE x <> None).
        { intros x Hx. rewrite (FKF x ltac:(clear - Hx; lia)). apply FMP. clear - Hx. lia. }
        assert (WS5 : forall x : word, ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> mE x <> None).
        { intros x Hx.
          assert (EZ : ZcC2EntA2.zfsh F = shadow_of F) by (rewrite ShadowSym.shadow_of_div; reflexivity).
          assert (NZ : Z.of_nat (nshz F 256) = 32).
          { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8. clear - F64 F0.
            Z.div_mod_to_equations. lia. }
          assert (MXq : M x <> None).
          { unfold ShadowWrA.shw in SWF. rewrite NZ in SWF.
            exact (ZdDeflRepA.mapped_of_wr_atA M _ 32 SWF ltac:(right; rewrite <- EZ; unfold ZcC2EntA2.zfsh;
                     change (2 ^ 3) with 8; clear - F0 Eih; Z.div_mod_to_equations; lia) x ltac:(rewrite <- EZ; exact Hx)). }
          assert (XB : 2147450880 <= bv_unsigned x < 17594333495296
                       /\ F <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < F + 256).
          { unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
            change (2 ^ 3) with 8 in Hx. pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'.
            clear - Hx F64 F0 DAF' FIN1 FIN2 AF1. unfold AF.FAKESZ in *. Z.div_mod_to_equations. lia. }
          assert (CLs : forall (LBz : list AB.ablock) SPz, In (FKBo 2 F) LBz ->
                          AM.aclient_addr (AM.aci AI) LBz SPz (bv_unsigned x)).
          { intros LBz SPz HIn. right. right. right.
            exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
            split; [| symmetry; apply AM.shad_unshad].
            right. right. exists 2, F, (AF.fk_fsize 2). split; [exact HIn|]. rewrite ZcC2TopA1.fk_fsize2. clear - XB. lia. }
          destruct (SHNX (bv_unsigned x) (proj1 XB)) as (N1 & N2 & N3).
          assert (E1 : m' x = M x).
          { rewrite <- (zw_u x).
            exact (proj1 (KP2 (bv_unsigned x) (OP.u64_range x)
                            (CLs (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA ltac:(apply in_or_app; right; left; reflexivity)) N2)). }
          assert (MX1 : M1 x <> None) by (apply GR1; rewrite E1; exact MXq).
          assert (E3 : mX x = M1 x).
          { rewrite <- (zw_u x).
            exact (proj1 (KPX (bv_unsigned x) (OP.u64_range x)
                            (CLs (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA ltac:(apply in_or_app; right; left; reflexivity)) N1)). }
          assert (E5 : mE x = MW x).
          { rewrite <- (zw_u x).
            refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x)
                            (CLs (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA ltac:(apply in_or_app; right; left; reflexivity)) _)).
            pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'.
            clear - XB DAF' FIN1 FIN2. unfold AF.FAKESZ in *. lia. }
          rewrite E5. apply GRW. rewrite E3. exact MX1. }
        assert (HP5 : AHEAPa L RNGE (psa_m sE) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) mE).
        { eapply (AM.AI_perm AI); [| exact HPE]. apply Permutation_sym, Permutation_middle. }
        assert (RCR64 : 0 <= ZcU2ExitA.u2_rcZ14 (u2_err y mod 2 ^ 64) (u2_len y + u2_avail_in y) < 2 ^ 64).
        { unfold ZcU2ExitA.u2_rcZ14. clear - EVR.
          destruct (_ =? 2); cbv iota; [lia|]. destruct (_ =? 1); cbv iota; [lia|].
          destruct (_ && _); cbv iota; [lia| exact EVR]. }
        (* ---- the release and the epilogue (zlib 1.4: +0x1d8 ..) ---- *)
        pose proof (ZcU2TopA5.u2_release AI FREL FFA L RNGE (psa_m sE) (map to_ablock (LB ++ LBL) ++ FK) mE R5 FRe fcE
                      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                      (ZcU2ExitA.u2_rcZ14 (u2_err y mod 2 ^ 64) (u2_len y + u2_avail_in y)) RFR5
                      (eq_trans (KEEP5 8%bv eq_refl) (zw_u sp)) G510
                      (KEEP5 24%bv eq_refl) (KEEP5 25%bv eq_refl) (KEEP5 18%bv eq_refl) (KEEP5 3%bv eq_refl)
                      (KEEP5 4%bv eq_refl)
                      ltac:(clear - LOSP' HHI' SPT Ly3; lia) SP16 RA2 RCR64 HP5 F0 F64 ABK
                      ltac:(clear - FB ATL LOSP'; lia) ltac:(clear - ATL LOSP'; lia)
                      ltac:(clear - HHI' LOSP' SPT Ly3; unfold amem_rng, SHB, HIGHMEM_LO; lia)
                      FLW5 SV5 MIE RTE WF5 WS5
                      (RME (SP - 160) 160
                         ltac:(apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; clear - LOSP' SPT ATL; lia)
                         ltac:(apply (rng_sub _ _ _ _ _ RLO); clear - LOSP' SPT; lia))
                      (RME F 256 ltac:(apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_ablk; exact ABK)
                         ltac:(apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia))
                      (RME (ZcC2EntA2.zfsh F) 32
                         ltac:(apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_fake;
                               clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
                         ltac:(apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
                                     unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                                     rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations;
                                     lia))) as REL.
        destruct REL as (ms3 & MS3 & Q3).
        exists ms3. split; [eapply mstepsF_trans; [exact MS5| exact MS3]|].
        destruct Q3 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                        & m'' & -> & HP6 & AG6 & G6 & MI6 & RT6).
        destruct (FFA L RNGE (psa_m sE) _ mE 2 F (AF.fk_fsize 2) HP5 (or_introl eq_refl))
          as (_ & _ & _ & FLtop & _ & _ & FLbnd & _ & _).
        assert (IMGR : forall A n, 0 <= A -> A + n <= AddrAU.img_hi ->
                         disj_franges [(F, 8); (ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] A n).
        { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
          clear - Hx Hin FB FLbnd AF1 HA0 HAn F0. Z.div_mod_to_equations. lia. }
        (* ---- every client byte of the caller: from MW, from mX off the cells, from m off zcXA ---- *)
        assert (KWF : forall a, 0 <= a < 2 ^ 64 ->
                        AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                        m'' (Z_to_bv 64 a) = MW (Z_to_bv 64 a)
                        /\ (wview psegs MW (Z_to_bv 64 a) <> None -> wview psegs m'' (Z_to_bv 64 a) <> None)).
        { intros a Ha HC. pose proof (NFR a HC) as NF1.
          assert (E6 : m'' (Z_to_bv 64 a) = mE (Z_to_bv 64 a))
            by exact (ZcC2KeepA.c2_keep_rel AI FFA L RNGE (psa_m sE) _ mE m'' SP F a HP5 DAF FIN1 FIN2 F64
                        ltac:(clear - ATL LOSP'; lia) AG6 Ha HC).
          destruct (KPE a Ha (HCFA a HC) ltac:(clear - NF1; lia)) as (K1 & K2).
          split; [rewrite E6; exact K1|].
          intros W. rewrite (ZcC2KeepA.wview_eqA mE m'' _ E6). exact (K2 W). }
        assert (KXF : forall a, 0 <= a < 2 ^ 64 ->
                        AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                        ~ (slc <= a < slc + 8) -> ~ (dlc <= a < dlc + 8) -> m'' (Z_to_bv 64 a) = mX (Z_to_bv 64 a)).
        { intros a Ha HC N1 N2. rewrite (proj1 (KWF a Ha HC)).
          assert (XU : bv_unsigned (Z_to_bv 64 a) = a) by (apply u_zw_small; exact Ha).
          apply KSW; rewrite XU; assumption. }
        assert (KALLF : forall a, 0 <= a < 2 ^ 64 ->
                          AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                          ~ ZcStmtA.zcXA dst dlen dlc slc a -> m'' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
        { intros a Ha HC HX.
          assert (NX : ~ (dst <= a < dst + dlen) /\ ~ (dlc <= a < dlc + 8) /\ ~ (slc <= a < slc + 8)
                       /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) /\ ~ (RERRNO_A <= a < RERRNO_A + 4)).
          { unfold ZcStmtA.zcXA, A_hookStmt.hook_XA in HX. clear - HX SLC0.
            split; [tauto|]. split; [tauto|].
            split; [intros Yq; apply HX; right; right; left; split; [lia| exact Yq]| tauto]. }
          destruct NX as (N0 & N1 & N2 & N3 & N4). pose proof (NFR a HC) as NF1.
          rewrite (KXF a Ha HC N2 N1).
          assert (XU : bv_unsigned (Z_to_bv 64 a) = a) by (apply u_zw_small; exact Ha).
          apply KMX; rewrite XU; [exact HC| exact N1| | |].
          - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - NF1 N3 N4. lia.
          - cbn [in_franges]. clear - NF1. lia.
          - unfold ZcHkStmtIA.zcXA. clear - NF1 N0 N3 N4; lia. }
        (* the stack window's shadow: the caller's, kept *)
        assert (DSAM : dlen = 0 \/ amem_rng dst dlen) by (right; exact (proj1 OAM)).
        assert (KSH : forall P n, ATOP <= P -> P mod 8 = 0 -> 0 < n -> P + n <= 2 ^ 47 ->
                        shz0 Segs6a.s6a_segs m P n -> shz0 Segs6a.s6a_segs m'' P n).
        { intros P n HP1 HP8 Hn HPn S.
          apply (ZcC2KeepA.shz0_keep_pw m m'' P n); [| | | exact S].
          - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
            clear - HP1 ALo. Z.div_mod_to_equations. lia.
          - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
            clear - HP1 ALo Hn HPn. Z.div_mod_to_equations. lia.
          - intros x Hx. rewrite <- (zw_u x).
            assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47
                         /\ 2147450880 <= bv_unsigned x < 17594333495296).
            { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
              rewrite !Z.shiftr_div_pow2 in Hx by (clear; lia).
              change (2 ^ 3) with 8 in Hx. clear - Hx HP1 HP8 Hn HPn ALo AHi. Z.div_mod_to_equations. lia. }
            apply KALLF; [apply OP.u64_range| |].
            + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
              split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
            + unfold ZcStmtA.zcXA, A_hookStmt.hook_XA. pose proof SLAM as SLAM'. pose proof DLAM as DLAM'.
              unfold amem_rng, SHB, HIGHMEM_LO in SLAM', DLAM', DSAM.
              clear - XB SLAM' DLAM' DSAM EPB2 Eih. lia. }
        (* ---- uncompress2_z's post: the common facts (zlib 1.4's result) ---- *)
        assert (SLR : 0 <= zlength inb - (u2_len y + u2_avail_in y) < 2 ^ 64) by (clear - BY1 BY2 BY3 BY4 INL; lia).
        assert (URES : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dlen (zlength inb) y =
                       ((if u2_err y =? Z_STREAM_END then Z_OK
                         else if u2_err y =? Z_NEED_DICT then Z_DATA_ERROR
                         else if (u2_err y =? Z_BUF_ERROR) && (u2_len y + u2_avail_in y =? 0) then Z_DATA_ERROR
                         else u2_err y),
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y, zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y), zlength inb - (u2_len y + u2_avail_in y))).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res. cbv zeta.
          rewrite (ZIface.wrap64_id (u2_len y + u2_avail_in y)) by (clear - LNR AIR LAIR; lia).
          rewrite (ZIface.wrap64_id (u2_left y + u2_avail_out y)) by (clear - LFR0 AOR BY5 BY6 BY7 DL ZOY; lia).
          rewrite DVE.
          rewrite (ZIface.wrap64_id (zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))) by (clear - ZOY BY5 BY6 BY7 DL; lia).
          rewrite (ZIface.wrap64_id (zlength inb - (u2_len y + u2_avail_in y)) SLR).
          reflexivity. }
        assert (EDD : sd_blocks dE (d_blocks dE ++ d_blocks d) = sd_alloc_n d (d_alloc_n dE)).
        { rewrite EDE. exact (f_equal (fun e => sd_blocks (sd_alloc_n e (d_alloc_n dX)) (d_blocks d)) DFRX). }
        assert (EA : forall k, d_alloc_n (sd_alloc_n d k) = k) by (intros k; destruct d; reflexivity).
        assert (EAE : d_alloc_n dE = d_alloc_n dX) by (rewrite EDE; reflexivity).
        assert (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m'' (sd_alloc_n d (d_alloc_n dE))).
        { assert (EPBX : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK
                         /\ 0 <= PAEF_EXT) by (vm_compute; repeat split; discriminate).
          assert (A4 : aef_cells psegs PAEF_BLOCK PAEF_EXT MW dX).
          { apply (ZcMainKitA.aef_cells_agreeA mX MW dX _ AEFX AGW). intros A n H0 HA z Hz Hin. cbn [in_franges] in Hin.
            clear - Hz Hin HA SLCI DLCI. lia. }
          pose proof HCI as (_ & (iv2 & Hiv2 & I2a & I2b) & (iv3 & Hiv3 & I3a & I3b)).
          unfold PAEF_EXT_MAX in I3b.
          assert (KCI : forall A n iv, In iv (AM.aci AI) -> fst iv <= A -> A + n <= snd iv -> A + n <= AddrAU.img_hi ->
                          forall x : word, A <= bv_unsigned x < A + n -> mE x = MW x).
          { intros A n iv Hiv Ia Ib Ic x Hx. rewrite <- (zw_u x).
            refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
            - right. left. exists iv. split; [exact Hiv| clear - Ia Ib Hx; lia].
            - clear - Hx Ic FB. lia. }
          destruct A4 as (B1 & B2 & B3 & (rest & Hr & B4)).
          assert (A5 : aef_cells psegs PAEF_BLOCK PAEF_EXT mE dX).
          { refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj Hr _))))).
            - apply (ZcC2KeepA.rw_cells_keep_pw MW mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B1].
              intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
              clear - Hx. lia.
            - apply (ZcC2KeepA.rw_cells_keep_pw MW mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B2].
              intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
              clear - Hx. lia.
            - apply (ZcC2KeepA.rw_cells_keep_pw MW mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B3].
              intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
              clear - Hx. lia.
            - apply (ZcC2KeepA.rw_cells_keep_pw MW mE);
                [clear - EPBX; lia
                | first [ (clear - EPBX; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                        | idtac "FB10-L1913"; (cbn; clear - EPBX; lia) ]
                | | exact B4].
              intros x Hx.
              first [ change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z in Hx | idtac "FB11-L1921"; cbn in Hx ].
              apply (KCI PAEF_EXT 4096 iv3 Hiv3 I3a I3b ltac:(clear - EPBX; lia)).
              clear - Hx. lia. }
          apply (ZcMainKitA.aef_cells_eqdA m'' dX); [exact (ZcMainKitA.aef_cells_agreeA mE m'' dX _ A5 AG6 IMGR)| | |].
          - transitivity (d_sched32 d); [destruct d; reflexivity| symmetry; exact SCX].
          - rewrite EA. exact EAE.
          - transitivity (d_cfg d); [destruct d; reflexivity| symmetry; exact CFX]. }
        assert (ERR6 : exists errv', rw_cells psegs m'' RERRNO_A [C4 errv']).
        { destruct ERRE as (errv0 & HE). exists errv0.
          exact (ZcMainKitA.img_cells_agreeA mE m'' _ _ _ HE AG6 IMGR ltac:(clear - EPB2; lia) ltac:(cbn; clear - EPB2; lia)). }
        assert (STK6 : stk psegs m'' lo SP).
        { assert (STKM : stk psegs M FA SP).
          { pose proof (ZcC2TopA0.stk_growZ m M lo SP SP STK G1 ltac:(clear - HHI' Eih; lia) (Z.le_refl _))
              as (SG0 & SG1 & SG2).
            split; [clear - SG0 SG1 Fa1 LOSP'; lia|]. split; [clear - SG0 SG1 Fa1 LOSP'; lia|].
            intros q Hq. apply SG2. clear - Hq Fa1 LOSP'. lia. }
          assert (STKmE : stk psegs mE FA SP).
          { apply (ZcC2KeepA.stk_keep_pw M mE FA SP STKM ltac:(clear - FB ATL LOSP' Fa1 HHI' Eih; lia)).
            intros x Hx. apply SVC. exact Hx. }
          apply (ZcC2TopA0.stk_growZ mE m'' lo SP SP); [| exact G6| clear - HHI' Eih; lia| apply Z.le_refl].
          exact (stk_merge psegs mE lo FA SP STE STKmE ltac:(clear - Fa1 LOSP'; lia)). }
        assert (SZ6 : stk_shz0 psegs m'' SP ZcC2WrapA.ZC_STACK_Z).
        { change ZcC2WrapA.ZC_STACK_Z with 65472. unfold stk_shz0. pose proof SZ as SZq. unfold stk_shz0 in SZq.
          pose proof SZE as SZEq. unfold stk_shz0, ZcHkStmtIA.IEZ_STACK_A, A_d2wStmt.D2W_STACK_A in SZEq.
          assert (SA : shz0 Segs6a.s6a_segs m (SP - 65472) (FA - 8192 - (SP - 65472))).
          { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZq | | | | | | reflexivity | |];
              clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
          assert (SC : shz0 Segs6a.s6a_segs m FA (SP - FA)).
          { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZq | | | | | | reflexivity | |];
              clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
          assert (SB : shz0 Segs6a.s6a_segs m'' (FA - 8192) 8192).
          { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ mE m''); [exact AG6| | exact SZEq].
            intros x Hx Hin. cbn [in_franges] in Hin.
            assert (EN : Z.of_nat (nshz (FA - 8192) 8192) = 1024).
            { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI' Fa1; lia). change (2 ^ 3) with 8.
              clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
            rewrite EN in Hx. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by (clear - LOSP' HHI' Fa1; lia).
            change (2 ^ 3) with 8 in Hx. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
            pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
            clear - Hx Hin FB FLbnd DAF' FIN1 FIN2 Fa1 LOSP' ATL HHI' F0 SPT Ly3. Z.div_mod_to_equations. lia. }
          assert (E65 : 65472 = (FA - 8192 - (SP - 65472)) + 8192 + (SP - FA)) by (clear; lia).
          rewrite E65 at 2.
          apply (ShadowKitA.shz0_app psegs m'' (SP - 65472) (FA - 8192 - (SP - 65472) + 8192) (SP - FA));
            [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| clear - Fa1; lia| clear - SP16; Z.div_mod_to_equations; lia
            | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3; lia| |].
          - apply (ShadowKitA.shz0_app psegs m'' (SP - 65472) (FA - 8192 - (SP - 65472)) 8192);
              [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| clear; lia| clear - SP16; Z.div_mod_to_equations; lia
              | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3 Fa1; lia| |].
            + apply KSH; [clear - LOSP' ATL; lia| clear - SP16; Z.div_mod_to_equations; lia| clear - Fa1 LOSP'; lia
                         | clear - Fa1 SPT Ly3; lia| exact SA].
            + replace (SP - 65472 + (FA - 8192 - (SP - 65472))) with (FA - 8192) by (clear; lia). exact SB.
          - replace (SP - 65472 + (FA - 8192 - (SP - 65472) + 8192)) with FA by (clear; lia).
            apply KSH; [clear - LOSP' ATL Fa1; lia| clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1; lia
                       | clear - SPT Ly3; lia| exact SC]. }
        assert (KEEP6 : forall a, 0 <= a < 2 ^ 64 ->
                          AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                          ~ ZcStmtA.zcXA dst dlen dlc slc a ->
                          m'' (Mem.wa a) = m (Mem.wa a)
                          /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m'' (Mem.wa a) <> None)).
        { intros a Ha HC HX. assert (EK6 : m'' (Mem.wa a) = m (Mem.wa a)) by exact (KALLF a Ha HC HX).
          split; [exact EK6|]. intros W. rewrite (ZcC2KeepA.wview_eqA m m'' _ EK6). exact W. }
        assert (WRD6 : Mem.wr_at psegs m'' dlc 8).
        { apply (ZcMainKitA.wr_at_pw MW m'' dlc 8 (wr_at_transport psegs mX MW _ _ WRDX WMW)).
          intros x Hx W. rewrite <- (zw_u x). rewrite <- (zw_u x) in W.
          exact (proj2 (KWF (bv_unsigned x) (OP.u64_range x) (CDL' _ Hx)) W). }
        assert (DLC6 : rw_cells psegs m'' dlc [C8 (Z_to_bv 64 (zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y)))]).
        { apply (ZcMainKitA.rw8_of_wrA m'' dlc _ WRD6).
          apply (ZcC2TopA1.cell_keep_pw MW m''); [clear - DLCI Eih; lia| clear - DLC47; lia| | exact CDW].
          intros x Hx. rewrite <- (zw_u x). exact (proj1 (KWF (bv_unsigned x) (OP.u64_range x) (CDL' _ Hx))). }
        assert (WRS6 : Mem.wr_at psegs m'' slc 8).
        { apply (ZcMainKitA.wr_at_pw MW m'' slc 8 (wr_at_transport psegs mX MW _ _ WRSX WMW)).
          intros x Hx W. rewrite <- (zw_u x). rewrite <- (zw_u x) in W.
          exact (proj2 (KWF (bv_unsigned x) (OP.u64_range x) (CSL' _ Hx)) W). }
        assert (SLC6 : rw_cells psegs m'' slc [C8 (Z_to_bv 64 (zlength inb - (u2_len y + u2_avail_in y)))]).
        { apply (ZcMainKitA.rw8_of_wrA m'' slc _ WRS6).
          apply (ZcC2TopA1.cell_keep_pw MW m''); [clear - SLCI Eih; lia| clear - SLC47; lia| | exact CSW].
          intros x Hx. rewrite <- (zw_u x). exact (proj1 (KWF (bv_unsigned x) (OP.u64_range x) (CSL' _ Hx))). }
        assert (RCR : -2^31 <= (if u2_err y =? Z_STREAM_END then Z_OK
                                else if u2_err y =? Z_NEED_DICT then Z_DATA_ERROR
                                else if (u2_err y =? Z_BUF_ERROR) && (u2_len y + u2_avail_in y =? 0)
                                     then Z_DATA_ERROR else u2_err y) < 2^31).
        { clear - ERNG. destruct (u2_err y =? Z_STREAM_END); cbv iota; [unfold Z_OK; lia|].
          destruct (u2_err y =? Z_NEED_DICT); cbv iota; [unfold Z_DATA_ERROR; lia|].
          destruct (_ && _); cbv iota; [unfold Z_DATA_ERROR; lia| exact ERNG]. }
        rewrite URES. unfold QT. cbv beta iota. cbn [fst snd]. unfold ZcU2WrapA.zc_postuK.
        split; [exact FPT|].
        exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', FRe, fcE, m'', junkX.
        split; [rewrite (u2_rcZ14_eqA (u2_err y) (u2_len y + u2_avail_in y) ERNG LNAI); reflexivity|].
        split; [exact FRME|].
        rewrite EDD, !EA.
        split; [reflexivity|].
        split; [rewrite EAE; clear - TKY DAT; unfold ZcStmtA.ZC_TICKS_A in *; lia|].
        split; [exact HP6|]. split; [rewrite SOE, SOX; reflexivity|].
        split; [exact AEF6|]. split; [exact MI6|]. split; [exact RT6|]. split; [exact ERR6|].
        split; [exact STK6|]. split; [exact SZ6|]. split; [exact KEEP6|].
        split; [clear - BY5 BY6 BY7 ZOY; lia|]. split; [exact BY10|].
        split.
        { assert (DSC : rw_cells psegs mX dst ([CB (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y)) (Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))]
                                               ++ [CB (Z.to_nat (dlen - zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))) junkX])).
          { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs mX dst _ _)). split; [exact OPX|].
            cbn [Lib.Cells.cells_size csize].
            replace (dst + Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y) + 0)) with (dst + zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))
              by (unfold zlength; rewrite Nat.add_0_r; ring).
            exact ORX. }
          assert (CSZ : Z.of_nat (Lib.Cells.cells_size ([CB (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))
                                                            (Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))]
                                                        ++ [CB (Z.to_nat (dlen - zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y))) junkX]))
                        = dlen).
          { cbn [Lib.Cells.cells_size csize app]. rewrite !Nat.add_0_r. clear - BY5 BY6 BY7 ZOY.
            unfold zlength in *. lia. }
          apply (ZcC2KeepA.rw_cells_keep_pw mX m''); [clear - DSTI Eih; lia| rewrite CSZ; clear - DST47; lia| | exact DSC].
          rewrite CSZ. intros x Hx. rewrite <- (zw_u x). apply KXF; [apply OP.u64_range| | |].
          - exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDST (bv_unsigned x) Hx)).
          - clear - Hx AP4. lia.
          - clear - Hx AP2. lia. }
        split; [exact DLC6|].
        split; [intros _; exact SLC6|].
        split; [exact RCR|].
        split; [intros _; reflexivity|].
        split; [clear - BY5 BY6 BY7 ZOY; lia|].
        exact SLR.
  Qed.

  (*               Qed cut (      the theorem below had one slow Qed), made with          's tools (              ,
                 ,               ,                ): a piece of its proof as a Section lemma over the context at the cut,
     the statement from a Show dump of that context; the moved proof lines unchanged *)
  Lemma u2z_refA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src slc dlen : Z)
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
      (INL : zlength inb + 4 < 2 ^ 31)
      (DSTC : rw_cells psegs m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DLC : rw_cells psegs m dlc [C8 (wz dlen)])
      (D8 : dlc mod 8 = 0)
      (SLC : rw_cells psegs m slc [C8 (wz (zlength inb))])
      (S8 : slc mod 8 = 0)
      (SLC0 : 0 < slc)
      (CDST : ZcStmtA.zc_clientA AI LB FK SP dst dlen)
      (CDLC : ZcStmtA.zc_clientA AI LB FK SP dlc 8)
      (CSLC : ZcStmtA.zc_clientA AI LB FK SP slc 8)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (AP6 : slc + 8 <= dlc \/ dlc + 8 <= slc)
      (DSTI : AddrAU.img_hi <= dst)
      (DLCI : AddrAU.img_hi <= dlc)
      (SLCI : AddrAU.img_hi <= slc)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (SLC47 : slc + 8 <= 2 ^ 47)
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0),
    let QT : Z * list Z * Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen', slen') := r.1 in ZcU2WrapA.zc_postuK AI ZcC2WrapA.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc slc rcv out dlen' slen' (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    forall (F : Z)
      (M : mem)
      (jb : list byte),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcU2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcU2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcU2TopA1.AB.al_fake L + ZcU2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (FLW : rw_cells psegs M (F + 248) [C8 (wz (ZcU2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 dlen)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (LOSP' : lo + 65472 <= SP)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (AF1 : AddrAU.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (HHI' : 17594333495296 <= lo)
      (UFA : bv_unsigned (zw FA) = FA)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ)),
    let Q1 : option inflate_state * ZRet * DS -> PStateA -> footprint -> machine_state -> Prop := ZcHkStmtIA.iiz_postA AI (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp (zw SP) (zw FA) (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) ZcU2LoopA3.HA0A lo (F + 32) jb M in
    forall (r : ZRet)
      (d1 : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (ms2 : machine_state)
      (POST2 : Q1 (None, r, d1) s1' RNG1 ms2)
      (DAM : amem_rng dlc 8),
    implMDA RNG1 (zliftD (amallocD RESV) afreeD req_zc G0 (ZcU2TopModelU.u2_hm2 dlen inb (zlength inb) (None, r)) d1) s1' QT ms2.
  Proof using FFA FREL.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen inb junk AH SP STK ATL SPT SP16 SZ RA2 RLO RLS INL DSTC DL DLC D8 SLC S8 SLC0 CDST CDLC CSLC AP2 AP6 DSTI DLCI SLCI DST47 DLC47 SLC47 DAF DA8 QT F M jb FA HA1 F0 F64 ABK FIN1 FIN2 SV FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 LOSP' AGM' Ly3 AF1 AF2 HHI' UFA SB3 RF1 RF2 Q1 r d1 s1' RNG1 ms2 POST2 DAM.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      unfold Q1, ZcHkStmtIA.iiz_postA in POST2. cbv beta iota zeta in POST2.
      destruct POST2 as (FPL & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                         & fc' & m' & nb & NL & -> & FRM' & ED1 & TK1 & IDB & NDB & LBR1 & HP2 & SO2 & AEF2 & MI2 & RT2
                         & ERR2 & ST2 & SZ2 & KP2 & WR2 & RCB & RCN & -> & ->).
      rewrite UFA in ST2, SZ2, KP2. rewrite SB3 in TK1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2. cbv beta iota.
      apply ZcLiftA.zliftD_retA.
      replace (ret_pc (zw ZcU2EntA3.pcz_u2ii_ret)) with (zw ZcU2LoopA1.pcz_u2ii_r)
        by (apply bv_eq; vm_compute; reflexivity).
      set (rcv := zr_rc r) in *.
      assert (RC64 : 0 <= rcv mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
      assert (RCNZ : rcv mod 2 ^ 64 <> 0) by (unfold Z_OK in RCN; clear - RCB RCN; Z.div_mod_to_equations; lia).
      assert (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK
                     /\ 0 <= RERRNO_A) by (vm_compute; repeat split; discriminate).
      assert (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP) by (clear - FIN1 FIN2 AF1 AF2; unfold AF.FAKESZ in *; lia).
      destruct (@ZcU2LoopA1.u2_fail (OP.mkFP FR' fc') RNG1 m'
                  (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 rcv) a1' a2' a3'
                       a4' a5' a6' a7' (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32))
                       (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6')
                  (rcv mod 2 ^ 64) ltac:(rewrite zw_mod; reflexivity) RC64 RCNZ) as (R' & MSF & FRF).
      rewrite !BK.mkst_MS in MSF.
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG1 _ _ MSF)
                    ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR'.
      cbn [ms_regs MS] in RFR'.
      (* ---- what inflateInit_ kept ---- *)
      assert (HP3 : AHEAPa L RNG1 (psa_m s1') (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) m').
      { eapply (AM.AI_perm AI); [| exact HP2]. rewrite !app_nil_r. apply Permutation_sym, Permutation_middle. }
      assert (KDR : forall A n, AddrAU.img_hi <= A -> (A + n <= F + 44 \/ F + 144 <= A) ->
                      (forall a, A <= a < A + n ->
                         AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a) ->
                      forall x : word, A <= bv_unsigned x < A + n -> m' x = M x).
      { intros A n HAi HSi HCi x Hx. rewrite <- (zw_u x).
        refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) (HCi _ Hx) _)).
        unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. dlia_l. }
      assert (FRC : forall a, F <= a < F + 256 ->
                      AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a).
      { intros y Hy. right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
        cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. lia. }
      assert (FAF : F + 256 <= FA) by (clear - FB Fa1 LOSP' ATL; unfold ZcKitA.ZC_SAVE in *; lia).
      assert (FLW' : rw_cells psegs m' (F + 248) [C8 (Z_to_bv 64 (AF.fflag L 2 F))]).
      { (*                each side goal from its own facts first (1.5 / 1.8 s u) *)
        apply (ZcC2KeepA.rw_cells_keep_pw M m');
          [first [ (clear - FB; lia) | idtac "FB14-L313"; lia ] | first [ (cbn; clear - FB AHi; lia) | idtac "FB15-L313"; (cbn; lia) ]
          | | exact FLW].
        intros x Hx. cbn in Hx.
        apply (KDR (F + 248) 8);
          [first [ (clear - FB; lia) | idtac "FB16-L314"; lia ] | first [ (right; clear - FB; lia) | idtac "FB17-L314"; lia ]
          | intros y Hy; apply FRC; first [ (clear - Hy; lia) | idtac "FB18-L314"; lia ]
          | first [ (clear - Hx; lia) | idtac "FB19-L314"; lia ] ]. }
      assert (SV' : forall r o, In (r, o) ZcC2EntA1.c2_saved ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs m' (bv_unsigned sp - ZcKitA.ZC_SAVE + o) 8
                  (bv_unsigned (getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 ra ra ra ra) (Z_to_bv 5 r)))).
      { intros r0 o Hro. pose proof (ZcC2EntA4.c2_saved_off r0 o Hro) as Ho.
        rewrite <- (ZcMainKitA.c2_saved_regs ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4
                      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r0 o Hro).
        (*                the save cell's bounds from Ho and the stack-pointer facts first (was 2.0 s u) *)
        apply (ZcC2TopA1.cell_keep_pw M m');
          [first [ (change (bv_unsigned sp) with SP; clear - Ho LOSP' HHI'; unfold ZcKitA.ZC_SAVE; lia)
                 | idtac "FB12-L322"; (unfold ZcKitA.ZC_SAVE; lia) ]
          |first [ (change (bv_unsigned sp) with SP; clear - Ho SPT Ly3; unfold ZcKitA.ZC_SAVE; lia)
                 | idtac "FB13-L322"; (unfold ZcKitA.ZC_SAVE; lia) ]
          | | exact (SV r0 o Hro)].
        intros x Hx. unfold ZcKitA.ZC_SAVE in Hx.
        apply (KDR (SP - 104) 104); [clear - FB ATL LOSP'; lia| clear - FAF Fa1; unfold ZcKitA.ZC_SAVE in *; lia
                                    | intros y Hy; left; clear - Hy Fa1 SPT Ly3; unfold ZcKitA.ZC_SAVE in *; lia| lia]. }
      assert (WF' : forall x : word, F <= bv_unsigned x < F + 8 -> m' x <> None).
      { intros x Hx.   (*                the frame facts alone first (1.5 s u) *)
        rewrite (KDR F 8 ltac:(first [ (clear - FB; lia) | idtac "FB20-L327"; dlia_l ])
                         ltac:(first [ (left; clear - FB; lia) | idtac "FB21-L327"; dlia_l ])
                         ltac:(intros y Hy; apply FRC; first [ (clear - Hy; lia) | idtac "FB22-L327"; dlia_l ]) x Hx).
        apply FMP. first [ (clear - Hx; lia) | idtac "FB23-L327"; lia ]. }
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
          rewrite ZcC2TopA1.fk_fsize2.
          unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
          change (2 ^ 3) with 8 in Hx. clear - Hx F64. Z.div_mod_to_equations. lia.
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. unfold ZcC2EntA2.zfsh in Hx.
          change (2 ^ 3) with 8 in Hx.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
          clear - Hx DAF' FIN1 FIN2 EPB2. Z.div_mod_to_equations. lia. }
      (* ---- the release and the epilogue (+0x214 ..) ---- *)
      (* release path: inflateInit2_'s failure path frees (fpk); the stack and F's frame and shadow are zone-apart *)
      assert (RSP : rng RNG1 (bv_unsigned sp - 160) 160).
      { apply (ZcC2KeepA.rng_fpk_atop L RNG RNG1 _ _ FPL); [clear - LOSP' SPT ATL; lia|].
        apply (rng_sub _ _ _ _ _ RLO); clear - LOSP' SPT; lia. }
      assert (RFF : rng RNG1 F 256).
      { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNG1 _ _ FPL); [exact ABK|].
        apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
      assert (RFS : rng RNG1 (ZcC2EntA2.zfsh F) 32).
      { apply (ZcC2KeepA.rng_fpk_fake L RNG RNG1 _ _ FPL);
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
      pose proof (ZcU2TopA5.u2_release AI FREL FFA L RNG1 (psa_m s1') (map to_ablock (LB ++ LBL) ++ FK) m' R' FR' fc'
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (rcv mod 2 ^ 64) RFR'
                    (eq_trans (FRF 8%bv) (zw_u sp)) (eq_trans (FRF 10%bv) (eq_sym (zw_mod rcv)))
                    (FRF 24%bv) (FRF 25%bv) (FRF 18%bv) (FRF 3%bv) (FRF 4%bv)
                    ltac:(clear - LOSP' HHI' SPT Ly3; lia) SP16 RA2 RC64 HP3 F0 F64 ABK
                    ltac:(clear - FB ATL LOSP'; lia) ltac:(clear - ATL LOSP'; lia)
                    ltac:(clear - HHI' LOSP' SPT Ly3; unfold amem_rng, SHB, HIGHMEM_LO; lia)
                    FLW' SV' MI2 RT2 WF' WS' RSP RFF RFS) as REL.
      destruct REL as (ms3 & MS3 & Q3).
      exists ms3. split; [eapply mstepsF_trans; [exact MSF| exact MS3]|].
      destruct Q3 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                      & m'' & -> & HP4 & AG4 & G4 & MI4 & RT4).
      destruct (FFA L RNG1 (psa_m s1') _ m' 2 F (AF.fk_fsize 2) HP3 (or_introl eq_refl))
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
        rewrite (ZcC2KeepA.c2_keep_rel AI FFA L RNG1 (psa_m s1') _ m' m'' SP F x HP3 DAF FIN1 FIN2 F64
                   ltac:(clear - ATL LOSP'; lia) AG4 Hx HC).
        refine (proj1 (KP2 x Hx _ _)).
        - eapply ZcMainKitA.aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA x ltac:(clear - Fa1; lia) HC)].
          intros b Hb. rewrite ?app_nil_r. apply in_app_or in Hb. apply in_or_app.
          destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb].
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA. intros [Y|[Y|Y]]; [| exact (N2 Y)| exact (N3 Y)].
          unfold A_i2wStmt.ZSTRM_SIZE_A in Y.
          apply (proj1 (ZcC2KeepA.frame_notclient AI FFA L RNG (psa_m s) _ M SP F x HA1 DAF FIN1 FIN2 F64
                          ltac:(clear - ATL LOSP'; lia) HC)).
          clear - Y. lia. }
      assert (KALL : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                       ~ (dlc <= a < dlc + 8) -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
                       ~ (RERRNO_A <= a < RERRNO_A + 4) -> m'' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
      { intros x Hx HC N1 N2 N3. rewrite (KM x Hx HC N2 N3).
        exact (ZcC2KeepA.c2_keep_tK AI L RNG (psa_m s) _ m M SP FA lo dlc x 65472 AH DAF AGM' FKK SZ ltac:(clear; lia)
                 SZ1 ATL LOSP' ltac:(clear - SPT Ly3; lia) ltac:(clear - Fa1; lia) Fa2 Hx HC N1). }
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
          assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47
                       /\ 2147450880 <= bv_unsigned x < 17594333495296).
          { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
            rewrite !Z.shiftr_div_pow2 in Hx by lia.
            change (2 ^ 3) with 8 in Hx. clear - Hx HP1 HP8 Hn HPn ALo AHi. Z.div_mod_to_equations. lia. }
          apply KALL; [apply OP.u64_range| | | |].
          + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
            split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
          + clear - XB DAM. unfold amem_rng, SHB, HIGHMEM_LO in DAM. lia.
          + clear - XB EPB2. lia.
          + clear - XB EPB2. lia. }
      (* ---- uncompress2_z's post ---- *)
      unfold QT. cbv beta iota. unfold ZcU2WrapA.zc_postuK.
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
      split; [clear - TK1; unfold ZcStmtA.ZC_TICKS_A in *; lia|].
      split; [exact HP4|]. split; [exact SO2|].
      split.
      { apply (ZcMainKitA.aef_cells_eqdA m'' d1); [exact (ZcMainKitA.aef_cells_agreeA m' m'' d1 _ AEF2 AG4 IMGR)| | |].
        all: rewrite ED1; destruct d; reflexivity. }
      split; [exact MI4|]. split; [exact RT4|].
      split.
      { destruct ERR2 as (ev & HE). exists ev.
        exact (ZcMainKitA.img_cells_agreeA m' m'' _ _ _ HE AG4 IMGR ltac:(clear - EPB2; lia)
                 ltac:(cbn; clear - EPB2; lia)). }
      split.
      { assert (STKM : stk psegs M FA SP).
        { pose proof (ZcC2TopA0.stk_growZ m M lo SP SP STK G1 ltac:(clear - HHI'; lia) ltac:(lia)) as (S0 & S1 & S2).
          split; [clear - S0 S1 Fa1 LOSP'; lia|]. split; [clear - S0 S1 Fa1 LOSP'; lia|].
          intros y Hy. apply S2. clear - Hy Fa1 LOSP'. lia. }
        assert (STKm' : stk psegs m' FA SP).
        { apply (ZcC2KeepA.stk_keep_pw M m' FA SP STKM ltac:(clear - FB ATL LOSP' Fa1 HHI'; lia)).
          intros x Hx. apply (KDR FA (SP - FA)); [clear - FB ATL LOSP' Fa1 HHI'; lia| clear - FAF; lia
                                                  | intros y Hy; left; clear - Hy SPT Ly3; lia| clear - Hx; lia]. }
        apply (ZcC2TopA0.stk_growZ m' m'' lo SP SP); [| exact G4| clear - HHI'; lia| lia].
        exact (stk_merge psegs m' lo FA SP ST2 STKm' ltac:(clear - Fa1 LOSP'; lia)). }
      split.
      { change ZcC2WrapA.ZC_STACK_Z with 65472. unfold stk_shz0. unfold stk_shz0 in SZ.
        unfold stk_shz0, ZcHkStmtIA.IIZ_STACK_A, A_d2wStmt.D2W_STACK_A in SZ2.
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
        { apply KALL; [exact Hx| exact HC| | |];
            intros Y; apply HX; unfold ZcStmtA.zcXA, A_hookStmt.hook_XA; disj_pick Y. }
        split; [exact E|]. intros W. rewrite (ZcC2KeepA.wview_eqA m m'' _ E). exact W. }
      split; [match goal with |- ?z <= _ => replace z with 0 by reflexivity end; clear - DL; lia|]. split; [constructor|].
      split.
      { apply (ZcC2KeepA.rw_cells_recastA m'' dst [CB (Z.to_nat dlen) junk]).
        - apply (ZcC2KeepA.rw_cells_keep_pw m m''); [clear - DSTI; lia| cbn; clear - DL DST47; lia| | exact DSTC].
          intros x Hx. cbn [Lib.Cells.cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
          rewrite <- (zw_u x). apply KALL; [apply OP.u64_range| | | |].
          + exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDST (bv_unsigned x) ltac:(clear - Hx; lia))).
          + clear - Hx AP2. lia.
          + clear - Hx EPB2 DSTI. lia.
          + clear - Hx EPB2 DSTI. lia.
        - destruct DSTC as [[W _] _].
          match goal with |- context [Z.to_nat (dlen - ?z)] => replace (dlen - z) with dlen by (change z with 0; lia) end.
          exact (conj eq_refl (conj (proj1 W) I)).
        - reflexivity. }
      split.
      { assert (DLM : rw_cells psegs M dlc [C8 (Z_to_bv 64 dlen)])
          by exact (ZdDeflRepA.rw8_of_cellA m M dlc dlen _ DLC (ShadowKitA.wmono_grow psegs m M G1) CDL).
        apply (ZcC2KeepA.rw_cells_keep_pw M m''); [clear - DLCI; lia| cbn; clear - DLC47; lia| | exact DLM].
        intros x Hx. cbn in Hx. rewrite <- (zw_u x). apply KM; [apply OP.u64_range| | |].
        + exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDLC (bv_unsigned x) ltac:(clear - Hx; lia))).
        + clear - Hx EPB2 DLCI. lia.
        + clear - Hx EPB2 DLCI. lia. }
      split.
      { intros _. apply (ZcC2KeepA.rw_cells_keep_pw m m''); [clear - SLCI; lia| cbn; clear - SLC47; lia| | exact SLC].
        intros x Hx. cbn in Hx. rewrite <- (zw_u x). apply KALL; [apply OP.u64_range| | | |].
        + exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CSLC (bv_unsigned x) ltac:(clear - Hx; lia))).
        + clear - Hx AP6. lia.
        + clear - Hx EPB2 SLCI. lia.
        + clear - Hx EPB2 SLCI. lia. }
      split; [exact RCB|]. split; [intros C; exfalso; exact (RCN C)|]. split; [clear - DL; lia|].
      pose proof (ZIface.zlength_nonneg inb) as ZIN. clear - ZIN INL. lia.
  Qed.

  (*               Qed cut (      the theorem below had one slow Qed), made with          's tools (              ,
                 ,               ,                ): a piece of its proof as a Section lemma over the context at the cut,
     the statement from a Show dump of that context; the moved proof lines unchanged *)
  Lemma u2z_xA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (lo dst dlc src slc dlen : Z)
      (inb : list Z)
      (junk : list byte)
      (AH : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m)
      (ARS : AMalloc_iface.aresv_ok L RESV)
      (HCI : A_hookStmt.hook_ciA CI)
      (LBR : LibRepA.lbl_relA (d_blocks d) LBL)
      (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d)
      (DS32 : 0 <= d_sched32 d < 2 ^ 32)
      (DAN : 0 <= d_alloc_n d)
      (DAT : d_alloc_n d + ZcStmtA.ZC_TICKS_A < 2 ^ 31)
      (DCF : Forall (fun b : Z => 0 <= b < 256) (d_cfg d))
      (IDS : ids_ok (d_blocks d) (d_alloc_n d))
      (RFK : AFake_iface.afake_rng L RNG)
      (UAR : uar_on psegs m)
      (SMF : FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 2)
      (MI : mem_inv psegs m)
      (RT : RtCellsA.rt_cellsA m)
      (ERR : exists errv : word, rw_cells psegs m RERRNO_A [C4 errv]),
    let SP : Z := bv_unsigned sp in
    forall (STK : stk psegs m lo SP)
      (ATL : ATOP + 4096 <= lo)
      (HHI : HIGHMEM_LO <= lo)
      (LOSP : lo + 65472 <= SP)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegs m SP 65472)
      (SW : ShadowWrA.stk_shw psegs m SP 65472)
      (TP : tp = wz RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (MAL : Forall (fun r : Z => In [ABase.AMALLOC_PC; r] (ABase.al_U L)) ZcStmtA.UNZ_MALLOCS)
      (MAL0 : In [ABase.AMALLOC_PC] (ABase.al_U L))
      (FRE : Forall (fun r : Z => In [ABase.AFREE_PC; r] (ABase.al_U L)) ZcStmtA.UNZ_FREE_RAS)
      (VB : bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49])
      (VS : exists vk : Z, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RLS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (RIM : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo))
      (RIS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo))
      (IMG0 : INF_IMG m)
      (INB : bytes_at psegs m src (Stdio.to_bytes inb))
      (INBB : Forall (fun b : Z => 0 <= b < 256) inb)
      (INL : zlength inb + 4 < 2 ^ 31)
      (SRC0 : 0 < src)
      (PAD : bytes_at psegs m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]))
      (DSTC : rw_cells psegs m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DST0 : 0 < dst)
      (DLC : rw_cells psegs m dlc [C8 (wz dlen)])
      (D8 : dlc mod 8 = 0)
      (SLC : rw_cells psegs m slc [C8 (wz (zlength inb))])
      (S8 : slc mod 8 = 0)
      (SLC0 : 0 < slc)
      (CSRC : ZcStmtA.zc_clientA AI LB FK SP (src - 4) (zlength inb + 4))
      (CDST : ZcStmtA.zc_clientA AI LB FK SP dst dlen)
      (CDLC : ZcStmtA.zc_clientA AI LB FK SP dlc 8)
      (CSLC : ZcStmtA.zc_clientA AI LB FK SP slc 8)
      (HBS : A_infwStmt.in_blocksA LB (src - 4) (zlength inb + 4))
      (HBD : A_infwStmt.in_blocksA LB dst dlen \/ ZiBackStmtA.in_fake_listA FK dst dlen)
      (AP1 : src + zlength inb <= dst \/ dst + dlen <= src - 4)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (AP3 : dlc + 8 <= src - 4 \/ src + zlength inb <= dlc)
      (AP4 : slc + 8 <= dst \/ dst + dlen <= slc)
      (AP5 : slc + 8 <= src - 4 \/ src + zlength inb <= slc)
      (AP6 : slc + 8 <= dlc \/ dlc + 8 <= slc)
      (SRCI : AddrAU.img_hi <= src - 4)
      (DSTI : AddrAU.img_hi <= dst)
      (DLCI : AddrAU.img_hi <= dlc)
      (SLCI : AddrAU.img_hi <= slc)
      (SRC47 : src + zlength inb <= 2 ^ 47)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (SLC47 : slc + 8 <= 2 ^ 47)
      (SLS : ZdStmtA.slice_okA RNG m (src - 4) (zlength inb + 4))
      (SLD : ZdStmtA.slice_okA RNG m dst (1 `max` dlen))
      (DSZ0 : shz0 psegs m dlc 8)
      (DAM0 : amem_rng dlc 8)
      (DRNG : rng RNG dlc 8)
      (DRDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1)
      (SSZ0 : shz0 psegs m slc 8)
      (SAM0 : amem_rng slc 8)
      (SRNG : rng RNG slc 8)
      (SRDS : rng RNG (slc / 2 ^ 3 + 2147450880) 1)
      (SMF0 : FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0)
      (UCHW : In [ABase.AMALLOC_PC; AddrAU.f_updatewindow + 244] (ABase.al_U L))
      (MAL1 : In [AB.AMALLOC_PC; ZcHkStmtIA.IIZ_MRA] (AB.al_U L))
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0)
      (DAB : AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ))
      (ZIN : 0 <= zlength inb)
      (aR : Z * list Z * Z * Z)
      (gR : zghost)
      (E : uncompress2_hm ivar_16 (hooksD req_zc G0) dlen inb (zlength inb) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (aR, gR))
      (HF : ZcLift.frees_ok (rev (zg_log gR)) []),
    let QT : Z * list Z * Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen', slen') := r.1 in ZcU2WrapA.zc_postuK AI ZcC2WrapA.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m lo dst dlen dlc slc rcv out dlen' slen' (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    forall (SRCT : src + zlength inb <= ATOP)
      (DSTT : dst + dlen <= ATOP)
      (F : Z)
      (M : mem)
      (ja jb : list byte)
      (x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcU2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcU2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcU2TopA1.AB.al_fake L + ZcU2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw slc) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (CF8 : cell Segs6a.s6a_segs M (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880))
      (C16 : cell Segs6a.s6a_segs M (FA + 16) 8 (slc / 2 ^ 3 + 2147450880))
      (C24 : cell Segs6a.s6a_segs M (FA + 24) 8 dst)
      (C48 : cell Segs6a.s6a_segs M (FA + 48) 8 F)
      (ZS : rw_cells psegs M (F + 32) [C8 (zw src); C4 (zw 0); CB 52 ja; C8 (zw 0); C8 (zw 0); C8 (zw 0); CB 24 jb])
      (SZS : shz0 Segs6a.s6a_segs M (F + 32) 112)
      (FLW : rw_cells psegs M (F + 248) [C8 (wz (ZcU2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 dlen)
      (MI1 : mem_inv Segs6a.s6a_segs M)
      (RT1 : RtCellsA.rt_cellsA M)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (AGM : forall x : word, ~ FA - 4096 <= bv_unsigned x < SP -> ~ in_franges (FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) (bv_unsigned x) -> M x = m x)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (LOSP' : lo + 65472 <= SP)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Eih : AddrAU.img_hi = AddrAU.img_hi)
      (Ly1 : ABase.al_bot L + 8388608 = ABase.al_top L)
      (Ly2 : ABase.al_top L mod 4096 = 0)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (Ly4 : ATOP - 160 <= ABase.al_bot L <= ATOP + 3936)
      (AF1 : AddrAU.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (IMGK : forall A n : Z, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) A n)
      (RWM : forall (A : Z) (cs : list Cells.cell), rw_cells psegs m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi -> rw_cells psegs M A cs)
      (EPB : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
      (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT M (sd_blocks d []))
      (ERR1 : exists errv : word, rw_cells psegs M RERRNO_A [C4 errv])
      (EVP : 0 <= ZcStmtA.ZC_VER_U /\ ZcStmtA.ZC_VER_U + 1 <= AddrAU.img_hi)
      (VB1 : bytes_at psegs M ZcStmtA.ZC_VER_U [Z_to_bv 8 49])
      (VS1 : exists vk : Z, u8ro psegs M (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256)
      (STK1 : stk psegs M lo FA)
      (SZD : stk_shz0 psegs M FA 8192)
      (HAP : AHEAPa L RNG (psa_m s) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) M)
      (RAR : 0 <= bv_unsigned ra < 2 ^ 64)
      (S0R : 0 <= bv_unsigned s0 < 2 ^ 64)
      (HHI' : 17594333495296 <= lo)
      (UFA : bv_unsigned (zw FA) = FA)
      (USP : bv_unsigned (zw SP) = SP)
      (SB1 : d_blocks (sd_blocks d []) = [])
      (SB2 : d_sched32 (sd_blocks d []) = d_sched32 d)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (SB4 : d_cfg (sd_blocks d []) = d_cfg d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ))
      (RF3 : rng RNG (ALayout.al_dtls L) 4096)
      (RPV : rng RNG (F + 32) A_i2wStmt.ZSTRM_SIZE_A)
      (RSV : rng RNG (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))),
    let Q1 : option inflate_state * ZRet * DS -> PStateA -> footprint -> machine_state -> Prop := ZcHkStmtIA.iiz_postA AI (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp (zw SP) (zw FA) (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) ZcU2LoopA3.HA0A lo (F + 32) jb M in
    forall (H1 : implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk : zhooks zghost => inflateInit2_m ivar_16 hk {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} DEF_WBITS) (sd_blocks d [])) s Q1 (MS (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp x5 x6 x7 (zw SP) (zw FA) (wz (F + 32)) (wz AddrAU.d_uncompr____str) (wz A_i2wStmt.ZSTRM_SIZE_A) x13 x14 x15 x16 x17 (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) x28 x29 x30 x31) FR (wz AddrAU.f_inflateInit_) fc None M (seg_rom psegs)))
      (ist : inflate_state)
      (r : ZRet)
      (g1 : zghost)
      (d1 : DS)
      (s1' : PStateA)
      (RNG1 : footprint)
      (EI : inflateInit2_m ivar_16 (hooksD req_zc G0) {| CkZAgree.ZI.zc_input := []; CkZAgree.ZI.zc_avail_out := 0; CkZAgree.ZI.zc_strm := zstrm0 |} DEF_WBITS {| zg_tick := d_alloc_n (sd_blocks d []); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (Some ist, r, g1))
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m' : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM' : frm0 fc')
      (ED1 : d1 = sd_alloc_n (sd_blocks (sd_blocks d []) nb) (d_alloc_n d1))
      (TK1 : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + 1)
      (IDB : forall b : N, In b (map fst nb) -> d_alloc_n (sd_blocks d []) <= Z.of_N b < d_alloc_n d1)
      (NDB : List.NoDup (map fst nb))
      (LBR1 : LibRepA.lbl_relA nb NL)
      (HP2 : AHEAPa L RNG1 (psa_m s1') (map to_ablock ((LB ++ LBL) ++ NL) ++ FKBo 2 F :: FK) m')
      (SO2 : psa_so s1' = psa_so s)
      (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d1)
      (MI2 : mem_inv psegs m')
      (RT2 : RtCellsA.rt_cellsA m')
      (ERR2 : exists errv' : word, rw_cells psegs m' RERRNO_A [C4 errv'])
      (ST2 : stk psegs m' lo FA)
      (SZ2 : stk_shz0 psegs m' FA ZcHkStmtIA.IIZ_STACK_A)
      (KP2 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr CI (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a -> ~ ZcHkStmtIA.iizX (F + 32) a -> m' (wa a) = M (wa a) /\ (wview psegs M (wa a) <> None -> wview psegs m' (wa a) <> None))
      (WR2 : wr_at psegs m' (F + 32) A_i2wStmt.ZSTRM_SIZE_A)
      (RCB : - 2 ^ 31 <= zr_rc r < 2 ^ 31)
      (FPL : ITreeAU2.fp_le RNG RNG1)
      (RC0 : zr_rc r = Z_OK)
      (PNB : Permutation (map fst nb) (LibRepA.inf_blksA ist)),
    let z1 : zstrm := InflateIeqApi.zs_with_dt (zr_strm r) 0 in
    forall (SREP : ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m' (LibRepA.bmapA nb (NL ++ [])) ZcU2LoopA3.HA0A (F + 32) z1 ist)
      (HD0 : is_head ist = 0)
      (CAR0 : InflateCarDef.CAR ist)
      (Et : d_alloc_n d1 = zg_tick g1)
      (Es : d_sched32 d1 = d_sched32 d)
      (Ec : d_cfg d1 = d_cfg d)
      (JS : ZLogUncompress.JST (is_self_blk ist) ist)
      (WIN : is_window_blk ist = None)
      (TKI : zg_tick g1 = ZLiftFacts.ticks 1 (d_alloc_n (sd_blocks d [])))
      (CR0 : InflateCarDef.CAR ist)
      (UI0 : InflateInvCall.UI ist)
      (TOT0 : zs_total_out (zr_strm r) = 0)
      (EZ1 : z1 = zr_strm r)
      (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= RERRNO_A)
      (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP)
      (FAF : F + 256 <= FA)
      (FRC : forall a : Z, F <= a < F + 256 -> AM.aclient_addr CI (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a)
      (C24m : cell Segs6a.s6a_segs m' (FA + 24) 8 dst)
      (RFAm : rng RNG1 (FA + 24) 8)
      (CSH : cell Segs6a.s6a_segs m' ((F + 32 + 24) / 2 ^ 3 + 2147450880) 1 0)
      (MSO : forall x : word, F + 32 + 24 <= bv_unsigned x < F + 32 + 36 -> m' x <> None)
      (RSO : rng RNG1 (F + 32 + 24) 12)
      (RSS : rng RNG1 ((F + 32 + 24) / 2 ^ 3 + 2147450880) 1)
      (R1 : bvmap 5 word)
      (M1 : mem)
      (MS1 : mstepsF Segs6a.s6a_segs RNG1 (MS (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6') FR' (zw ZcU2LoopA1.pcz_u2ii_r) fc' None m' Segs6a.s6a_rom) (MS R1 FR' (zw ZcU2LoopA1.pcz_u2out) fc' None M1 Segs6a.s6a_rom))
      (G22 : PropExec.getr R1 22 = zw ZcU2LoopA1.U2MAXZ)
      (KEEP1 : forall q : reg, SymEx2Tac.reg_in q [10%bv; 11%bv; 22%bv] = false -> PropExec.getr R1 q = PropExec.getr (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6') q)
      (CNO : cell Segs6a.s6a_segs M1 (F + 32 + 24) 8 dst)
      (CAO : cell Segs6a.s6a_segs M1 (F + 32 + 32) 4 0)
      (AG1 : agree_out [(F + 32 + 24, 12)] m' M1)
      (GR1 : forall x : word, m' x <> None -> M1 x <> None)
      (RFR1 : RF.rfull R1)
      (T0R : 0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2 ^ 31)
      (BK0 : ZcU2StepU.u2_bk inb dlen {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |})
      (PRM0 : ZcU2StepU.u2_prime {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |})
      (MD0 : ZcU2StepU.u2_mdl (is_self_blk ist) {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |})
      (TK0 : ZcU2StepU.u2_tk (d_alloc_n d) {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |} (d_alloc_n d + 1))
      (M0 : ZcU2StepU.u2M {| u2_s := ist; u2_z := z1; u2_len := zlength inb; u2_left := dlen; u2_in_pos := 0; u2_avail_in := 0; u2_avail_out := 0; u2_out_rev := []; u2_err := Z_OK |} = zlength inb + dlen)
      (DISJB : forall b : ABase.ablock, In b (map to_ablock (LB ++ LBL) ++ FK) -> AB.ab_addr b + AB.ab_size b <= F \/ F + 256 <= AB.ab_addr b)
      (BLKB : forall b : ABase.ablock, In b (map to_ablock (LB ++ LBL) ++ FK) -> AddrAU.img_hi <= AB.ab_addr b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
      (SRCB' : (src + zlength inb <= F \/ F + 256 <= src - 4) /\ src + zlength inb <= ATOP)
      (DSTB' : (dst + dlen <= F \/ F + 256 <= dst) /\ dst + dlen <= ATOP)
      (KM1 : forall x : word, AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) -> ~ dlc <= bv_unsigned x < dlc + 8 -> ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x)
      (OAM : amem_rng dst dlen /\ AddrAU.img_hi <= dst)
      (SHNX : forall a : Z, 2147450880 <= a < 17594333495296 -> ~ (F + 32 <= a < F + 32 + 112 \/ dst <= a < dst + dlen \/ ZcHkStmtIA.zcXA a) /\ ~ ZcHkStmtIA.iizX (F + 32) a /\ ~ in_franges [(F + 32 + 24, 12)] a)
      (FKS : forall (mc : mem) (x : word), (forall a : Z, 0 <= a < 2 ^ 64 -> AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA a -> ~ (F + 32 <= a < F + 32 + 112 \/ dst <= a < dst + dlen \/ ZcHkStmtIA.zcXA a) -> mc (wa a) = M1 (wa a) /\ (wview psegs M1 (wa a) <> None -> wview psegs mc (wa a) <> None)) -> ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> mc x = M x /\ (wview psegs M x <> None -> wview psegs mc x <> None)),
    forall (y : u2st) (d0 : DS) (s12 : PStateA) (RNG0 : footprint) (LBL1 : list ablk3) (m'0 : mem) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (ra' q0 q1 q2 a1 a2 a3 a0 a8 a9 a10 q3 q4 q5 q6 : word), ZcU2LoopA3.SU.u2_bk inb dlen y -> ZcU2LoopA3.SU.u2_mdl (is_self_blk ist) y -> d_alloc_n d + 1 <= d_alloc_n d0 <= d_alloc_n d + 2 -> u2_err y <> Z_OK -> - 2 ^ 31 <= u2_err y < 2 ^ 31 -> ZcU2LoopA3.u2_memA AI src dst dlen L (LB ++ LBL) FK F FA lo (d_sched32 d) (d_cfg d) s M1 RNG1 (sd_blocks d []) y (u2_avail_in y) (u2_avail_out y) d0 s12 RNG0 LBL1 m'0 -> frm0 fc'0 -> implMDA RNG0 (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk : zhooks zghost => ZcU2TopModelU.REST_hm dlen (zlength inb) hk y) d0) s12 QT (MS (ZcU2LoopA3.u2R dlc slc F FA gp tp (zw SP) ra' (u2_len y) (u2_left y) q0 q1 q2 (wz (u2_err y)) a1 a2 a3 a0 a8 a9 a10 q3 q4 q5 q6) FR'0 (wz ZcU2LoopA2.pcz_u2exit) fc'0 None m'0 (seg_rom psegs)).
  Proof using FFA FREL INFEND.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk AH ARS HCI LBR AEF DS32 DAN DAT DCF IDS RFK UAR SMF MI RT ERR SP STK ATL HHI LOSP SPT SP16 SZ SW TP RA2 FRM MAL MAL0 FRE VB VS RLO RLS RIM RIS IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0 CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47 SLS SLD DSZ0 DAM0 DRNG DRDS SSZ0 SAM0 SRNG SRDS SMF0 UCHW MAL1 DAF DA8 DAB ZIN aR gR E HF QT SRCT DSTT F M ja jb x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 FA HA1 F0 F64 ABK FIN1 FIN2 SV CF8 C16 C24 C48 ZS SZS FLW SWF FMP CDL MI1 RT1 SZ1 AGM FKK G1 Fa1 Fa2 LOSP' AGM' Eih Ly1 Ly2 Ly3 Ly4 AF1 AF2 IMGK RWM EPB AEF1 ERR1 EVP VB1 VS1 STK1 SZD HAP RAR S0R HHI' UFA USP SB1 SB2 SB3 SB4 RF1 RF2 RF3 RPV RSV Q1 H1 ist r g1 d1 s1' RNG1 EI t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 HP2 SO2 AEF2 MI2 RT2 ERR2 ST2 SZ2 KP2 WR2 RCB FPL RC0 PNB z1 SREP HD0 CAR0 Et Es Ec JS WIN TKI CR0 UI0 TOT0 EZ1 EPB2 FB FAF FRC C24m RFAm CSH MSO RSO RSS R1 M1 MS1 G22 KEEP1 CNO CAO AG1 GR1 RFR1 T0R BK0 PRM0 MD0 TK0 M0 DISJB BLKB SRCB' DSTB' KM1 OAM SHNX FKS.
    pose proof (@ATOP_hi rc) as AHi0. pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      intros y dX sX RNGX LBLX mX FRX fcX raX c0 c1 c2 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 BKY MDLY TKY ERRY ERNG MMY FRMY.
      destruct MMY as (SRX & CURX & OPX & (junkX & ORX) & HPX & LRX & AEFX & ERRX & MIX & RTX & STX & SZX & IDSX & SCX
                       & CFX & DFRX & SOX & TOTX & PBX & FPX & KPX).
      destruct CURX as (CNIX & CAIX & CNOX & CAOX).
      pose proof BKY as (BY1 & BY2 & BY3 & BY4 & BY5 & BY6 & BY7 & BY8 & BY9 & BY10).
      assert (ZOY : 0 <= zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y)) by apply zlength_nonneg.
      assert (EVR : 0 <= u2_err y mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; clear; lia).
      assert (LNR : 0 <= u2_len y < 2 ^ 64) by (clear - BY1 BY2 BY3 BY4 INL; lia).
      assert (AIR : 0 <= u2_avail_in y < 2 ^ 32) by (clear - BY1 BY2 BY3 BY4 INL; lia).
      assert (LAIR : u2_len y + u2_avail_in y < 2 ^ 64) by (clear - BY1 BY2 BY3 BY4 INL; lia).
      assert (LNAI : 0 <= u2_len y + u2_avail_in y < 2 ^ 64) by (clear - LNR AIR LAIR; lia).
      assert (LFR0 : 0 <= u2_left y < 2 ^ 64) by (clear - BY5 BY6 BY7 DL ZOY; lia).
      assert (AOR : 0 <= u2_avail_out y < 2 ^ 32) by (clear - BY5 BY6 BY7 DL ZOY; lia).
      (* zlib 1.4: *destLen := dlen - (left + avail_out), the output's length *)
      assert (DVE : dlen - (u2_left y + u2_avail_out y) = zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y)) by (clear - BY7; lia).
      assert (RMX : forall A n, rng RNG A n -> rng RNGX A n)
        by (intros A n Rq; exact (ZcC2KeepA.rng_mono RNG1 RNGX _ _ FPX (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL Rq))).
      assert (CIBd : forall iv, In iv (AM.aci AI) -> 0 <= fst iv /\ snd iv <= AB.AIMG_HI)
        by (intros iv Hiv; exact (conj (AM.AI_aci_lo AI iv Hiv) (AM.AI_aci_img AI iv Hiv))).
      assert (HBC : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) ->
                      AB.AIMG_HI <= AB.ab_addr b /\ 0 <= AB.ab_size b /\ AB.ab_addr b + AB.ab_size b <= ATOP)
        by (intros b Hb; exact (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb)).
      (* ---- the caller's two length cells (ZcU2WrapA.len_cellA facts): amem, off the fake frame, client ---- *)
      pose proof (ShadowA.shz0_shz psegs m slc 8 ltac:(clear - SLCI; lia) ltac:(clear; lia) SSZ0) as SZs.
      pose proof (ShadowA.shz0_shz psegs m dlc 8 ltac:(clear - DLCI; lia) ltac:(clear; lia) DSZ0) as SZd.
      pose proof SAM0 as SLAM. pose proof DAM0 as DLAM. pose proof SRNG as RGs. pose proof DRNG as RGd.
      assert (AMS : forall a, slc <= a < slc + 8 -> a < SHB \/ HIGHMEM_LO <= a)
        by (intros a Ha; clear - Ha SLAM; unfold amem_rng in SLAM; lia).
      assert (AMD : forall a, dlc <= a < dlc + 8 -> a < SHB \/ HIGHMEM_LO <= a)
        by (intros a Ha; clear - Ha DLAM; unfold amem_rng in DLAM; lia).
      assert (CSL' : forall x, slc <= x < slc + 8 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP x)
        by (intros x Hx; exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CSLC x Hx))).
      assert (CDL' : forall x, dlc <= x < dlc + 8 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP x)
        by (intros x Hx; exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDLC x Hx))).
      assert (NFR : forall x, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP x -> ~ (F <= x < F + 256))
        by (intros x HC; exact (proj1 (ZcC2KeepA.frame_notclient AI FFA L RNG (psa_m s) _ M SP F x HA1 DAF FIN1 FIN2 F64
                                          ltac:(clear - ATL LOSP'; lia) HC))).
      assert (SLF : slc + 8 <= F \/ F + 256 <= slc).
      { pose proof (NFR slc (CSL' slc ltac:(clear; lia))) as N1.
        pose proof (NFR (slc + 7) (CSL' (slc + 7) ltac:(clear; lia))) as N2. clear - N1 N2. lia. }
      assert (DLF : dlc + 8 <= F \/ F + 256 <= dlc).
      { pose proof (NFR dlc (CDL' dlc ltac:(clear; lia))) as N1.
        pose proof (NFR (dlc + 7) (CDL' (dlc + 7) ltac:(clear; lia))) as N2. clear - N1 N2. lia. }
      assert (CLX : forall x, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP x ->
                      (x < SHB \/ HIGHMEM_LO <= x) -> SP <= x \/ x < ATOP).
      { intros x HC HAm. destruct (ZcC2TopA0.client_app_cases _ _ SP x CIBd HBC HC HAm) as [X|[(_ & X)|(b & Hb & Hr)]].
        - left. clear - X. lia.
        - right. unfold AB.AIMG_HI in X. clear - X FB. lia.
        - right. pose proof (HBC b Hb) as (_ & _ & Bq). clear - Hr Bq. lia. }
      assert (SLA : SP <= slc \/ slc + 8 <= ATOP).
      { pose proof (CLX slc (CSL' slc ltac:(clear; lia)) (AMS slc ltac:(clear; lia))) as X1.
        pose proof (CLX (slc + 7) (CSL' (slc + 7) ltac:(clear; lia)) (AMS (slc + 7) ltac:(clear; lia))) as X2.
        clear - X1 X2 ATL LOSP'. lia. }
      (* zlib 1.4: *destLen's cell is any client cell (a wrapper's frame word above SP, or below ATOP) *)
      assert (DLA : SP <= dlc \/ dlc + 8 <= ATOP).
      { pose proof (CLX dlc (CDL' dlc ltac:(clear; lia)) (AMD dlc ltac:(clear; lia))) as X1.
        pose proof (CLX (dlc + 7) (CDL' (dlc + 7) ltac:(clear; lia)) (AMD (dlc + 7) ltac:(clear; lia))) as X2.
        clear - X1 X2 ATL LOSP'. lia. }
      (* the output range against the frame, the run's top and the two cells *)
      assert (S2F : forall a, (F <= a < F + 32 \/ F + 248 <= a < F + 256) -> ~ (dst <= a < dst + dlen)).
      { intros a Ha. destruct DSTB' as (DB & _). clear - Ha DB DL. lia. }
      assert (S2B : dst + dlen <= ATOP) by exact (proj2 DSTB').
      assert (S2S : dst + dlen <= slc \/ slc + 8 <= dst) by (clear - AP4 DL; lia).
      assert (S2L : dst + dlen <= dlc \/ dlc + 8 <= dst) by (clear - AP2 DL; lia).
      assert (HCFA : forall x, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP x ->
                       AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA x).
      { intros x HC. eapply ZcMainKitA.aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA x ltac:(clear - Fa1; lia) HC)].
        intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
      (* ---- what mX keeps: from M (inflateInit_, the setup, the loop) and from the caller's m (M1's KM1) ---- *)
      assert (KMMX : forall x : word,
                AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA (bv_unsigned x) ->
                ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) ->
                ~ ((F + 32 <= bv_unsigned x < F + 32 + 112) \/ (dst <= bv_unsigned x < dst + dlen)
                   \/ ZcHkStmtIA.zcXA (bv_unsigned x)) ->
                mX x = M x /\ (wview psegs M x <> None -> wview psegs mX x <> None)).
      { intros x HC N1 N2 N3.
        assert (HC' : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA (bv_unsigned x))
          by (rewrite app_nil_r; exact HC).
        assert (EXw : Mem.wa (bv_unsigned x) = x) by (unfold Mem.wa; apply Z_to_bv_bv_unsigned).
        destruct (KP2 (bv_unsigned x) (OP.u64_range x) HC' N1) as (K1a & K1b). rewrite EXw in K1a, K1b.
        assert (E2 : M1 x = m' x) by exact (AG1 x N2).
        destruct (KPX (bv_unsigned x) (OP.u64_range x) HC N3) as (K3a & K3b). rewrite EXw in K3a, K3b.
        split; [rewrite K3a, E2; exact K1a|].
        intros W. apply K3b. rewrite (ZcC2KeepA.wview_eqA m' M1 _ E2). exact (K1b W). }
      assert (SVX : forall x : word, FA <= bv_unsigned x < SP -> mX x = M x).
      { intros x Hx. refine (proj1 (KMMX x _ _ _ _)).
        - left. clear - Hx SPT Ly3. lia.
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx FAF EPB2 FB. lia.
        - cbn [in_franges]. clear - Hx FAF. lia.
        - unfold ZcHkStmtIA.zcXA. clear - Hx FAF S2B EPB2 FB ATL LOSP' Fa1. lia. }
      assert (KMX : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) ->
                ~ (dlc <= bv_unsigned x < dlc + 8) -> ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) ->
                ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) ->
                ~ ((F + 32 <= bv_unsigned x < F + 32 + 112) \/ (dst <= bv_unsigned x < dst + dlen)
                   \/ ZcHkStmtIA.zcXA (bv_unsigned x)) ->
                mX x = m x).
      { intros x HC N0 N1 N2 N3. rewrite <- (KM1 x HC N0 N1 N2).
        destruct (KPX (bv_unsigned x) (OP.u64_range x) (HCFA _ HC) N3) as (K3a & _).
        assert (EXw : Mem.wa (bv_unsigned x) = x) by (unfold Mem.wa; apply Z_to_bv_bv_unsigned).
        rewrite EXw in K3a. exact K3a. }
      assert (KSHX : forall x : word, 2147450880 <= bv_unsigned x < 17594333495296 ->
                (exists a', (ATOP <= a' < 2 ^ 47 \/ AB.in_fake (map to_ablock (LB ++ LBL) ++ FK) a')
                            /\ bv_unsigned x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad a') ->
                mX x = m x).
      { intros x XB (a' & Ha' & Ex). destruct (SHNX (bv_unsigned x) XB) as (N3 & N1 & N2).
        apply KMX; [| | exact N1| exact N2| exact N3].
        - right. right. right. exists a'. split; [destruct Ha' as [Hq|Hq]; [left; exact Hq| right; right; exact Hq]| exact Ex].
        - clear - XB DLAM. unfold amem_rng, SHB, HIGHMEM_LO in DLAM. lia. }
      (* ---- the cells the exit reads, at mX ---- *)
      assert (KSLX : forall x : word, slc <= bv_unsigned x < slc + 8 -> mX x = m x).
      { intros x Hx. pose proof (NFR _ (CSL' _ Hx)) as NF. apply KMX.
        - exact (CSL' _ Hx).
        - clear - Hx AP6. lia.
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx NF EPB2 SLCI. lia.
        - cbn [in_franges]. clear - NF. lia.
        - unfold ZcHkStmtIA.zcXA. clear - Hx NF S2S EPB2 SLCI. lia. }
      assert (KDLX : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> mX x = M x).
      { intros x Hx. pose proof (NFR _ (CDL' _ Hx)) as NF. refine (proj1 (KMMX x (HCFA _ (CDL' _ Hx)) _ _ _)).
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx NF EPB2 DLCI. lia.
        - cbn [in_franges]. clear - NF. lia.
        - unfold ZcHkStmtIA.zcXA. clear - Hx NF S2L EPB2 DLCI. lia. }
      assert (SHXS : mX (Z_to_bv 64 (slc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
      { pose proof (shz8_byteA m slc S8 SLCI SLC47 SZs) as B0.
        assert (XB : 2147450880 <= slc / 2 ^ 3 + 2147450880 < 17594333495296)
          by (clear - SLCI SLC47 Eih; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        assert (UX : bv_unsigned (Z_to_bv 64 (slc / 2 ^ 3 + 2147450880)) = slc / 2 ^ 3 + 2147450880)
          by (apply u_zw_small; clear - XB; lia).
        assert (ESH : slc / 2 ^ 3 + 2147450880 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad slc)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by (clear; lia);
              ring).
        destruct (ZcC2TopA0.client_app_cases _ _ SP slc CIBd HBC (CSL' slc ltac:(clear; lia)) (AMS slc ltac:(clear; lia)))
          as [X|[(_ & X)|(b & Hb & Hr)]].
        - rewrite (KSHX (Z_to_bv 64 (slc / 2 ^ 3 + 2147450880))); [exact B0| rewrite UX; exact XB|].
          exists slc. split; [left; clear - X ATL LOSP'; lia| rewrite UX; exact ESH].
        - exfalso. unfold AB.AIMG_HI in X. clear - X SLCI. lia.
        - destruct b as [[p|c] A k]; cbn [AB.ab_addr AB.ab_size] in Hr.
          + (* a heap block of the caller: its shadow is the allocator's, the same at m and at mX *)
            assert (INX : In (AB.mkABlock (AB.ABHeap p) A k) (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK)).
            { apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left| right; right; exact Hb].
              rewrite map_app. apply in_or_app. left. exact Hb. }
            pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ AH Hb) as (_ & (_ & _ & _ & A16) & _ & _ & ABm & _).
            pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ HPX INX) as (_ & _ & _ & _ & ABX & _).
            assert (G8 : 0 <= (slc - A) / 8 /\ 8 * ((slc - A) / 8) < k) by (clear - Hr S8 A16; Z.div_mod_to_equations; lia).
            pose proof (ABm _ (proj1 G8) (proj2 G8)) as V0. pose proof (ABX _ (proj1 G8) (proj2 G8)) as V1.
            assert (EA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + (slc - A) / 8
                         = slc / 2 ^ 3 + 2147450880).
            { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
              rewrite Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8. clear - Hr S8 A16.
              Z.div_mod_to_equations. lia. }
            rewrite EA in V0, V1. rewrite <- B0. exact (eq_trans V1 (eq_sym V0)).
          + (* a live fake frame of the caller: its shadow is a client byte *)
            rewrite (KSHX (Z_to_bv 64 (slc / 2 ^ 3 + 2147450880))); [exact B0| rewrite UX; exact XB|].
            exists slc. split; [right; exists c, A, k; exact (conj Hb Hr)| rewrite UX; exact ESH]. }
      assert (SHXD : mX (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
      { pose proof (shz8_byteA m dlc D8 DLCI DLC47 SZd) as B0.
        assert (XB : 2147450880 <= dlc / 2 ^ 3 + 2147450880 < 17594333495296)
          by (clear - DLCI DLC47 Eih; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        assert (UX : bv_unsigned (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = dlc / 2 ^ 3 + 2147450880)
          by (apply u_zw_small; clear - XB; lia).
        assert (ESH : dlc / 2 ^ 3 + 2147450880 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad dlc)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by (clear; lia);
              ring).
        destruct (ZcC2TopA0.client_app_cases _ _ SP dlc CIBd HBC (CDL' dlc ltac:(clear; lia)) (AMD dlc ltac:(clear; lia)))
          as [X|[(_ & X)|(b & Hb & Hr)]].
        - rewrite (KSHX (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))); [exact B0| rewrite UX; exact XB|].
          exists dlc. split; [left; clear - X ATL LOSP'; lia| rewrite UX; exact ESH].
        - exfalso. unfold AB.AIMG_HI in X. clear - X DLCI. lia.
        - destruct b as [[p|c] A k]; cbn [AB.ab_addr AB.ab_size] in Hr.
          + (* a heap block of the caller: its shadow is the allocator's, the same at m and at mX *)
            assert (INX : In (AB.mkABlock (AB.ABHeap p) A k) (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK)).
            { apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left| right; right; exact Hb].
              rewrite map_app. apply in_or_app. left. exact Hb. }
            pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ AH Hb) as (_ & (_ & _ & _ & A16) & _ & _ & ABm & _).
            pose proof (AM.AI_block AI _ _ _ _ _ _ _ _ HPX INX) as (_ & _ & _ & _ & ABX & _).
            assert (G8 : 0 <= (dlc - A) / 8 /\ 8 * ((dlc - A) / 8) < k) by (clear - Hr D8 A16; Z.div_mod_to_equations; lia).
            pose proof (ABm _ (proj1 G8) (proj2 G8)) as V0. pose proof (ABX _ (proj1 G8) (proj2 G8)) as V1.
            assert (EA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + (dlc - A) / 8
                         = dlc / 2 ^ 3 + 2147450880).
            { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
              rewrite Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8. clear - Hr D8 A16.
              Z.div_mod_to_equations. lia. }
            rewrite EA in V0, V1. rewrite <- B0. exact (eq_trans V1 (eq_sym V0)).
          + (* a live fake frame of the caller: its shadow is a client byte *)
            rewrite (KSHX (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))); [exact B0| rewrite UX; exact XB|].
            exists dlc. split; [right; exists c, A, k; exact (conj Hb Hr)| rewrite UX; exact ESH]. }
      assert (CSSX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX (slc / 2 ^ 3 + 2147450880) 1 0)
        by (apply ZcC2TopA0.cell1_0_of_byte; [clear - SLCI SLC47 Eih; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia| exact SHXS]).
      assert (CSDX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX (dlc / 2 ^ 3 + 2147450880) 1 0)
        by (apply ZcC2TopA0.cell1_0_of_byte; [clear - DLCI DLC47 Eih; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia| exact SHXD]).
      assert (SLCX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX slc 8 (zlength inb)).
      { apply (ZcC2TopA1.cell_keep_pw m mX); [clear - SLCI Eih; lia| clear - SLC47; lia| | exact (ZdDeflRepA.rw8_cellA m _ _ SLC)].
        intros x Hx. exact (KSLX x Hx). }
      assert (DLX0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX dlc 8 dlen).
      { apply (ZcC2TopA1.cell_keep_pw M mX); [clear - DLCI Eih; lia| clear - DLC47; lia| | exact CDL].
        intros x Hx. exact (KDLX x Hx). }
      assert (WRSX : Mem.wr_at psegs mX slc 8).
      { apply (ZcMainKitA.wr_at_pw m mX slc 8 (proj2 SLC)). intros x Hx W.
        rewrite (ZcC2KeepA.wview_eqA m mX x (KSLX x Hx)). exact W. }
      assert (WRDX : Mem.wr_at psegs mX dlc 8).
      { pose proof (wr_at_transport psegs m M _ _ (proj2 DLC) (ShadowKitA.wmono_grow psegs m M G1)) as W1.
        apply (ZcMainKitA.wr_at_pw M mX dlc 8 W1). intros x Hx W.
        rewrite (ZcC2KeepA.wview_eqA M mX x (KDLX x Hx)). exact W. }
      assert (MSX : forall x : word, slc <= bv_unsigned x < slc + 8 -> mX x <> None)
        by (intros x Hx; exact (ZdDeflRepA.mapped_of_wr_atA mX slc 8 WRSX ltac:(right; exact SLCI) x Hx)).
      assert (MDX : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> mX x <> None)
        by (intros x Hx; exact (ZdDeflRepA.mapped_of_wr_atA mX dlc 8 WRDX ltac:(right; exact DLCI) x Hx)).
      assert (CF8X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880)).
      { apply (ZcC2TopA1.cell_keep_pw M mX); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; lia| | exact CF8].
        intros x Hx. apply SVX. clear - Hx Fa1. lia. }
      assert (C16X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX (FA + 16) 8 (slc / 2 ^ 3 + 2147450880)).
      { apply (ZcC2TopA1.cell_keep_pw M mX); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; lia| | exact C16].
        intros x Hx. apply SVX. clear - Hx Fa1. lia. }
      pose proof (ZdDeflRepA.rw4_cellA mX _ _ CAIX) as CAI4.
      pose proof (ZdDeflRepA.rw4_cellA mX _ _ CAOX) as CAO4.
      assert (TOC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs mX (F + 32 + 40) 8 (zs_total_out (u2_z y))).
      { pose proof SRX as (sq & _ & Sx & Wx & hx & ZSx & _).
        destruct ZSx as (_ & _ & _ & _ & _ & TOx & _). exact (ZdDeflRepA.rw8_cellA mX _ _ TOx). }
      (* the footprint the exit reads *)
      pose proof (RMX _ _ SRDS) as RSSX. pose proof (RMX _ _ DRDS) as RDSX.
      assert (RAIX : rng RNGX (F + 32 + 8) 4)
        by (apply RMX; apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia).
      assert (RAOX : rng RNGX (F + 32 + 32) 4)
        by (apply RMX; apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia).
      assert (RTOX : rng RNGX (F + 32 + 40) 8)
        by (apply RMX; apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia).
      assert (RFAX : rng RNGX (FA + 8) 16)
        by (apply RMX; apply (rng_sub _ _ _ _ _ RLO); clear - Fa1 LOSP' SPT; lia).
      pose proof (RMX _ _ RGs) as RSLX. pose proof (RMX _ _ RGd) as RDLX.
      (* a client byte of the caller (amem) is in none of the stream's blocks *)
      assert (NLC : forall a, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                      (a < SHB \/ HIGHMEM_LO <= a) -> forall blk, In blk LBLX ->
                      ~ (ab3_addr blk <= a < ab3_addr blk + ab3_size blk)).
      { intros a HC HAm blk INBk Ha.
        assert (IB : In (to_ablock blk) (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK)).
        { apply in_or_app. left. apply in_map. apply in_or_app. right. exact INBk. }
        assert (EB : AB.ab_addr (to_ablock blk) = ab3_addr blk /\ AB.ab_size (to_ablock blk) = ab3_size blk)
          by (destruct blk as [[p A] k]; split; reflexivity).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HPX IB) as (QB1 & _ & QB2).
        rewrite (proj1 EB) in QB1. rewrite (proj1 EB), (proj2 EB) in QB2. unfold AB.AIMG_HI in QB1.
        destruct (ZcC2TopA0.client_app_cases _ _ SP a CIBd HBC HC HAm) as [X|[(_ & X)|(b' & Hb' & Hr')]].
        - clear - X Ha QB2 ATL LOSP'. lia.
        - unfold AB.AIMG_HI in X. clear - X Ha QB1. lia.
        - assert (NE : b' <> to_ablock blk).
          { intros EQ. pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HPX) as ND.
            rewrite map_app, <- app_assoc in ND. apply in_app_or in Hb'. destruct Hb' as [Hb'|Hb'].
            - apply (ZcMainKitA.nodup_app_disj _ _ b' ND Hb'). apply in_or_app. left. rewrite EQ. apply in_map. exact INBk.
            - apply (ZcMainKitA.nodup_app_disj _ _ b' (NoDup_app_remove_l _ _ ND)).
              + rewrite EQ. apply in_map. exact INBk.
              + right. exact Hb'. }
          assert (IB' : In b' (map to_ablock ((LB ++ LBL) ++ LBLX) ++ FKBo 2 F :: FK)).
          { apply in_app_or in Hb'. apply in_or_app. destruct Hb' as [Hb'|Hb']; [left| right; right; exact Hb'].
            rewrite map_app. apply in_or_app. left. exact Hb'. }
          destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ b' (to_ablock blk) HPX IB' IB NE) as [D|D];
            rewrite ?(proj1 EB), ?(proj2 EB) in D; clear - D Hr' Ha; lia. }
      (* ---- after the exit's stores: inflateEnd (HKA_ZC), the rc, the release, the post; generic in the walk ---- *)
      assert (GEN : forall (MW : mem) (w11 w12 : word),
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs MW slc 8 (zlength inb - (u2_len y + u2_avail_in y)) ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs MW dlc 8 (zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_out y)) ->
        agree_out [(slc, 8); (dlc, 8)] mX MW -> (forall x : word, mX x <> None -> MW x <> None) ->
        implMDA RNGX (zliftD (amallocD RESV) afreeD req_zc G0
                        (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.REST_hm dlen (zlength inb) hk y) dX) sX QT
          (MS (mkR (zw ZcU2LoopA2.pcz_u2ier) (zw FA) gp tp c0 c1 c2 (zw SP) (zw FA) (zw (F + 32)) w11 w12 e3 e4 e5 e6
                   e7 (zw F) (zw dlc) (zw slc) (zw (u2_left y)) (zw (u2_err y mod 2 ^ 64)) (zw (F + 32))
                   (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (u2_len y + u2_avail_in y)) c3 c4 c5 c6)
              FRX (zw ZcU2LoopA2.pcz_iend) fcX None MW (seg_rom psegs))).
      { exact (u2z_genA L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk AH ARS HCI LBR AEF DS32 DAN DAT DCF IDS RFK UAR SMF MI RT ERR STK ATL HHI LOSP SPT SP16 SZ SW TP RA2 FRM MAL MAL0 FRE VB VS RLO RLS RIM RIS IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0 CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47 SLS SLD DSZ0 DAM0 DRNG DRDS SSZ0 SAM0 SRNG SRDS SMF0 UCHW MAL1 DAF DA8 DAB ZIN aR gR E HF SRCT DSTT F M ja jb x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 HA1 F0 F64 ABK FIN1 FIN2 SV CF8 C16 C24 C48 ZS SZS FLW SWF FMP CDL MI1 RT1 SZ1 AGM FKK G1 Fa1 Fa2 LOSP' AGM' Eih Ly1 Ly2 Ly3 Ly4 AF1 AF2 IMGK RWM EPB AEF1 ERR1 EVP VB1 VS1 STK1 SZD HAP RAR S0R HHI' UFA USP SB1 SB2 SB3 SB4 RF1 RF2 RF3 RPV RSV H1 ist r g1 d1 s1' RNG1 EI t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 HP2 SO2 AEF2 MI2 RT2 ERR2 ST2 SZ2 KP2 WR2 RCB FPL RC0 PNB SREP HD0 CAR0 Et Es Ec JS WIN TKI CR0 UI0 TOT0 EZ1 EPB2 FB FAF FRC C24m RFAm CSH MSO RSO RSS R1 M1 MS1 G22 KEEP1 CNO CAO AG1 GR1 RFR1 T0R BK0 PRM0 MD0 TK0 M0 DISJB BLKB SRCB' DSTB' KM1 OAM SHNX FKS y dX sX RNGX LBLX mX FRX fcX raX c0 c1 c2 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 BKY MDLY TKY ERRY ERNG SRX CNIX CAIX CNOX CAOX OPX junkX ORX HPX LRX AEFX ERRX MIX RTX STX SZX IDSX SCX CFX DFRX SOX TOTX PBX FPX KPX FRMY BY1 BY2 BY3 BY4 BY5 BY6 BY7 BY8 BY9 BY10 ZOY EVR LNR AIR LAIR LNAI LFR0 AOR DVE RMX CIBd HBC SZs SZd SLAM DLAM RGs RGd AMS AMD CSL' CDL' NFR SLF DLF CLX SLA DLA S2F S2B S2S S2L HCFA KMMX SVX KMX KSHX KSLX KDLX SHXS SHXD CSSX CSDX SLCX DLX0 WRSX WRDX MSX MDX CF8X C16X CAI4 CAO4 TOC RSSX RDSX RAIX RAOX RTOX RFAX RSLX RDLX NLC). }
      (* ---- the exit's walk (zlib 1.4: one exit): *sourceLen -= len + avail_in, *destLen -= left + avail_out ---- *)
      unfold ZcU2LoopA3.u2R.
      destruct (@ZcU2ExitA.u2_exit (OP.mkFP FRX fcX) RNGX mX
                  (mkR raX (zw FA) gp tp c0 c1 c2 (zw SP) (zw FA) (zw (u2_err y)) e1 e2 e3 e4 e5 e6 e7 (zw F)
                       (zw dlc) (zw slc) (zw (u2_left y)) (zw ZcU2LoopA1.U2MAXZ) (zw (F + 32))
                       (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (u2_len y)) c3 c4 c5 c6)
                  (F + 32) FA slc dlc (u2_left y) (u2_err y mod 2 ^ 64) (u2_len y) (u2_avail_in y) (zlength inb)
                  (u2_avail_out y) dlen
                  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (eq_sym (zw_mod (u2_err y)))
                  ltac:(clear - FB; lia) ltac:(clear - FB AHi; lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)
                  ltac:(clear - HHI Fa1 LOSP'; unfold HIGHMEM_LO in *; lia) ltac:(clear - Fa1 SPT Ly3; lia)
                  SLCI SLC47 S8 DLCI DLC47 D8 LFR0 EVR LNR AIR ltac:(clear - ZIN INL; lia) AOR ltac:(clear - DL; lia)
                  LAIR ltac:(clear - AP6; lia) ltac:(clear - SLF; lia) ltac:(clear - SLA ATL LOSP' Fa1; lia)
                  SLAM CSSX CAI4 SLCX CAO4 CF8X CSDX C16X DLX0 MSX MDX RSSX RAIX RAOX RFAX RSLX RDSX RDLX)
        as (RW & MW & MSW & W1 & W10 & W21 & W27 & KEEPW & CSW & CDW & AGW & GRW).
      rewrite !BK.mkst_MS in MSW. apply (ZcU2LoopA3.implMDA_pre _ _ _ _ _ _ MSW).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGX _ _ MSW)
                    ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFRW.
      cbn [ms_regs MS] in RFRW.
      rewrite (ZcU2LoopA3.rfull_getr_eqU RW (zw ZcU2LoopA2.pcz_u2ier) (zw FA) gp tp c0 c1 c2 (zw SP) (zw FA) (zw (F + 32))
                 (OP.getr RW 11) (OP.getr RW 12) e3 e4 e5 e6 e7 (zw F) (zw dlc) (zw slc)
                 (zw (u2_left y)) (zw (u2_err y mod 2 ^ 64)) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB)
                 (zw (u2_len y + u2_avail_in y)) c3 c4 c5 c6 RFRW
                 W1 (KEEPW 2%bv eq_refl) (KEEPW 3%bv eq_refl) (KEEPW 4%bv eq_refl) (KEEPW 5%bv eq_refl)
                 (KEEPW 6%bv eq_refl) (KEEPW 7%bv eq_refl) (KEEPW 8%bv eq_refl) (KEEPW 9%bv eq_refl) W10 eq_refl eq_refl
                 (KEEPW 13%bv eq_refl) (KEEPW 14%bv eq_refl) (KEEPW 15%bv eq_refl) (KEEPW 16%bv eq_refl)
                 (KEEPW 17%bv eq_refl) (KEEPW 18%bv eq_refl) (KEEPW 19%bv eq_refl) (KEEPW 20%bv eq_refl)
                 (KEEPW 21%bv eq_refl) W21 (KEEPW 23%bv eq_refl) (KEEPW 24%bv eq_refl) (KEEPW 25%bv eq_refl)
                 (KEEPW 26%bv eq_refl) W27 (KEEPW 28%bv eq_refl) (KEEPW 29%bv eq_refl) (KEEPW 30%bv eq_refl)
                 (KEEPW 31%bv eq_refl)).
      rewrite DVE in CDW.
      exact (GEN MW (OP.getr RW 11) (OP.getr RW 12) CSW CDW AGW GRW).
  Qed.

  Theorem uncompress2z_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2WrapA.uncompress2z_stmtA AI RESV INF_IMG.
  Proof using AMEMSET CARI CARINIT FFA FREL HFAKE HFKB HSM2 IMG_FACTS IMG_FRAME IMG_TREES INF INFEND INFINIT STUCK TOTI U2DT UIINF UIINIT.
    unfold ZcU2WrapA.uncompress2z_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src slc dlen inb junk PRE IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0
      CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47
      SLS SLD DLCC SLCC SMF0 UCHW.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    destruct DLCC as (DSZ0 & DAM0 & DRNG & DRDS). destruct SLCC as (SSZ0 & SAM0 & SRNG & SRDS).
    change ZcC2WrapA.ZC_STACK_Z with 65472 in LOSP, SZ, SW.
    (* the state's ZALLOC trace (zlib 1.4: inflateInit2_'s ra, then the stop): UNZ_MALLOCS' row *)
    assert (MAL1 : In [AB.AMALLOC_PC; ZcHkStmtIA.IIZ_MRA] (AB.al_U L)).
    { unfold ZcStmtA.UNZ_MALLOCS in MAL. exact (Forall_inv MAL). }
    pose proof (HFAKE _ _ _ _ _ AH) as (DAF & DA8 & DAB).
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
    (* ---- the whole run, at the empty table ---- *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm_frees dlen inb (zlength inb) (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (aR & gR & E & HF).
    apply (ZcLiftA.zliftD_tblA (amallocD RESV) afreeD req_zc G0
             (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d aR gR RNG s _ _ E HF).
    match goal with |- implMDA _ _ _ ?Q _ => set (QT := Q) end.
    (* the source and the dest lie in blocks, below ATOP (u2_to_iinit's argument checks take them below 2^47) *)
    assert (SRCT : src + zlength inb <= ATOP).
    { pose proof HBS as (b & Hb & B1 & B2). destruct b as [[p A] n].
      assert (IB : In (to_ablock (p, A, n)) (map to_ablock (LB ++ LBL) ++ FK))
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH IB) as (_ & _ & BB).
      unfold to_ablock in BB. cbn [AB.ab_addr AB.ab_size fst snd] in BB. cbn in B1, B2. clear - BB B1 B2. lia. }
    assert (DSTT : dst + dlen <= ATOP).
    { destruct HBD as [(b & Hb & B1 & B2)|(c & A & k & Hk & B1 & B2)].
      - destruct b as [[p A] n].
        assert (IB : In (to_ablock (p, A, n)) (map to_ablock (LB ++ LBL) ++ FK))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH IB) as (_ & _ & BB).
        unfold to_ablock in BB. cbn [AB.ab_addr AB.ab_size fst snd] in BB. cbn in B1, B2. clear - BB B1 B2. lia.
      - assert (IB : In (AB.mkABlock (AB.ABFake c) A k) (map to_ablock (LB ++ LBL) ++ FK))
          by (apply in_or_app; right; exact Hk).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH IB) as (_ & _ & BB).
        cbn [AB.ab_addr AB.ab_size] in BB. clear - BB B1 B2. lia. }
    pose proof (@ATOP_hi rc) as AHi0.
    (* ---- the prologue, to inflateInit_'s entry ---- *)
    eapply ZcLiftA.implMDA_evtF.
    { exact (ZcU2TopA1.u2_to_iinit AI HSM2 AMEMSET FFA L RNG (psa_m s) _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc (zlength inb) dlen AH SMF MI RT STK ATL HHI
               LOSP SPT SP16 SZ TP RLO RIM RFK
               ltac:(clear - SRC0 SRCT ZIN AHi0; lia) ltac:(clear - DST0 DSTT DL AHi0; lia) DAF
               DLC D8 DLCI DLC47 DL DSZ0 DAM0 DRNG DRDS
               ltac:(intros x Hx; exact (ZcMainKitA.aclient_addr_mono _ _ _ _ x (ZcMainKitA.lbk_sub LB LBL FK) (CDLC x Hx)))
               SLC S8 SLCI SLC47 ltac:(clear - ZIN INL; lia) SSZ0 SAM0 SRNG SRDS
               ltac:(intros x Hx; exact (ZcMainKitA.aclient_addr_mono _ _ _ _ x (ZcMainKitA.lbk_sub LB LBL FK) (CSLC x Hx)))
               ltac:(clear - AP6; lia)). }
    intros ms1 POST1.
    destruct POST1 as (F & R & M & ja & jb & -> & RFR & K1 & K2 & K10 & K11 & K12 & K8 & K9 & K18 & K19 & K20 & K21 & K22
                       & K23 & K24 & K25 & K26 & K27 & K3 & K4 & HA1 & F0 & F64 & ABK & FIN1 & FIN2 & SV & CF8 & C16 & C24
                       & C48 & ZS & SZS & FLW & SWF & FMP & CDL & MI1 & RT1 & SZ1 & AGM & FKK & G1).
    set (SP := bv_unsigned sp) in *. set (FA := ZcKitA.fz_of SP) in *.
    pose proof (ZcKitA.fz_of_bounds SP) as (Fa1 & Fa2). fold FA in Fa1, Fa2. unfold ZcKitA.ZC_SAVE in Fa1.
    pose proof LOSP as LOSP'.
    assert (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                              ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M).
    { intros x Hx. cbn [in_franges] in Hx. apply AGM; [clear - Hx; lia| intros Y; apply Hx; right; exact Y]. }
    let v := eval vm_compute in AddrAU.img_hi in assert (Eih : AddrAU.img_hi = v) by reflexivity.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi. unfold AB.AIMG_HI in AF1.
    (* the image cells inflateInit_ reads, across the prologue *)
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAU.img_hi -> disj_franges ((FA - 4096, SP - FA + 4096)
                     :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      clear - Hx Hin HA0 HAn Eih AF1 AF2 DAF DLCI Fa1 LOSP' ATL ALo AHi HHI SPT Ly3.
      unfold amem_rng, shadow_of, SHB, AF.FAKESZ, HIGHMEM_LO in *.
      rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
      (Z.div_mod_to_equations; lia). }
    (* the register file at inflateInit_'s entry, in mkR form *)
    destruct RFR as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                     & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & ->).
    assert (E1 : x1 = zw ZcU2EntA3.pcz_u2ii_ret) by exact K1. assert (E2 : x2 = zw FA) by exact K2.
    assert (E10 : x10 = zw (F + 32)) by exact K10. assert (E11 : x11 = zw AddrAU.d_uncompr____str) by exact K11.
    assert (E12 : x12 = zw 112) by exact K12.
    assert (E8 : x8 = zw SP) by exact K8. assert (E9 : x9 = zw FA) by exact K9.
    (* BOTH (b3): x19 = destLen's cell, x21 = left (the template: x19 = left, x21 = sourceLen's shadow address) *)
    assert (E18 : x18 = zw F) by exact K18. assert (E19 : x19 = zw dlc) by exact K19.
    assert (E20 : x20 = zw slc) by exact K20.
    assert (E21 : x21 = zw dlen) by exact K21.
    assert (E22 : x22 = zw src) by exact K22.
    assert (E23 : x23 = zw (F + 32)) by exact K23. assert (E24 : x24 = zw (ZcC2EntA2.zfsh F)) by exact K24.
    assert (E25 : x25 = zw F) by exact K25. assert (E26 : x26 = zw SHB) by exact K26.
    assert (E27 : x27 = zw (zlength inb)) by exact K27.
    assert (E3 : x3 = gp) by exact K3. assert (E4 : x4 = tp) by exact K4.
    clear K1 K2 K10 K11 K12 K8 K9 K18 K19 K20 K21 K22 K23 K24 K25 K26 K27 K3 K4.
    subst x1 x2 x3 x4 x8 x9 x10 x11 x12 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    (* ---- what inflateInit__zcA takes, at M ---- *)
    assert (RWM : forall A cs, rw_cells psegs m A cs -> 0 <= A -> A + Z.of_nat (Lib.Cells.cells_size cs) <= AddrAU.img_hi ->
                    rw_cells psegs M A cs).
    { intros A cs H HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegs _ m M); [exact H| exact AGM'|].
      intros x Hx. apply (IMGK A (Z.of_nat (Lib.Cells.cells_size cs)) HA0 HAn). clear - Hx. lia. }
    assert (EPB : PAEF_BLOCK + 24 <= AddrAU.img_hi /\ PAEF_EXT + 4096 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
      by (vm_compute; repeat split; discriminate).
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT M (sd_blocks d [])).
    { destruct AEF as (A1 & A2 & A3 & (rest & Hr & A4)).
      assert (B1 := RWM _ _ A1 ltac:(clear - EPB Hr; lia) ltac:(cbn; clear - EPB Hr; lia)). assert (B2 := RWM _ _ A2 ltac:(clear - EPB Hr; lia) ltac:(cbn; clear - EPB Hr; lia)).
      assert (B3 := RWM _ _ A3 ltac:(clear - EPB Hr; lia) ltac:(cbn; clear - EPB Hr; lia)). assert (B4 := RWM _ _ A4 ltac:(clear - EPB Hr; lia)
        ltac:(first [ (clear - EPB Hr; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                    | (cbn; clear - EPB Hr; lia) ])).   (*                the cell size by change (as          's C2 MainA) *)
      destruct d. exact (conj B1 (conj B2 (conj B3 (ex_intro _ rest (conj Hr B4))))). }
    assert (ERR1 : exists errv, rw_cells psegs M RERRNO_A [C4 errv]).
    { destruct ERR as (errv & HE). exists errv. apply RWM; [exact HE | vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    assert (EVP : 0 <= ZcStmtA.ZC_VER_U /\ ZcStmtA.ZC_VER_U + 1 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
    assert (VB1 : bytes_at psegs M ZcStmtA.ZC_VER_U [Z_to_bv 8 49]).
    { eapply (ShadowKitA.bytes_at_agree psegs _ m M); [exact VB| exact AGM'|]. intros i Hi. cbn in Hi.
      apply (IMGK ZcStmtA.ZC_VER_U 1); clear - EVP Hi; lia. }
    assert (VS1 : exists vk, u8ro psegs M (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk]
                             /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256).
    { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
      eapply (ShadowKitA.bytes_at_agree psegs _ m M); [exact HU| exact AGM'|]. intros i Hi. cbn in Hi.
      replace i with 0%nat by (clear - Hi; lia). rewrite Z.add_0_r. intros Hin. cbn [in_franges app FrameA.fake_out] in Hin.
      pose proof DAM0 as DA.
      clear - Hin DA DAF EVP Eih Fa1 Fa2 LOSP' ATL ALo AHi HHI AF1 AF2 SPT Ly3.
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *.
      rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
      (Z.div_mod_to_equations; lia). }
    (* the stack below inflateInit_'s sp: mapped, and its 8 KiB shadow zero *)
    assert (STK1 : stk psegs M lo FA)
      by (apply (ZcC2TopA0.stk_growZ m M lo SP FA STK G1); clear - HHI Fa1 Eih; unfold HIGHMEM_LO in HHI; lia).
    assert (SZD : stk_shz0 psegs M FA 8192).
    { unfold stk_shz0 in SZ, SZ1 |- *.
      assert (S0 : shz0 psegs m (FA - 8192) 4096).
      { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | reflexivity | lia];
          clear - Fa1 Fa2 LOSP' SP16 ATL ALo; Z.div_mod_to_equations; lia. }
      assert (S0' : shz0 psegs M (FA - 8192) 4096).
      { eapply (ShadowE1.shz0_agree psegs _ m M); [exact AGM' | | exact S0].
        assert (EN : Z.of_nat (nshz (FA - 8192) 4096) = 512).
        { (*                the frame facts alone first (was 2.5 s u) *)
          first [ (clear - Fa1 Fa2 SP16; unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                   Z.div_mod_to_equations; lia)
                | (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia) ]. }
        pose proof DAM0 as DA.
        intros x Hx Hin. rewrite EN in Hx. cbn [in_franges app FrameA.fake_out] in Hin.
        rewrite !ShadowSym.shadow_of_div in Hx, Hin. change (2 ^ 3) with 8 in Hx, Hin.
        clear - Hx Hin DA DAF Fa1 Fa2 LOSP ATL HHI AF2 AF1 ALo AHi SPT Ly3.
        unfold amem_rng, shadow_of, SHB, AF.FAKESZ, HIGHMEM_LO, ZcStmtA.ZC_STACK_A in *.
        rewrite ?Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        (Z.div_mod_to_equations; lia). }
      replace 8192 with (4096 + 4096) by lia.
      apply (ShadowKitA.shz0_app psegs M (FA - 8192) 4096 4096); [clear - Fa1 LOSP HHI; unfold HIGHMEM_LO, ZcStmtA.ZC_STACK_A in *; lia | clear; lia | clear; lia
        | clear - Fa2; Z.div_mod_to_equations; lia | clear - Fa2; Z.div_mod_to_equations; lia
        | clear - Fa1 SPT Ly3; lia | exact S0' |].
      replace (FA - 8192 + 4096) with (FA - 4096) by lia. exact SZ1. }
    (* the heap in inflateInit__zcA's list shape: the caller's blocks as LB, no library list, the frame in FK *)
    assert (HAP : AHEAPa L RNG (psa_m s) (map to_ablock ((LB ++ LBL) ++ []) ++ (FKBo 2 F :: FK)) M).
    { eapply (AM.AI_perm AI); [| exact HA1]. rewrite app_nil_r. apply Permutation_middle. }
    (* zlib 1.4: inflateInit_'s state ZALLOC trace stops at once (MAL1); the caller's ra and s0 enter the window
       grant's trace only (H_UCH below) *)
    pose proof (bv_unsigned_in_range 64 ra) as RAR. pose proof (bv_unsigned_in_range 64 s0) as S0R.
    unfold bv_modulus in RAR, S0R. cbn [Z.of_N] in RAR, S0R.
    (* ---- inflateInit_(F + 32, uncompr.c's version, 112) ---- *)
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'.
    assert (UFA : bv_unsigned (zw FA) = FA) by (apply u_zw_small; clear - Fa1 LOSP' HHI' SPT Ly3; lia).
    assert (USP : bv_unsigned (zw SP) = SP) by (apply u_zw_small; clear - LOSP' HHI' SPT Ly3; lia).
    assert (SDB : d_blocks (sd_blocks d []) = [] /\ d_sched32 (sd_blocks d []) = d_sched32 d
                  /\ d_alloc_n (sd_blocks d []) = d_alloc_n d /\ d_cfg (sd_blocks d []) = d_cfg d)
      by (destruct d; repeat split).
    destruct SDB as (SB1 & SB2 & SB3 & SB4).
    pose proof RFK as (RF1 & RF2 & RF3).
    assert (RPV : rng RNG (F + 32) A_i2wStmt.ZSTRM_SIZE_A).
    { apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia. }
    assert (RSV : rng RNG (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))).
    { apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
        unfold nshz, shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    pose proof (INFINIT L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) ZcU2LoopA3.HA0A M
                  (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp x5 x6 x7 (zw SP) (zw FA) x13 x14 x15 x16 x17
                  (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32))
                  (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) x28 x29 x30 x31 FR fc lo (F + 32)
                  AddrAU.d_uncompr____str (zw src) ja jb) as H1.
    rewrite UFA, SB1, SB2, SB3, SB4 in H1.
    specialize (H1 HAP ARS HCI I AEF1 DS32 DAN
                   ltac:(clear - DAT; unfold ZcStmtA.ZC_TICKS_A in *; lia) DCF
                   (ids_ok_nil _) MI1 RT1 ERR1 STK1 ATL HHI
                   ltac:(clear - Fa1 LOSP'; unfold ZcHkStmtIA.IIZ_LO_A, A_d2wStmt.D2W_LO_A,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia)
                   ltac:(clear - Fa1 SPT; lia)
                   ltac:(clear - Fa2; Z.div_mod_to_equations; lia)
                   ltac:(unfold ZcHkStmtIA.IIZ_STACK_A, A_d2wStmt.D2W_STACK_A; exact SZD) TP
                   ltac:(vm_compute; reflexivity) FRM MAL0 MAL1
                   ltac:(clear; lia) VB1 VS1 ZS
                   ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(clear - F0; lia) SZS
                   ltac:(clear - DAF FIN1 FIN2; unfold amem_rng, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ, SHB, HIGHMEM_LO in *;
                         lia)
                   ltac:(clear - FIN1 AF1; lia)
                   ltac:(clear - FIN2 AF2 ATL; unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia)
                   ltac:(exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                         cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; unfold A_i2wStmt.ZSTRM_SIZE_A;
                         clear - F0; lia)
                   (* r1 (ZcHkStmtIA r3 (c)): inflateReset's memset window (F + 72, 16) inside the frame [F, F + 256) *)
                   ltac:(split; [clear - DAF FIN1 FIN2; unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in *; lia|];
                         split; [clear; lia|]; exists F, (F + 256);
                         split; [exact F64|]; split; [clear - F64; Z.div_mod_to_equations; lia|];
                         split; [clear; lia|]; split; [clear; lia|];
                         unfold ShadowWrA.shw in *; replace (F + 256 - F) with 256 by (clear; lia); exact SWF)
                   ltac:(unfold CalleeF6a.win_shad_rng;
                         apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
                         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                         rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)
                   RLO RLS RIM RIS RPV RSV).
    match type of H1 with implMDA _ _ _ ?Q _ => set (Q1 := Q) in H1 end.
    apply (ZcU2ModelA.u2_init_splitA (amallocD RESV) afreeD dlen inb (zlength inb) (sd_blocks d []) RNG s Q1 QT _ H1).
    intros a1 g1 d1 s1' RNG1 ms2 EI POST2 Et Es Ec.
    rewrite ?SB3 in EI, Et. rewrite ?SB2 in EI, Es. rewrite ?SB4 in EI, Ec.
    destruct a1 as [[ist|] r].
    2: { (* ---- inflateInit_ refused: the early return (+0x210 .. +0x214), the release and the epilogue ---- *)
      pose proof DAM0 as DAM.
      clear - POST2 UFA SB3 AH DAF DA8 FIN1 FIN2 F0 F64 ABK HA1 AF1 AF2 ALo AHi Ly3 Fa1 Fa2 AGM' FKK SZ SZ1 STK G1 SV
        FLW SWF FMP CDL DLC D8 DSTC DL CDST CDLC DSTI DLCI DST47 DLC47 AP2 AP6 SLC S8 SLC0 CSLC SLCI SLC47 INL
        LOSP' HHI' ATL SPT SP16 RA2 RLO RLS RF1 RF2 FFA FREL DAM.
      exact (u2z_refA L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src slc dlen inb junk AH STK ATL SPT SP16 SZ RA2 RLO RLS INL DSTC DL DLC D8 SLC S8 SLC0 CDST CDLC CSLC AP2 AP6 DSTI DLCI SLCI DST47 DLC47 SLC47 DAF DA8 F M jb HA1 F0 F64 ABK FIN1 FIN2 SV FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 LOSP' AGM' Ly3 AF1 AF2 HHI' UFA SB3 RF1 RF2 r d1 s1' RNG1 ms2 POST2 DAM). }
    (* ---- inflateInit_ succeeded: the stream at m' ---- *)
    unfold Q1, ZcHkStmtIA.iiz_postA in POST2. cbv beta iota zeta in POST2.
    (* release path: the post's first conjunct is fpk (FPLk); the success branch adds fp_le (FPL), used below *)
    destruct POST2 as (FPLk & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                       & fc' & m' & nb & NL & -> & FRM' & ED1 & TK1 & IDB & NDB & LBR1 & HP2 & SO2 & AEF2 & MI2 & RT2
                       & ERR2 & ST2 & SZ2 & KP2 & WR2 & RCB & FPL & RC0 & PNB & SREP & HD0 & CAR0).
    clear FPLk.
    rewrite UFA in ST2, SZ2, KP2. rewrite SB3 in TK1.
    rewrite !app_nil_r in HP2, SREP, ED1.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_init_run _ _ _ _ _ _ EI) as (JS & WIN & TKI & _).
    pose proof (CARINIT _ _ _ _ _ _ _ _ EI) as CR0. pose proof (UIINIT _ _ _ _ _ _ _ _ EI) as UI0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2MainU.u2_init_tot _ _ _ _ _ _ EI) as TOT0.
    (* zlib 1.4 (ZcHkStmtIA r5): the stream inflateInit_ hands back is the model's (data_type 0); the dt step below
       runs at dt 0, which is that stream *)
    assert (EZ1 : InflateIeqApi.zs_with_dt (zr_strm r) 0 = zr_strm r)
      by (rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2MainU.u2_init_dt _ _ _ _ _ _ EI); destruct (zr_strm r); reflexivity).
    rewrite <- EZ1 in SREP.
    pose proof (ZcU2LoopA3.srep_zrngA _ _ _ _ _ _ _ _ _ SREP) as (ZR1 & ZR2 & ZR3 & _).
    assert (ZR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.zrng (zr_strm r)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.zrng. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2MainU.u2_init_dt _ _ _ _ _ _ EI).
      split; [exact ZR1|]. split; [exact ZR2|]. split; [exact ZR3| clear; lia]. }
    apply (ZcU2ModelA.zliftD_u2_dtA (amallocD RESV) afreeD U2DT CARI UIINF _ _ _ ist r 0 _ _ _ _ _
             (ex_intro _ _ (ex_intro _ _ EI)) JS CR0 UI0 WIN RC0 TOT0 ZR ltac:(clear; lia) INBB INL eq_refl DL).
    clear ZR1 ZR2 ZR3 ZR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2. cbv beta iota.
    change (zr_strm (ZcU2DtU.zr_dt r 0)) with (InflateIeqApi.zs_with_dt (zr_strm r) 0).
    (* ---- next_out = the output, avail_out = 0, s10 = max (+0x210 .. +0x33c) ---- *)
    rewrite RC0. change (wz Z_OK) with (zw 0).
    replace (ret_pc (zw ZcU2EntA3.pcz_u2ii_ret)) with (zw ZcU2LoopA1.pcz_u2ii_r)
      by (apply bv_eq; vm_compute; reflexivity).
    assert (EPB2 : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi /\ 0 <= PAEF_BLOCK
                   /\ 0 <= RERRNO_A) by (vm_compute; repeat split; discriminate).
    assert (FB : AddrAU.img_hi <= F /\ F + 256 <= ATOP) by (clear - FIN1 FIN2 AF1 AF2; unfold AF.FAKESZ in *; lia).
    assert (FAF : F + 256 <= FA) by (clear - FB Fa1 LOSP' ATL; unfold ZcKitA.ZC_SAVE in *; lia).
    assert (FRC : forall a, F <= a < F + 256 ->
                    AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a).
    { intros y Hy. right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
      cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hy. lia. }
    (* zlib 1.4: the output is the caller's dest with the dlen *destLen (also 0); dest read back from FA + 24 *)
    assert (C24m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs m' (FA + 24) 8 dst).
    { apply (ZcC2TopA1.cell_keep_pw M m'); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; lia| | exact C24].
      intros x Hx. rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _)).
      - left. clear - Hx Fa1 SPT Ly3. lia.
      - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx FAF EPB2 FB. lia. }
    assert (RFAm : rng RNG1 (FA + 24) 8).
    { apply (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL). apply (rng_sub _ _ _ _ _ RLO); clear - Fa1 LOSP' SPT; lia. }
    assert (CSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs m' ((F + 32 + 24) / 2 ^ 3 + 2147450880) 1 0).
    { assert (C0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs M (shadow_of (F + 32 + 24)) 1 0)
        by exact (ShadowE1.shz0_cell psegs M (F + 32) 112 (F + 32 + 24) ltac:(clear - F0; lia) ltac:(clear; lia)
                    ltac:(clear - FB AHi; lia) SZS ltac:(clear; lia)).
      rewrite ShadowSym.shadow_of_div in C0.
      apply (ZcC2TopA1.cell_keep_pw M m'); [clear - F0 FB; Z.div_mod_to_equations; lia
        | clear - F0 FB AHi; Z.div_mod_to_equations; lia| | exact C0].
      intros x Hx. rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _)).
      - right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply AM.shad_unshad].
        right. right. exists 2, F, (AF.fk_fsize 2). split; [apply in_or_app; right; left; reflexivity|].
        rewrite ZcC2TopA1.fk_fsize2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
        cbn in Hx. clear - Hx F64 F0. Z.div_mod_to_equations. lia.
      - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. cbn in Hx.
        pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
        clear - Hx DAF' FIN1 FIN2 EPB2 F0. Z.div_mod_to_equations. lia. }
    assert (MSO : forall x : word, F + 32 + 24 <= bv_unsigned x < F + 32 + 36 -> m' x <> None).
    { intros x Hx. apply (ZdDeflRepA.mapped_of_wr_atA m' (F + 32) 112 WR2 ltac:(right; clear - FB; lia)).
      unfold A_i2wStmt.ZSTRM_SIZE_A. clear - Hx. lia. }
    assert (RSO : rng RNG1 (F + 32 + 24) 12).
    { apply (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL). apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2;
        unfold AF.FAKESZ in *; lia. }
    assert (RSS : rng RNG1 ((F + 32 + 24) / 2 ^ 3 + 2147450880) 1).
    { apply (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL). apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    destruct (@ZcU2LoopA1.u2_setup (OP.mkFP FR' fc') RNG1 m'
                (mkR (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (zw 0) a1' a2' a3' a4' a5' a6'
                     a7' (zw F) (zw dlc) (zw slc) (zw dlen) (zw src) (zw (F + 32))
                     (zw (ZcC2EntA2.zfsh F)) (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6')
                (F + 32) dst FA dlen eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(clear - FB; lia)
                ltac:(clear - FB AHi; lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)
                ltac:(clear - DST0 DSTT DL AHi0; lia) ltac:(clear - FAF FB; lia) ltac:(clear - Fa1 SPT Ly3; lia)
                ltac:(clear - DL; lia) ltac:(left; clear - FAF; lia)
                CSH C24m MSO RSO RSS RFAm)
      as (R1 & M1 & MS1 & G22 & KEEP1 & CNO & CAO & AG1 & GR1).
    rewrite !BK.mkst_MS in MS1. apply (ZcU2LoopA3.implMDA_pre _ _ _ _ _ _ MS1).
    pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG1 _ _ MS1)
                  ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR1.
    cbn [ms_regs MS] in RFR1.
    (* ---- the loop (inflate at each pass), from x0 at M1 ---- *)
    set (z1 := InflateIeqApi.zs_with_dt (zr_strm r) 0) in *.
    rewrite (ZcU2LoopA3.rfull_getr_eqU R1 (zw ZcU2EntA3.pcz_u2ii_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA)
               (OP.getr R1 10) (OP.getr R1 11) a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw slc)
               (zw dlen) (zw ZcU2LoopA1.U2MAXZ) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F))
               (zw F) (zw SHB) (zw (zlength inb)) t3' t4' t5' t6' RFR1
               (KEEP1 1%bv eq_refl) (KEEP1 2%bv eq_refl) (KEEP1 3%bv eq_refl) (KEEP1 4%bv eq_refl) (KEEP1 5%bv eq_refl)
               (KEEP1 6%bv eq_refl) (KEEP1 7%bv eq_refl) (KEEP1 8%bv eq_refl) (KEEP1 9%bv eq_refl) eq_refl eq_refl
               (KEEP1 12%bv eq_refl) (KEEP1 13%bv eq_refl) (KEEP1 14%bv eq_refl) (KEEP1 15%bv eq_refl)
               (KEEP1 16%bv eq_refl) (KEEP1 17%bv eq_refl) (KEEP1 18%bv eq_refl) (KEEP1 19%bv eq_refl)
               (KEEP1 20%bv eq_refl) (KEEP1 21%bv eq_refl) G22 (KEEP1 23%bv eq_refl)
               (KEEP1 24%bv eq_refl) (KEEP1 25%bv eq_refl) (KEEP1 26%bv eq_refl) (KEEP1 27%bv eq_refl)
               (KEEP1 28%bv eq_refl) (KEEP1 29%bv eq_refl) (KEEP1 30%bv eq_refl) (KEEP1 31%bv eq_refl)).
    assert (T0R : 0 <= d_alloc_n d /\ d_alloc_n d + 5 < 2 ^ 31)
      by (clear - DAN DAT; unfold ZcStmtA.ZC_TICKS_A in *; lia).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.u2_init inb dlen (d_alloc_n d) (is_self_blk ist) DL T0R ist z1 JS CR0 UI0 WIN) as X0.
    cbv zeta in X0. destruct X0 as (BK0 & PRM0 & MD0 & TK0 & M0).
    (* the caller's blocks: above the image, below ATOP, apart from uncompress2's fake frame *)
    assert (DISJB : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) ->
                      AB.ab_addr b + AB.ab_size b <= F \/ F + 256 <= AB.ab_addr b).
    { intros b Hb.
      pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HA1) as ND. apply NoDup_cons_iff in ND as [NIN _].
      assert (NE : b <> FKBo 2 F) by (intros ->; exact (NIN Hb)).
      destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ b (FKBo 2 F) HA1 (or_intror Hb) (or_introl eq_refl) NE) as [D|D];
        cbn [AB.ab_addr AB.ab_size] in D; change (AF.fk_fsize 2) with 256 in D; clear - D; lia. }
    assert (BLKB : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) ->
                     AddrAU.img_hi <= AB.ab_addr b /\ AB.ab_addr b + AB.ab_size b <= ATOP).
    { intros b Hb. pose proof (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb) as (B1 & _ & B2).
      unfold AB.AIMG_HI in B1. split; [exact B1| exact B2]. }
    assert (SRCB' : (src + zlength inb <= F \/ F + 256 <= src - 4) /\ src + zlength inb <= ATOP).
    { pose proof HBS as (b & Hb & B1 & B2). destruct b as [[p A] n].
      assert (IB : In (to_ablock (p, A, n)) (map to_ablock (LB ++ LBL) ++ FK))
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
      pose proof (DISJB _ IB) as D. pose proof (BLKB _ IB) as (_ & BB).
      unfold to_ablock in D, BB. cbn [AB.ab_addr AB.ab_size fst snd] in D, BB. cbn in B1, B2.
      clear - D BB B1 B2. lia. }
    assert (DSTB' : (dst + dlen <= F \/ F + 256 <= dst) /\ dst + dlen <= ATOP).
    { destruct HBD as [(b & Hb & B1 & B2)|(c & A & k & Hk & B1 & B2)].
      - destruct b as [[p A] n].
        assert (IB : In (to_ablock (p, A, n)) (map to_ablock (LB ++ LBL) ++ FK))
          by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb).
        pose proof (DISJB _ IB) as D. pose proof (BLKB _ IB) as (_ & BB).
        unfold to_ablock in D, BB. cbn [AB.ab_addr AB.ab_size fst snd] in D, BB. cbn in B1, B2. clear - D BB B1 B2. lia.
      - assert (IB : In (AB.mkABlock (AB.ABFake c) A k) (map to_ablock (LB ++ LBL) ++ FK))
          by (apply in_or_app; right; exact Hk).
        pose proof (DISJB _ IB) as D. pose proof (BLKB _ IB) as (_ & BB).
        cbn [AB.ab_addr AB.ab_size] in D, BB. clear - D BB B1 B2. lia. }
    (* what M1 keeps of the caller's m: every client byte off *destLen, inflateInit_'s writes and the cursors *)
    assert (KM1 : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) ->
                    ~ (dlc <= bv_unsigned x < dlc + 8) -> ~ ZcHkStmtIA.iizX (F + 32) (bv_unsigned x) ->
                    ~ in_franges [(F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x).
    { intros x HC N1 N2 N3. rewrite (AG1 x N3).
      assert (HC2 : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                      (bv_unsigned x)).
      { eapply ZcMainKitA.aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA _ ltac:(clear - Fa1; lia) HC)].
        intros b Hb. rewrite ?app_nil_r. apply in_app_or in Hb. apply in_or_app.
        destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
      rewrite <- (zw_u x). transitivity (M (zw (bv_unsigned x))).
      - exact (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HC2 N2)).
      - exact (ZcC2KeepA.c2_keep_tK AI L RNG (psa_m s) _ m M SP FA lo dlc (bv_unsigned x) 65472 AH DAF AGM' FKK SZ
                 ltac:(clear; lia) SZ1 ATL LOSP' ltac:(clear - SPT Ly3; lia) ltac:(clear - Fa1; lia) Fa2 (OP.u64_range x)
                 HC N1). }
    (* the output range is application memory; a shadow address is none of the loop's own writes *)
    assert (OAM : amem_rng dst dlen /\ AddrAU.img_hi <= dst).
    { pose proof (SLD dst (Z.max 1 dlen) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)) as (_ & (DAD & _) & _).
      split; [clear - DAD DL; unfold amem_rng in *; lia| exact DSTI]. }
    assert (SHNX : forall a, 2147450880 <= a < 17594333495296 ->
                     ~ ((F + 32 <= a < F + 32 + 112) \/ (dst <= a < dst + dlen) \/ ZcHkStmtIA.zcXA a)
                     /\ ~ ZcHkStmtIA.iizX (F + 32) a /\ ~ in_franges [(F + 32 + 24, 12)] a).
    { intros a Ha. pose proof DAF as DAF'. pose proof OAM as (OA & OI).
      unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', OA.
      unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. cbn [in_franges].
      clear - Ha DAF' OA FIN1 FIN2 EPB2. unfold AF.FAKESZ in *. split; [lia| split; lia]. }
    (* the fake frame's shadow, from M to any memory keeping M1's client bytes *)
    assert (FKS : forall (mc : mem) x,
                    (forall a, 0 <= a < 2 ^ 64 ->
                       AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA a ->
                       ~ ((F + 32 <= a < F + 32 + 112) \/ (dst <= a < dst + dlen) \/ ZcHkStmtIA.zcXA a) ->
                       mc (Mem.wa a) = M1 (Mem.wa a)
                       /\ (wview psegs M1 (Mem.wa a) <> None -> wview psegs mc (Mem.wa a) <> None)) ->
                    ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 ->
                    mc x = M x /\ (wview psegs M x <> None -> wview psegs mc x <> None)).
    { intros mc x KP Hx.
      assert (XB : 2147450880 <= bv_unsigned x < 17594333495296
                   /\ F <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < F + 256).
      { unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
        change (2 ^ 3) with 8 in Hx. pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'.
        clear - Hx F64 F0 DAF' FIN1 FIN2 AF1. unfold AF.FAKESZ in *. Z.div_mod_to_equations. lia. }
      assert (CL : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA (bv_unsigned x)).
      { right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
        split; [| symmetry; apply AM.shad_unshad].
        right. right. exists 2, F, (AF.fk_fsize 2). split; [apply in_or_app; right; left; reflexivity|].
        rewrite ZcC2TopA1.fk_fsize2. clear - XB. lia. }
      destruct (SHNX (bv_unsigned x) (proj1 XB)) as (N1 & N2 & N3).
      destruct (KP2 (bv_unsigned x) (OP.u64_range x) CL N2) as (K2a & K2b).
      rewrite app_nil_r in CL.
      destruct (KP (bv_unsigned x) (OP.u64_range x) CL N1) as (Ka & Kb).
      assert (EXw : Mem.wa (bv_unsigned x) = x) by (unfold Mem.wa; apply Z_to_bv_bv_unsigned).
      rewrite EXw in K2a, K2b, Ka, Kb.
      assert (E1 : M1 x = m' x) by exact (AG1 x N3).
      split; [rewrite Ka, E1; exact K2a|].
      intros W. apply Kb. rewrite (ZcC2KeepA.wview_eqA m' M1 _ E1). exact (K2b W). }
    refine (ZcU2LoopA3.u2_loopA AI RESV INF STUCK CARI UIINF TOTI _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.REST_hm dlen (zlength inb))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.RU_hm dlen (zlength inb)) INF_IMG IMG_FACTS IMG_TREES IMG_FRAME inb src dst dlen dlc slc dst dlen L
              (LB ++ LBL) FK F FA lo (d_alloc_n d) (d_sched32 d) (d_cfg d) (is_self_blk ist) s gp tp M1 RNG1
              (sd_blocks d []) _ _ _ TP _ DS32 DCF INBB INL _ DL _ ARS HCI MAL0 _ _ _ _ _ _ _ _ _ _ _ (zw SP) UCHW
              (Z.to_nat (dlen + zlength inb + 4)) QT (dlen + zlength inb + 4) (mkU2 ist z1 (zlength inb) dlen 0 0 0 [] Z_OK)
              d1 s1' RNG1 NL M1 FR' fc' (zw ZcU2EntA3.pcz_u2ii_ret) t0' t1' t2' (OP.getr R1 10) (OP.getr R1 11)
              a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' _ _ BK0 PRM0 MD0 _ _ FRM' _).
    (* H_F *)
    + exact (conj F0 (conj F64 (conj (proj1 FB) (conj (proj2 FB) (conj FIN1 FIN2))))).
    (* H_FA *)
    + unfold ZcHkStmtIA.INFZ_STACK_A, A_infwStmt.INFW_STACK_A.
      split; [exact ATL|]. split; [exact HHI|]. split; [clear - Fa1 LOSP'; lia|].
      split; [clear - Fa2; Z.div_mod_to_equations; lia|]. split; [clear - Fa1 SPT; lia| exact Ly3].
    (* H_FAKE *)
    + split; [| exact (conj DAF (conj DA8 DAB))].
      split; [exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RF1)|].
      split; [exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RF2)| exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RF3)].
    (* H_T0 *)
    + exact T0R.
    (* H_OUT *)
    + unfold ZcU2LoopA3.hideA. split; reflexivity.
    (* H_DSTF *)
    + intros a Ha. destruct DSTB' as (DB & _). clear - DB Ha. lia.
    (* H_SMF *)
    + destruct SMF0 as (pos & Hpos & Hn). exists pos. split; [exact Hpos|]. intros [EK|Hin].
      * injection EK as E1. clear - E1. lia.
      * apply Hn. apply in_or_app. right. exact Hin.
    (* H_RNG *)
    + split; [exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RLO)|]. split; [exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RLS)|].
      split; [exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RIM)| exact (ZcC2KeepA.rng_mono _ _ _ _ FPL RIS)].
    (* H_SRC *)
    + pose proof (SLS (src - 4) (zlength inb + 4) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - ZIN; lia))
        as (_ & (DAS & _) & _).
      destruct SRCB' as (_ & ST).
      split; [clear - SRCI; lia|]. split; [exact SRCI|].
      split; [clear - DAS; unfold amem_rng in *; lia| clear - ST ATL; lia].
    (* H_SRCB *)
    + destruct HBS as (b & Hb & B1 & B2). exists b. split; [apply in_or_app; left; exact Hb| clear - B1 B2; lia].
    (* H_M1S *)
    + destruct SRCB' as (SF & _).
      assert (KS : forall x : word, src - 4 <= bv_unsigned x < src + zlength inb -> M1 x = m x).
      { intros x Hx. apply KM1.
        - exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK)
                   (CSRC (bv_unsigned x) ltac:(clear - Hx; lia))).
        - clear - Hx AP3. lia.
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx SF EPB2 SRCI. lia.
        - cbn [in_franges]. clear - Hx SF. lia. }
      split.
      * apply (ZcMainKitA.bytes_at_pwA m M1 src _ INB). intros x Hx.
        assert (LZ : Z.of_nat (length (Stdio.to_bytes inb)) = zlength inb)
          by (unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
        rewrite LZ in Hx. apply KS. clear - Hx. lia.
      * apply (ZcMainKitA.bytes_at_pwA m M1 (src - 4) _ PAD). intros x Hx. cbn in Hx. apply KS. clear - Hx ZIN. lia.
    (* H_SRCO *)
    + unfold ZcU2LoopA3.hideA. exact AP1.
    (* H_OUTB *)
    + destruct HBD as [(b & Hb & B1 & B2)|HFD].
      * left. exists b. split; [apply in_or_app; left; exact Hb| exact (conj B1 B2)].
      * right. exact HFD.
    (* H_OUTL *)
    + destruct DSTB' as (_ & DT). destruct OAM as (DAD & _).
      split; [exact DST0|]. split; [exact DSTI|]. split; [clear - DT ATL; lia| exact DAD].
    (* H_SLF *)
    + intros RNGx mc RLE KP P n J1 J2 J3.
      assert (EZ : ZcC2EntA2.zfsh F = shadow_of F) by (rewrite ShadowSym.shadow_of_div; reflexivity).
      assert (NZ : Z.of_nat (nshz F 256) = 32).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - F0; lia). change (2 ^ 3) with 8.
        clear - F64 F0. Z.div_mod_to_equations. lia. }
      assert (SZc : shz0 Segs6a.s6a_segs mc (F + 32) 112).
      { apply (ZcC2KeepA.shz0_keep_pw M mc (F + 32) 112); [| | | exact SZS].
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear - F0; lia). change (2 ^ 3) with 8.
          clear - F0. Z.div_mod_to_equations. lia.
        - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - F0; lia). change (2 ^ 3) with 8.
          clear - F0 FB AHi. Z.div_mod_to_equations. lia.
        - intros x Hx. apply (proj1 (FKS mc x KP ltac:(clear - Hx F64 F0; unfold nshz, shadow_of, SHB, ZcC2EntA2.zfsh in *;
            rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia))). }
      split.
      { apply ShadowA.shz0_shz; [clear - J1 F0; lia| exact J3|].
        apply (ShadowKitA.shz0_sub Segs6a.s6a_segs mc (F + 32) 112 P n); [clear - F0; lia| exact J1| exact J3| exact J2
                                                                       | clear - FB AHi; lia| exact SZc]. }
      split.
      { split; [clear - J1 J2 DAF FIN1 FIN2; unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in *; lia|].
        split; [clear - J1 J2; lia|]. exists F, (F + 256).
        split; [exact F64|]. split; [clear - F64; Z.div_mod_to_equations; lia|].
        split; [clear - J1; lia|]. split; [clear - J2; lia|].
        unfold ShadowWrA.shw in *. replace (F + 256 - F) with 256 by (clear; lia).
        apply (ZcMainKitA.wr_at_pw M mc _ _ SWF). intros x Hx W.
        rewrite NZ in Hx. rewrite <- EZ in Hx. exact (proj2 (FKS mc x KP Hx) W). }
      split.
      { apply (ZcC2KeepA.rng_mono RNG1 RNGx _ _ RLE). apply (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL).
        apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2 J1 J2 J3; unfold AF.FAKESZ in *; lia. }
      { apply (ZcC2KeepA.rng_mono RNG1 RNGx _ _ RLE). apply (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL).
        unfold CalleeF6a.win_shad_rng.
        apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0 J1 J2 J3;
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, AF.FAKESZ in *;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* H_SLO *)
    + intros RNGx mc stx LBLx RLE KP HPm P n J1 J2 J3.
      assert (RM : forall A k, rng RNG A k -> rng RNGx A k)
        by (intros A k R; exact (ZcC2KeepA.rng_mono RNG1 RNGx _ _ RLE (ZcC2KeepA.rng_mono RNG RNG1 _ _ FPL R))).
      (* zlib 1.4: the output is the caller's dest (no buf); an empty dest has no slice *)
      pose proof (SLD P n ltac:(clear - J1; lia) ltac:(clear - J2; lia) J3) as (SZm & AWm & RGm & WRm).
        destruct HBD as [(b & Hb & B1 & B2)|(c & A & k & Hk & B1 & B2)].
        -- (* a heap block of LB *)
           destruct b as [[p A] k]. cbn in B1, B2.
           apply (A_ksiteA.blk_factsK AI L RNGx stx _ mc p A k P n HPm); [| clear - B1 J1; lia| clear - B2 J2; lia| exact J3].
           apply in_or_app. left. apply (in_map to_ablock _ (p, A, k)). apply in_or_app. left. apply in_or_app. left.
           exact Hb.
        -- (* a live fake frame of FK: its shadow is a client byte, kept from m *)
           assert (INK : In (AB.mkABlock (AB.ABFake c) A k) (map to_ablock ((LB ++ LBL) ++ LBLx) ++ FKBo 2 F :: FK))
             by (apply in_or_app; right; right; exact Hk).
           destruct (HFKB _ _ _ _ _ _ _ _ HPm INK) as (A64 & K64).
           pose proof DAM0 as DA.
           (* a shadow byte of [A, A + k): mc and m agree, and mc is mapped where m is *)
           assert (KSH2 : forall x : word, shadow_of A <= bv_unsigned x < shadow_of A + k / 8 ->
                            mc x = m x /\ (wview psegs m x <> None -> wview psegs mc x <> None)).
           { intros x Hx.
             assert (XB : A <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < A + k
                          /\ 2147450880 <= bv_unsigned x < 17594333495296).
             { pose proof (BLKB _ (in_or_app _ _ _ (or_intror Hk))) as (BK1 & BK2). cbn [AB.ab_addr AB.ab_size] in BK1, BK2.
               unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
               rewrite Z.shiftr_div_pow2 in Hx by (clear - BK1; lia). change (2 ^ 3) with 8 in Hx.
               clear - Hx A64 K64 BK1 BK2 AHi. Z.div_mod_to_equations. lia. }
             assert (CLk : forall LBz, In (AB.mkABlock (AB.ABFake c) A k) LBz -> forall SPz,
                             AM.aclient_addr (AM.aci AI) LBz SPz (bv_unsigned x)).
             { intros LBz HLz SPz. right. right. right.
               exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
               split; [| symmetry; apply AM.shad_unshad]. right. right. exists c, A, k. split; [exact HLz| clear - XB; lia]. }
             destruct (SHNX (bv_unsigned x) (proj2 XB)) as (N1 & N2 & N3).
             assert (E1 : M1 x = m x).
             { apply KM1; [exact (CLk (map to_ablock (LB ++ LBL) ++ FK) (in_or_app _ _ _ (or_intror Hk)) SP)| | exact N2| exact N3].
               clear - XB DA. unfold amem_rng, SHB, HIGHMEM_LO in DA. lia. }
             destruct (KP (bv_unsigned x) (OP.u64_range x) (CLk (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) (in_or_app (map to_ablock (LB ++ LBL)) (FKBo 2 F :: FK) _ (or_intror (or_intror Hk))) FA) N1)
               as (Ka & Kb).
             assert (EXw : Mem.wa (bv_unsigned x) = x) by (unfold Mem.wa; apply Z_to_bv_bv_unsigned).
             rewrite EXw in Ka, Kb.
             split; [rewrite Ka; exact E1|].
             intros W. apply Kb. rewrite (ZcC2KeepA.wview_eqA m M1 _ E1). exact W. }
           assert (RIN : forall Q, A <= Q -> Q < A + k -> shadow_of A <= shadow_of Q < shadow_of A + k / 8).
           { intros Q HQ1 HQ2. pose proof (BLKB _ (in_or_app _ _ _ (or_intror Hk))) as (BK1 & _).
             cbn [AB.ab_addr AB.ab_size] in BK1. unfold shadow_of, SHB.
             rewrite !Z.shiftr_div_pow2 by (clear - BK1 HQ1; lia). change (2 ^ 3) with 8.
             clear - HQ1 HQ2 A64 K64 BK1. Z.div_mod_to_equations. lia. }
           split.
           { destruct SZm as (rr & RL & U). exists rr. split; [exact RL|]. unfold Arr.u8ro in *.
             apply (ZcMainKitA.bytes_at_pwA m mc _ _ U). intros x Hx.
             assert (LS : length (shz_bytes P n rr) = nshz P n).
             { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
               destruct (nshz P n) as [|k0] eqn:EN.
               - exfalso. unfold nshz in EN. rewrite !Z.shiftr_div_pow2 in EN by (clear - B1 J1; lia).
                 change (2 ^ 3) with 8 in EN. clear - EN J3. Z.div_mod_to_equations. lia.
               - cbn [Nat.pred]. clear. lia. }
             rewrite LS in Hx.
             refine (proj1 (KSH2 x _)).
             pose proof (RIN P ltac:(clear - B1 J1; lia) ltac:(clear - B2 J2 J3; lia)) as Rq1.
             pose proof (RIN (P + n - 1) ltac:(clear - B1 J1 J3; lia) ltac:(clear - B2 J2; lia)) as Rq2.
             unfold nshz in Hx. unfold shadow_of in Hx, Rq1, Rq2 |- *.
             rewrite !Z.shiftr_div_pow2 in Hx by (clear; lia). rewrite !Z.shiftr_div_pow2 in Rq1 by (clear; lia). rewrite !Z.shiftr_div_pow2 in Rq2 by (clear; lia). rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8 in *.
             clear - Hx Rq1 Rq2 J3. Z.div_mod_to_equations. lia. }
           split.
           { destruct AWm as (AW1 & AW2 & RLq & RHq & L64 & H64 & RL1 & RH1 & SW1).
             split; [exact AW1|]. split; [exact AW2|].
             exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
             split; [clear; Z.div_mod_to_equations; lia|]. split; [clear; Z.div_mod_to_equations; lia|].
             split; [clear; Z.div_mod_to_equations; lia|]. split; [clear - J3; Z.div_mod_to_equations; lia|].
             assert (SWs : ShadowWrA.shw Segs6a.s6a_segs m (64 * (P / 64)) (64 * ((P + n + 63) / 64) - 64 * (P / 64))).
             { pose proof (BLKB _ (in_or_app _ _ _ (or_intror Hk))) as (BK1 & BK2).
               cbn [AB.ab_addr AB.ab_size] in BK1, BK2.
               unfold ShadowWrA.shw in *. destruct SW1 as (W0 & W1 & W2).
               set (P' := 64 * (P / 64)) in *. set (Q' := 64 * ((P + n + 63) / 64)) in *.
               assert (PB : RLq <= P' /\ Q' <= RHq /\ A <= P' /\ Q' <= A + k).
               { subst P' Q'. clear - L64 H64 RL1 RH1 B1 B2 J1 J2 J3 A64 K64. Z.div_mod_to_equations. lia. }
               assert (SB : shadow_of RLq <= shadow_of P'
                            /\ shadow_of P' + Z.of_nat (nshz P' (Q' - P')) <= shadow_of RLq + Z.of_nat (nshz RLq (RHq - RLq))).
               { unfold nshz, shadow_of. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
                 clear - PB BK1 J3. subst P' Q'. Z.div_mod_to_equations. lia. }
               split; [clear - SB W0; lia|]. split; [clear - SB W1; lia|].
               intros i Hi. replace (shadow_of P' + i) with (shadow_of RLq + (shadow_of P' - shadow_of RLq + i))
                 by (clear; lia).
               apply W2. clear - SB Hi. lia. }
             unfold ShadowWrA.shw in *. apply (ZcMainKitA.wr_at_pw m mc _ _ SWs). intros x Hx W.
             refine (proj2 (KSH2 x _) W).
             pose proof (RIN (64 * (P / 64)) ltac:(clear - B1 J1 A64; Z.div_mod_to_equations; lia)
                           ltac:(clear - B2 J2 J3; Z.div_mod_to_equations; lia)) as Rq1.
             pose proof (RIN (64 * ((P + n + 63) / 64) - 1) ltac:(clear - B1 J1 J3; Z.div_mod_to_equations; lia)
                           ltac:(clear - B2 J2 J3 A64 K64; Z.div_mod_to_equations; lia)) as Rq2.
             unfold nshz in Hx. unfold shadow_of in Hx, Rq1, Rq2 |- *.
             rewrite !Z.shiftr_div_pow2 in Hx by (clear; lia). rewrite !Z.shiftr_div_pow2 in Rq1 by (clear; lia). rewrite !Z.shiftr_div_pow2 in Rq2 by (clear; lia). rewrite !Z.shiftr_div_pow2 by (clear; lia).
             change (2 ^ 3) with 8 in *. clear - Hx Rq1 Rq2 J3. Z.div_mod_to_equations. lia. }
           split; [exact (RM _ _ RGm)|].
           unfold CalleeF6a.win_shad_rng in *. exact (RM _ _ WRm).
    (* H_IMG1 *)
    + assert (CIB : forall a, AB.in_ranges (AM.aci AI) a -> 0 <= a < AddrAU.img_hi).
      { intros a (iv & Hiv & X1 & X2). pose proof (AM.AI_aci_img AI iv Hiv) as Y1.
        pose proof (AM.AI_aci_lo AI iv Hiv) as Y2. unfold AB.AIMG_HI in Y1. clear - X1 X2 Y1 Y2. lia. }
      assert (SHB1 : forall a, 0 <= a < AddrAU.img_hi ->
                       2147450880 <= shadow_of a < 2147450880 + AddrAU.img_hi / 8 /\ 0 <= shadow_of a < 2 ^ 64).
      { intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
        clear - Ha. Z.div_mod_to_equations. lia. }
      pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'.
      assert (IM : INF_IMG M).
      { apply (IMG_FRAME m M IMG0). intros a Ha. destruct (SHB1 a (CIB a Ha)) as (SA & SR).
        assert (EW : M (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
        { apply AGM'. rewrite Mem.wa_unsigned by exact SR. intros Hin. cbn [in_franges app FrameA.fake_out] in Hin.
          pose proof DAM0 as DA.
          set (x := shadow_of a) in *.
          clear - Hin SA DA DAF' Fa1 LOSP' ATL ALo AF1.
          unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *.
          rewrite !Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
          (Z.div_mod_to_equations; lia). }
        split; [exact EW| intros W; rewrite (ZcC2KeepA.wview_eqA m M _ EW); exact W]. }
      assert (IM' : INF_IMG m').
      { apply (IMG_FRAME M m' IM). intros a Ha. destruct (SHB1 a (CIB a Ha)) as (SA & SR).
        apply (KP2 (shadow_of a) SR).
        - right. right. right. exists a. split; [right; left; exact Ha|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB. clear. lia.
        - unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - SA FB EPB2 DAF' FIN1 FIN2.
          unfold AF.FAKESZ in *. lia. }
      apply (IMG_FRAME m' M1 IM'). intros a Ha. destruct (SHB1 a (CIB a Ha)) as (SA & SR).
      assert (EW : M1 (Mem.wa (shadow_of a)) = m' (Mem.wa (shadow_of a))).
      { apply AG1. rewrite Mem.wa_unsigned by exact SR. cbn [in_franges].
        clear - SA DAF' FIN1 FIN2. unfold AF.FAKESZ in *. lia. }
      split; [exact EW| intros W; rewrite (ZcC2KeepA.wview_eqA m' M1 _ EW); exact W].
    (* BOTH (b3): no H_S0 and no chain: the loop's H_UCH is the statement's one row UCHW, given above *)
    (* u2M x0 < n *)
    + rewrite M0. clear - DL ZIN. lia.
    (* n <= k *)
    + rewrite Z2Nat.id by (clear - DL ZIN; lia). apply Z.le_refl.
    (* u2_tk *)
    + assert (TK1' : d_alloc_n d1 = d_alloc_n d + 1).
      { rewrite Et, TKI. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.ticks1; clear - DAN DAT; unfold ZcStmtA.ZC_TICKS_A in *; lia. }
      rewrite TK1'. exact TK0.
    (* u2_memA *)
    + assert (DB1 : d_blocks d1 = nb) by (rewrite ED1; destruct d; reflexivity).
      assert (TK1' : d_alloc_n d1 = d_alloc_n d + 1).
      { rewrite Et, TKI. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.ticks1; clear - DAN DAT; unfold ZcStmtA.ZC_TICKS_A in *; lia. }
      assert (MU1 : munch [(F + 32 + 24, F + 32 + 24 + 12)] m' M1) by exact (A_zallocA.agree_out_munch _ _ _ AG1).
      assert (WM1 : wmono psegs m' M1) by exact (ShadowKitA.wmono_grow psegs m' M1 GR1).
      assert (MAP1 : forall a n, F + 32 <= a -> a + n <= F + 32 + 112 -> MemRel.mapped M1 a n).
      { intros a n Ha Hn x Hx. apply GR1.
        apply (ZdDeflRepA.mapped_of_wr_atA m' (F + 32) 112 WR2 ltac:(right; clear - FB; lia)).
        unfold A_i2wStmt.ZSTRM_SIZE_A. clear - Ha Hn Hx. lia. }
      (* uncompress2's fake frame outside the stream's written part: M1 keeps M *)
      assert (KF : forall x : word, F <= bv_unsigned x < F + 256 -> ~ (F + 44 <= bv_unsigned x < F + 144) ->
                     ~ (F + 32 + 24 <= bv_unsigned x < F + 32 + 36) -> M1 x = M x).
      { intros x Hx N1 N2. rewrite (AG1 x ltac:(cbn [in_franges]; clear - N2; lia)). rewrite <- (zw_u x).
        refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) (FRC _ Hx) _)).
        unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx N1 EPB2 FB. lia. }
      (* the four cursor cells at M1 *)
      assert (CUR : rw_cells psegs M1 (F + 32) [C8 (zw src)] /\ rw_cells psegs M1 (F + 32 + 8) [C4 (zw 0)]
                    /\ rw_cells psegs M1 (F + 32 + 24) [C8 (zw dst)] /\ rw_cells psegs M1 (F + 32 + 32) [C4 (zw 0)]).
      { pose proof (proj1 (A_initRepA.rw_cells_cons2A M (F + 32) _ _ _) ZS) as (Z1 & ZS').
        pose proof (proj1 (A_initRepA.rw_cells_cons2A M _ _ _ _) ZS') as (Z2 & _).
        cbn [csize Z.of_nat] in Z2.
        split; [| split; [| split]].
        - apply (ZcC2KeepA.rw_cells_keep_pw M M1); [clear - F0; lia| cbn [Lib.Cells.cells_size csize Z.of_nat];
                                                       clear - FB AHi; lia| | exact Z1].
          intros x Hx. cbn [Lib.Cells.cells_size csize Z.of_nat] in Hx. apply KF; clear - Hx; lia.
        - apply (ZcC2KeepA.rw_cells_keep_pw M M1); [clear - F0; lia| cbn [Lib.Cells.cells_size csize Z.of_nat];
                                                       clear - FB AHi; lia| | exact Z2].
          intros x Hx. cbn [Lib.Cells.cells_size csize Z.of_nat] in Hx. apply KF; clear - Hx; lia.
        - exact (ZcMainKitA.rw_of_cell8 M1 (F + 32 + 24) dst CNO (MAP1 (F + 32 + 24) 8 ltac:(clear; lia) ltac:(clear; lia))
                   ltac:(clear - F0; lia) ltac:(clear - FB AHi; lia)).
        - exact (ZcMainKitA.rw_of_cell4 M1 (F + 32 + 32) 0 CAO (MAP1 (F + 32 + 32) 4 ltac:(clear; lia) ltac:(clear; lia))
                   ltac:(clear - F0; lia) ltac:(clear - FB AHi; lia)). }
      (* the output's room at M1: the caller's dest (zlib 1.4: no buf; dlen may be 0) *)
      assert (OUT1 : exists junk, rw_cells psegs M1 dst [CB (Z.to_nat dlen) junk]).
      { exists junk. apply (ZcC2KeepA.rw_cells_keep_pw m M1); [clear - DSTI; lia| cbn; clear - DL DST47; lia| | exact DSTC].
          intros x Hx. cbn [Lib.Cells.cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by (clear - DL; lia).
          destruct DSTB' as (DB & _). apply KM1.
          + exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK)
                     (CDST (bv_unsigned x) ltac:(clear - Hx; lia))).
          + clear - Hx AP2. lia.
          + unfold ZcHkStmtIA.iizX, ZcHkStmtIA.zcXA, A_i2wStmt.ZSTRM_SIZE_A. clear - Hx DB EPB2 DSTI. lia.
          + cbn [in_franges]. clear - Hx DB. lia. }
      destruct OUT1 as (junk1 & OUT1).
      (* inflate's stack window: inflateInit_'s 8 KiB below FA, the caller's zero shadow below that *)
      assert (STKSH : stk_shz0 psegs M1 FA ZcHkStmtIA.INFZ_STACK_A).
      { unfold stk_shz0, ZcHkStmtIA.INFZ_STACK_A, A_infwStmt.INFW_STACK_A.
        unfold stk_shz0 in SZ. unfold stk_shz0, ZcHkStmtIA.IIZ_STACK_A, A_d2wStmt.D2W_STACK_A in SZ2.
        assert (SA : shz0 Segs6a.s6a_segs m (FA - 17152) 8960).
        { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
            clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
        assert (SA' : shz0 Segs6a.s6a_segs M1 (FA - 17152) 8960).
        { apply (ZcC2KeepA.shz0_keep_pw m M1 (FA - 17152) 8960); [| | | exact SA].
          - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8.
            clear - Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia.
          - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8. clear - Fa1 LOSP' HHI' SPT Ly3. Z.div_mod_to_equations. lia.
          - intros x Hx.
            assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF) < 2 ^ 47
                         /\ 2147450880 <= bv_unsigned x < 17594333495296).
            { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Hx |- *.
              rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia). change (2 ^ 3) with 8 in Hx.
              clear - Hx Fa1 Fa2 LOSP' HHI' ATL SPT Ly3 ALo AHi. Z.div_mod_to_equations. lia. }
            destruct (SHNX (bv_unsigned x) (proj2 XB)) as (_ & N2 & N3).
            pose proof DAM0 as DA.
            apply KM1; [| | exact N2| exact N3].
            + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
              split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
            + clear - XB DA. unfold amem_rng, SHB, HIGHMEM_LO in DA. lia. }
        assert (SB : shz0 Segs6a.s6a_segs M1 (FA - 8192) 8192).
        { apply (ShadowE1.shz0_agree _ _ m' M1 _ _ AG1); [| exact SZ2].
          intros z Hz Hin. cbn [in_franges] in Hin. pose proof DAF as DAF'.
          clear - Hz Hin DAF' FIN1 FIN2 Fa1 LOSP' HHI' ATL SPT Ly3.
          unfold amem_rng, nshz, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *.
          rewrite !Z.shiftr_div_pow2 in Hz by lia. change (2 ^ 3) with 8 in Hz. Z.div_mod_to_equations. lia. }
        replace 17152 with (8960 + 8192) by (clear; lia).
        apply (ShadowKitA.shz0_app psegs M1 (FA - (8960 + 8192)) 8960 8192);
          [clear - Fa1 LOSP' HHI'; lia| clear; lia| clear; lia| clear - Fa2; Z.div_mod_to_equations; lia
          | clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1 SPT Ly3; lia| |].
        - replace (FA - (8960 + 8192)) with (FA - 17152) by (clear; lia). exact SA'.
        - replace (FA - (8960 + 8192) + 8960) with (FA - 8192) by (clear; lia). exact SB. }
      split.
      { (* the stream: inflateInit_'s, across the setup's cursor stores *)
        rewrite DB1. rewrite ?(app_nil_r NL) in SREP.
        apply (ZcU2CurA.srep_infA_hz_curA (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                 (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m' M1 _ _ _ _ _ ltac:(unfold ZcHkStmtA.HKA_ZC; cbn; clear; lia) SREP).
        - intros a Ha HP0. split; [| intros Hw; exact (WM1 _ Hw)].
          apply AG1. rewrite Mem.wa_unsigned by exact Ha. cbn [in_franges]. intros Hin.
          destruct HP0 as [[HS HC]|[(b & blk & _ & Hb & Hr)|(a' & HR & Ea)]].
          + apply HC. unfold LibRepA.cur_ivlA. clear - Hin. lia.
          + assert (IB : In (to_ablock blk) (map to_ablock ((LB ++ LBL) ++ NL) ++ FKBo 2 F :: FK)).
            { apply in_or_app. left. apply in_map. apply in_or_app. right. exact (LibRepAP.bmapA_In _ _ _ _ Hb). }
            pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
            assert (NE : to_ablock blk <> FKBo 2 F) by (destruct blk as [[p A] k]; unfold to_ablock; discriminate).
            destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ (to_ablock blk) (FKBo 2 F) HP2 IB
                        ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
              destruct blk as [[p A] k]; unfold to_ablock in D; cbn [AB.ab_addr AB.ab_size fst snd] in D;
              change (AF.fk_fsize 2) with 256 in D; unfold ab3_addr, ab3_size in Hr; cbn [fst snd] in Hr;
              clear - D Hr Hin; lia.
          + subst a.
            assert (A47 : 0 <= a' < 2 ^ 47).
            { destruct HR as [HS'|(b' & blk' & _ & Hb' & Hr')].
              - unfold LibRepA.fp_strmA in HS'. clear - HS' FB AHi. lia.
              - assert (IB' : In (to_ablock blk') (map to_ablock ((LB ++ LBL) ++ NL) ++ FKBo 2 F :: FK)).
                { apply in_or_app. left. apply in_map. apply in_or_app. right. exact (LibRepAP.bmapA_In _ _ _ _ Hb'). }
                pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP2 IB') as (QB1 & _ & QB2).
                destruct blk' as [[p' A'] k']. unfold to_ablock in QB1, QB2.
                cbn [AB.ab_addr AB.ab_size fst snd] in QB1, QB2.
                unfold ab3_addr, ab3_size in Hr'. cbn [fst snd] in Hr'. unfold AB.AIMG_HI in QB1.
                clear - QB1 QB2 Hr' AHi. lia. }
            pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'.
            unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by (clear; lia). change (2 ^ 3) with 8 in Hin.
            clear - Hin DAF' FIN1 FIN2 A47. unfold AF.FAKESZ in *. Z.div_mod_to_equations. lia.
        - exists (zw src), (zw 0), (zw dst), (zw 0). unfold LibRepA.zs_curwA. rewrite Z.add_0_r. exact CUR. }
      split.
      { unfold A_infwStmt.zi_cursorsA. cbn [u2_in_pos ZcU2LoopA3.SU.u2_out u2_out_rev List.rev_append].
        change (zlength (@nil Z)) with 0. rewrite !Z.add_0_r. exact CUR. }
      split.
      { cbn [ZcU2LoopA3.SU.u2_out u2_out_rev List.rev_append length Stdio.to_bytes map].
        pose proof (A_hookF.rw_cells_split_CBA M1 dst (Z.to_nat dlen) 0 junk1 ltac:(clear; lia) OUT1) as (O0 & _).
        exact O0. }
      split.
      { exists junk1. cbn [ZcU2LoopA3.SU.u2_out u2_out_rev List.rev_append].
        change (zlength (@nil Z)) with 0. rewrite Z.add_0_r, Z.sub_0_r. exact OUT1. }
      split.
      { apply (AM.AI_frame AI L RNG1 (psa_m s1') _ m' M1 _ HP2 MU1 WM1).
        apply Forall_cons; [| apply Forall_nil]; cbn [fst snd]; right; left; exists (FKBo 2 F);
          (split; [apply in_or_app; right; left; reflexivity|]);
          cbn [AB.ab_addr AB.ab_size]; change (AF.fk_fsize 2) with 256; clear; lia. }
      split; [rewrite DB1; exact LBR1|].
      split.
      { apply (ZcMainKitA.aef_cells_agreeA m' M1 d1 _ AEF2 AG1). intros A n H0 HA z Hz Hin. cbn [in_franges] in Hin.
        clear - Hz Hin HA FB. lia. }
      split.
      { destruct ERR2 as (errv & HE). exists errv.
        apply (ZcC2KeepA.rw_cells_keep_pw m' M1); [clear - EPB2; lia| cbn; clear - EPB2; lia| | exact HE].
        intros z Hz. apply AG1. cbn [in_franges]. cbn in Hz. clear - Hz EPB2 FB. lia. }
      split.
      { intros y b Hy. destruct (Z_lt_le_dec (bv_unsigned y) AddrAU.img_hi) as [Lo|Hi].
        - apply (MI2 y b). rewrite <- (AG1 y ltac:(cbn [in_franges]; clear - Lo FB; lia)). exact Hy.
        - unfold Segs6a.s6a_segs. rewrite DAUImg.p_ro_addr. apply andb_false_iff. right. apply Z.ltb_ge.
          clear - Hi. lia. }
      split.
      { apply (IbRt6a.rt_cellsA_agree _ m' M1 AG1); [| exact RT2]. intros z Hz Hin. cbn [in_franges] in Hin.
        clear - Hz Hin FB. lia. }
      split.
      { apply (ZcC2KeepA.stk_keep_pw m' M1 lo FA ST2); [clear - HHI'; lia|].
        intros y Hy. apply AG1. cbn [in_franges]. clear - Hy FB ATL. lia. }
      split; [exact STKSH|].
      split.
      { rewrite DB1, TK1'. rewrite <- (app_nil_r nb).
        exact (ZcU2LoopA3.ids_ok_grantA nb [] (d_alloc_n d) (d_alloc_n d + 1) (ids_ok_nil _) ltac:(clear; lia)
                 ltac:(rewrite <- TK1'; exact IDB) NDB). }
      split; [exact Es|]. split; [exact Ec|].
      split; [rewrite ED1; destruct d; reflexivity|]. split; [exact SO2|].
      split; [exact TOT0|]. split; [rewrite DB1; exact PNB|].
      split; [apply ITreeAU2.fp_le_refl|].
      intros a _ _ _. split; [reflexivity| intros W; exact W].
    (* u2_XA *)
    + { unfold ZcU2LoopA3.u2_XA.
      exact (u2z_xA L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst dlc src slc dlen inb junk AH ARS HCI LBR AEF DS32 DAN DAT DCF IDS RFK UAR SMF MI RT ERR STK ATL HHI LOSP SPT SP16 SZ SW TP RA2 FRM MAL MAL0 FRE VB VS RLO RLS RIM RIS IMG0 INB INBB INL SRC0 PAD DSTC DL DST0 DLC D8 SLC S8 SLC0 CSRC CDST CDLC CSLC HBS HBD AP1 AP2 AP3 AP4 AP5 AP6 SRCI DSTI DLCI SLCI SRC47 DST47 DLC47 SLC47 SLS SLD DSZ0 DAM0 DRNG DRDS SSZ0 SAM0 SRNG SRDS SMF0 UCHW MAL1 DAF DA8 DAB ZIN aR gR E HF SRCT DSTT F M ja jb x5 x6 x7 x13 x14 x15 x16 x17 x28 x29 x30 x31 HA1 F0 F64 ABK FIN1 FIN2 SV CF8 C16 C24 C48 ZS SZS FLW SWF FMP CDL MI1 RT1 SZ1 AGM FKK G1 Fa1 Fa2 LOSP' AGM' Eih Ly1 Ly2 Ly3 Ly4 AF1 AF2 IMGK RWM EPB AEF1 ERR1 EVP VB1 VS1 STK1 SZD HAP RAR S0R HHI' UFA USP SB1 SB2 SB3 SB4 RF1 RF2 RF3 RPV RSV H1 ist r g1 d1 s1' RNG1 EI t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 HP2 SO2 AEF2 MI2 RT2 ERR2 ST2 SZ2 KP2 WR2 RCB FPL RC0 PNB SREP HD0 CAR0 Et Es Ec JS WIN TKI CR0 UI0 TOT0 EZ1 EPB2 FB FAF FRC C24m RFAm CSH MSO RSO RSS R1 M1 MS1 G22 KEEP1 CNO CAO AG1 GR1 RFR1 T0R BK0 PRM0 MD0 TK0 M0 DISJB BLKB SRCB' DSTB' KM1 OAM SHNX FKS). }
  Qed.

  (** the two wrappers (zlib 1.4) over the inner statement, by ZcU2WrapA's walks: the ruled names *)
  Theorem uncompress2_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.uncompress2_stmtA AI RESV INF_IMG.
  Proof using AMEMSET CARI CARINIT FFA FREL HFAKE HFKB HSM2 IMG_FACTS IMG_FRAME IMG_TREES INF INFEND INFINIT STUCK TOTI U2DT UIINF UIINIT.
    exact (ZcU2WrapA.uncompress2_of_z AI RESV INF_IMG IMG_FRAME
             (fun L RNG st LB m H => proj1 (proj2 (HFAKE L RNG st LB m H))) uncompress2z_proofA).
  Qed.

  Theorem uncompress_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.uncompress_stmtA AI RESV INF_IMG.
  Proof using AMEMSET CARI CARINIT FFA FREL HFAKE HFKB HSM2 IMG_FACTS IMG_FRAME IMG_TREES INF INFEND INFINIT STUCK TOTI U2DT UIINF UIINIT.
    exact (ZcU2WrapA.uncompress_of_z AI RESV INF_IMG IMG_FRAME
             (fun L RNG st LB m H => proj1 (proj2 (HFAKE L RNG st LB m H))) uncompress2z_proofA).
  Qed.
End MainA.
