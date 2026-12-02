(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2LoopA3.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2LoopA3.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): the z_stream field offsets AddrAU.o_z_stream__* (not in AddrAU) -> AddrAUo.o_z_stream__* (their AU home,            's GAP-1       ) + its Require line;       the placed ASan twin's proof-only     edits word for word (hunks 3 34, each located by its line: my                 ); DECIMALS (                   /        rules):                                               and r17          (image bounds, sentence-end literals, shadow sums) and a hand grep of the 11-15 and AU img_hi and image-length values: 0 hits, no 11-15 image / shadow / .got value written in decimal; no disassembly line in the comments; PROOF-USING PINS (           ): `Proof using <list>` on its 16 Section lemmas, each list the one `Set Suggest Proof Using` printed for the unpinned text (the closed arity unchanged).
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 6 border Require(s) re-pointed at the twin's D17b/ texts, 1 full-path use(s) of shared modules that leave the cone written at the twin's path, 64 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                     (md5         ) with the patch list                             (5 patches). Over my both walks and the laid both inflate_zcA: the Section hypothesis H_UCH is the ONE unwinder row `In [AMALLOC_PC; UPW_MRA] (al_U L)` (the template: a uchain from uncompress2's frame pointer with the four-entry traces) and H_S0 is not taken (the ruled row of                     applied again); the loop's register file u2R holds destLen's cell in x19 and left in x21 (the template: left in x19, sourceLen's shadow address in x21). *)
(* unit-d            (ZC on ASan, W5 loop part 1): uncompress2's inflate loop on the dsl ASan image, the twin of
   DU/Zc/ZcU2LoopU over the ASan heap interface. The memory at a pass boundary ([u2_memA]) is the stream's
   representation at the zc hooks over the D-state's table and the library list (inflate may grant the window), its
   cursors, the output so far and the room after it, the heap, the machine facts an inflate call
   (ZcHkStmtIA.inflate_zcA) takes and gives back, and how the memory stands to the loop's entry memory [m1]: every
   client address of the caller's lists at uncompress2's sp outside [u2X] (the z_stream, the output, the hooks' two
   cells) keeps its byte, so each call reads the source, its pad, the image tables' shadow and the unwinder's records
   back from [m1]. This part: the Section, the invariant, and the invariant across uncompress2's own cursor refills.
   r1 (ZcHkStmtIA r3): inflate's call also passes `s0 <> sp + 8` (P8b, from H_S0), and inftrees.c's four tables'
   shadow from a new Section hypothesis IMG_TREES (beside IMG_FACTS, at the same image premise). NEW. *)
(* zlib 1.4 (              ,           ): the output is the caller's dest whatever *destLen is (no buf at F + 176;
   cap = dlen may be 0), as s4's 1.4 DU/Zc/ZcU2LoopU; ZcC2MainA's helpers from the kit ZcMainKitA. The loop's register
   file [u2R] at 1.4 (s4's ZcU2LoopA1 / A2 roles): s2 = F, s3 = left, s4 = slc, s5 = its shadow, s6 = U2MAXZ, s7 = S,
   s8 = zfsh F, s9 = F, s10 = SHB, s11 = len. H_OUTB's fake frames are the caller's (FK): with cap = 0 the output's
   position is apart from F by the blocks' disjointness (P37, P41). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate Uncompr GzHeader InflateHead.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcMainKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2CurA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LoopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LoopA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LiftA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LogU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2StuckU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2StepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LoopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2MainU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2LoopU.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.dlia.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module SU := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).
Local Notation wz z := (Z_to_bv 64 z).

(** the header-id map of the zc stream: none (head 0) *)
Definition HA0A : Z -> option Z := fun _ => None.

(** a disjunction kept out of lia's way until opened (ZcC2MainU.hide's twin) *)
Definition hideA (P : Prop) : Prop := P.
Ltac unhideA H X := pose proof H as X; unfold hideA in X.

(** the ASan D-state's blocks and counter set twice: the second setting wins (ZcU2LoopU.sd_frame) *)
Lemma sd_frameA : forall (d : DS) bs n bs' n',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d bs) n) bs') n' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d bs') n'.
Proof. intros. destruct d; reflexivity. Qed.

(** a call's fresh ids keep the table ids_ok when the counter moves past them (ZcU2LoopU.ids_ok_grant at the ASan
    pointer type) *)
Lemma ids_ok_grantA : forall (nb bl : list (N * (aptrA * Z))) (n n' : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok bl n -> n <= n' -> (forall b, In b (map fst nb) -> n <= Z.of_N b < n') -> List.NoDup (map fst nb) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (nb ++ bl) n'.
Proof.
  intros nb bl n n' (F & ND) LE NEW NDN. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros [b v] Hb. cbn [fst]. apply (in_map fst) in Hb. cbn in Hb. pose proof (NEW b Hb). lia.
    + eapply Forall_impl; [| exact F]. intros [b v] H. cbn in *. lia.
  - rewrite map_app. apply NoDup_app; [exact NDN| exact ND|].
    intros b Hb Hb'. pose proof (NEW b Hb) as X. rewrite Forall_forall in F.
    apply in_map_iff in Hb' as ([b' v] & E & Hin). cbn in E. subst b'. pose proof (F _ Hin) as Y. cbn in Y. lia.
Qed.

(** the z_stream's counters in range, from the representation (ZcU2StepU.srep_zrng's ASan twin) *)
Lemma srep_zrngA : forall za zf hdr (m : mem) BM HA pv z st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz za zf hdr m BM HA pv z st -> SU.zrng z.
Proof.
  intros za zf hdr m BM HA pv z st (s' & _ & Sw & W & h & (ZS & _)).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R1 & R2 & R3 & R4 & _).
  unfold SU.zrng. exact (conj R1 (conj R2 (conj R3 R4))).
Qed.

(** a full register file is the mkR of its 31 reads (ZcC2LoopA3.rfull_getr_eq's copy) *)
Lemma rfull_getr_eqU : forall (R : bvmap 5 word) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
  RF.rfull R -> OP.getr R 1 = x1 -> OP.getr R 2 = x2 -> OP.getr R 3 = x3 -> OP.getr R 4 = x4 -> OP.getr R 5 = x5 -> OP.getr R 6 = x6 -> OP.getr R 7 = x7 -> OP.getr R 8 = x8 -> OP.getr R 9 = x9 -> OP.getr R 10 = x10 -> OP.getr R 11 = x11 -> OP.getr R 12 = x12 -> OP.getr R 13 = x13 -> OP.getr R 14 = x14 -> OP.getr R 15 = x15 -> OP.getr R 16 = x16 -> OP.getr R 17 = x17 -> OP.getr R 18 = x18 -> OP.getr R 19 = x19 -> OP.getr R 20 = x20 -> OP.getr R 21 = x21 -> OP.getr R 22 = x22 -> OP.getr R 23 = x23 -> OP.getr R 24 = x24 -> OP.getr R 25 = x25 -> OP.getr R 26 = x26 -> OP.getr R 27 = x27 -> OP.getr R 28 = x28 -> OP.getr R 29 = x29 -> OP.getr R 30 = x30 -> OP.getr R 31 = x31 ->
  R = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
Proof.
  intros R x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ->) H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31.
  destruct (BK.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
  rewrite g1 in H1. subst x1. rewrite g2 in H2. subst x2. rewrite g3 in H3. subst x3. rewrite g4 in H4. subst x4.
  rewrite g5 in H5. subst x5. rewrite g6 in H6. subst x6. rewrite g7 in H7. subst x7. rewrite g8 in H8. subst x8.
  rewrite g9 in H9. subst x9. rewrite g10 in H10. subst x10. rewrite g11 in H11. subst x11.
  rewrite g12 in H12. subst x12. rewrite g13 in H13. subst x13. rewrite g14 in H14. subst x14.
  rewrite g15 in H15. subst x15. rewrite g16 in H16. subst x16. rewrite g17 in H17. subst x17.
  rewrite g18 in H18. subst x18. rewrite g19 in H19. subst x19. rewrite g20 in H20. subst x20.
  rewrite g21 in H21. subst x21. rewrite g22 in H22. subst x22. rewrite g23 in H23. subst x23.
  rewrite g24 in H24. subst x24. rewrite g25 in H25. subst x25. rewrite g26 in H26. subst x26.
  rewrite g27 in H27. subst x27. rewrite g28 in H28. subst x28. rewrite g29 in H29. subst x29.
  rewrite g30 in H30. subst x30. rewrite g31 in H31. subst x31.
  reflexivity.
Qed.

(** a machine prefix before an implMDA *)
Lemma implMDA_pre : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA A) s
    (Q : A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) ms ms',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG ms ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG c s Q ms.
Proof.
  intros rc A RNG c s Q ms ms' H K.
  apply (ZcLiftA.implMDA_evtF RNG c s Q (fun ms2 => ms2 = ms') ms).
  - exists ms'. split; [exact H | reflexivity].
  - intros ms2 ->. exact K.
Qed.

Section U2A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).

  (** the inflate contract at the zc hooks and U's model lemmas (ZcU2LoopU's, machine-free) *)
  Hypothesis INF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.inflate_zcA AI RESV.
  Hypothesis STUCK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcU2StuckU.INF_STUCK.
  Hypothesis CARI : SU.CAR_INFLATE.
  Hypothesis UIINF : SU.UI_INFLATE.
  Hypothesis TOTI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LoopU.TOT_INFLATE.
  (** what the model does after the loop (uniform runs) *)
  Variable B : Type.
  Variable REST : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zhooks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.SM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost B.
  Hypothesis RU : forall t sc cf x i, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LogU.unif t sc cf (REST (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0) x) i.

  (** the image's tables through their shadow (ZcStmtA's INF_IMG), kept when the shadow of the client image ranges is
      (A_ksiteA's GS_FRAME shape) *)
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

  Variables (inb : list Z) (src dst dlen dlc slc s2v cap : Z) (L : AB.alayout) (LB : list ablk3) (FK : list AB.ablock)
            (F FA lo : Z) (t0 sc0 : Z) (cf0 : list Z) (b0 : N) (ps0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (gp tp : word) (m1 : mem)
            (RNG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
  (** the D-state outside its blocks and counter: the caller's, unchanged by the loop *)
  Variable dI : DS.

  (** uncompress2_z's fake frame (class 2, the z_stream at F + 32; zlib 1.4: no buf) on the caller's fake list *)
  Local Notation FKl := (FKBo 2 F :: FK).
  Local Notation S := (F + 32).
  (** the caller's lists, as client lists at uncompress2's sp *)
  Local Notation LBa := (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FKl).

  Hypothesis H_F : 0 < F /\ F mod 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F /\ F + 256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ AB.al_fake L <= F
                   /\ F + 256 <= AB.al_fake L + AF.FAKESZ.
  Hypothesis H_FA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo /\ lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.INFZ_STACK_A <= FA /\ FA mod 16 = 0
                    /\ FA + 160 <= AB.al_top L /\ AB.al_top L <= 2 ^ 47.
  Hypothesis H_FAKE : AF.afake_rng L RNG0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0
                      /\ AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ).
  Hypothesis H_TP : tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A.
  Hypothesis H_T0 : 0 <= t0 /\ t0 + 5 < 2^31.
  Hypothesis H_SC : 0 <= sc0 < 2^32.
  Hypothesis H_CF : Forall (fun b => 0 <= b < 256) cf0.
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_INL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4 < 2^31.
  (* the output: the caller's dest (zlib 1.4: also when *destLen = 0; 1.3.1 then used buf at F + 176) *)
  Hypothesis H_OUT : hideA (s2v = dst /\ cap = dlen).
  Hypothesis H_DL : 0 <= dlen < 2^31.
  (* the dest apart from uncompress2's fake frame; the fake frame's bytes mapped at the loop's entry *)
  Hypothesis H_DSTF : forall a, dst <= a < dst + dlen -> a + 1 <= F \/ F + 256 <= a.
  Hypothesis H_M1F : forall y : word, F <= bv_unsigned y < F + 256 -> m1 y <> None.
  (* the allocator's reservations, the hooks' client cells, the unwinder's top entry, a free class-0 fake slot *)
  Hypothesis H_RESV : AM.aresv_ok L RESV.
  Hypothesis H_HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis H_ALU : In [AB.AMALLOC_PC] (AB.al_U L).
  Hypothesis H_SMF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L FKl 0.
  (* the footprint at the loop's entry: the stack, the image, their shadow *)
  Hypothesis H_RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (AB.al_top L - lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (AB.al_top L) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
  (* the source with its 4 pad bytes: a heap block of LB, its bytes at the loop's entry *)
  Hypothesis H_SRC : 0 < src - 4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= src - 4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4)
                     /\ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= lo.
  Hypothesis H_SRCB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA LB (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb + 4).
  Hypothesis H_M1S : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 src (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (src - 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes [0; 0; 0; 0]).
  Hypothesis H_SRCO : hideA (src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= s2v \/ s2v + cap <= src - 4).
  (* the output: in a heap block of LB or a live fake frame (dst), or buf in F; below lo, in application memory *)
  Hypothesis H_OUTB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.in_blocksA LB s2v cap \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiBackStmtA.in_fake_listA FK s2v cap.
  Hypothesis H_OUTL : 0 < s2v /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= s2v /\ s2v + cap <= lo /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng s2v cap.
  (* the per-call slices of the z_stream and of the output, at any memory keeping m1's client bytes *)
  Definition keepsM1 (mc : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> AM.aclient_addr CI LBa FA a -> ~ ((S <= a < S + 112) \/ (s2v <= a < s2v + cap)
                                                               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a) ->
      mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Hypothesis H_SLF : forall RNG mc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG -> keepsM1 mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG mc S 112.
  (* the output's slices also take the heap at mc: a heap block's shadow is the allocator's, not a client byte *)
  Hypothesis H_SLO : forall RNG mc st LBL', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG -> keepsM1 mc ->
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL') ++ FKl) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG mc s2v cap.
  (* the image tables at the loop's entry; the unwinder's chain from uncompress2's frame pointer s0w *)
  Hypothesis H_IMG1 : INF_IMG m1.
  Variable s0w : word.
  (* BOTH (b3): updatewindow holds s0 = 1 at its window ZALLOC (the laid both ZcHkStmtIA.inflate_zcA's note),
     so the unwinder's trace there is the two entries below and the walk through inflate's and uncompress2_z's
     frame records never starts: the template's H_S0 (`FA + 16 <= bv_unsigned s0w`) and its uchain from s0w
     with the four-entry traces have no both form and are not taken. My laid uncompress2_stmtA takes this row. *)
  Hypothesis H_UCH : In [AB.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.UPW_MRA] (AB.al_U L).

  (** what the loop may write among the caller's client addresses: the z_stream, the output, the hooks' cells *)
  Definition u2X (a : Z) : Prop := (S <= a < S + 112) \/ (s2v <= a < s2v + cap) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a.

  (** ** The invariants at a loop point: U's, at this Section's arguments *)
  #[local] Notation u2_bk := (SU.u2_bk inb cap).
  #[local] Notation u2_prime := SU.u2_prime.
  #[local] Notation u2_mdl := (SU.u2_mdl b0).
  #[local] Notation u2_tk := (SU.u2_tk t0).
  #[local] Notation u2_out := SU.u2_out.
  #[local] Notation u2M := SU.u2M.

  (** the memory, the D-state, the allocator state and the footprint; [ai] / [ao] are the cursor cells' avail values *)
  Definition u2_memA (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) (ai ao : Z) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LBL : list ablk3) (mc : mem)
      : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_hdr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC)
      mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA0A S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_z x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_s x)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.zi_cursorsA mc S (src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_in_pos x) ai (s2v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (u2_out x)) ao
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc s2v [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length (u2_out x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (u2_out x))]
    /\ (exists junk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc (s2v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (u2_out x)) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (cap - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (u2_out x))) junk])
    /\ AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FKl) mc
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT mc d
    /\ (exists errv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc lo FA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.INFZ_STACK_A
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d = sc0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d = cf0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks dI)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n dI) = dI /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_z x) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (u2_out x) /\ Permutation (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_s x))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG
    /\ (forall a, 0 <= a < 2^64 -> AM.aclient_addr CI LBa FA a -> ~ u2X a ->
          mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).

  (** ** Arithmetic *)
  Lemma u2_capA : 0 <= cap < 2^31 /\ s2v = dst.
  Proof using H_DL H_OUT.
    pose proof H_DL as A3. unhideA H_OUT HO.
    clear - A3 HO. destruct HO as (-> & ->). split; [lia| reflexivity].
  Qed.

  (** ** Where things lie *)
  (** uncompress2's fake frame, in application memory *)
  Lemma F_amemA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng F 256.
  Proof using H_F H_FAKE.
    pose proof H_F as (_ & _ & _ & _ & FL1 & FL2). pose proof H_FAKE as (_ & AMF & _ & _).
    clear - FL1 FL2 AMF. unfold amem_rng, AF.FAKESZ in *. lia.
  Qed.

  (** a block of the library list: apart from uncompress2's fake frame, in application memory *)
  Lemma lbl_whereA : forall RNG st LBL (mc : mem) blk, AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FKl) mc ->
    In blk LBL -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk <= F \/ F + 256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk).
  Proof using FA H_DL H_SC H_T0.
    intros RNG st LBL mc blk HP Hb.
    assert (I1 : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FKl))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hb).
    assert (I2 : In (FKBo 2 F) (map to_ablock (LB ++ LBL) ++ FKl)) by (apply in_or_app; right; left; reflexivity).
    split.
    - destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 ltac:(unfold to_ablock; discriminate)) as [D|D];
        unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size] in D; change (AF.fk_fsize 2) with 256 in D;
        lia.
    - destruct blk as [[p A] n]. unfold to_ablock in I1. cbn [fst snd] in I1.
      destruct (AM.AI_block AI _ _ _ _ _ p A n HP I1) as (_ & (AK & _ & _ & _) & _).
      pose proof (@ATOP_hi rc) as AH. unfold ab3_addr, ab3_size, amem_rng; cbn [fst snd].
      clear - AK AH. unfold AB.ablk, AB.AIMG_HI, AB.KLS, SHB, HIGHMEM_LO in *. lia.
  Qed.

  (** a block of LB and a block of the library list: apart (the heap list has no duplicate) *)
  Lemma lb_lbl_apartA : forall RNG st LBL (mc : mem) b1 b2, AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FKl) mc ->
    In b1 LB -> In b2 LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1.
  Proof using FA H_DL H_SC H_T0.
    intros RNG st LBL mc b1 b2 HP H1 H2.
    pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (I1 : In (to_ablock b1) (map to_ablock (LB ++ LBL) ++ FKl))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact H1).
    assert (I2 : In (to_ablock b2) (map to_ablock (LB ++ LBL) ++ FKl))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact H2).
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. rewrite map_app in ND. apply NoDup_app_remove_r in ND.
      assert (I2' : In (to_ablock b1) (map to_ablock LBL)) by (rewrite E; apply in_map; exact H2).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcC2MainU.nodup_app_both _ _ _ ND (in_map _ _ _ H1) I2'). }
    destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 NE) as [D|D];
      unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size] in D; lia.
  Qed.

  (** a client address of the caller's lists at uncompress2's sp: in no block of the library list *)
  Lemma client_not_lblA : forall RNG st LBL (mc : mem) a blk, AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FKl) mc ->
    AM.aclient_addr CI LBa FA a -> In blk LBL -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk).
  Proof using H_DL H_FA H_SC H_T0.
    intros RNG st LBL mc a blk HP C Hb Ha.
    pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (IB : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FKl))
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hb).
    pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP IB) as (BL & _ & BH).
    unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size] in BL, BH.
    pose proof H_FA as (ATL & HHI & LOD & _ & _ & _).
    assert (STKP : 0 <= ZcHkStmtIA.INFZ_STACK_A) by (vm_compute; discriminate).
    destruct C as [C|[C|[C|(a' & Ha' & Ea)]]].
    - clear - C Ha BH ATL LOD STKP; lia.
    - destruct C as (iv & Hiv & C1 & C2). pose proof (AM.AI_aci_img AI iv Hiv) as X1. clear - C1 C2 X1 Ha BL; lia.
    - destruct C as (b' & Hb' & Cb). apply in_app_or in Hb'. destruct Hb' as [Hb'|Hb'].
      + apply in_map_iff in Hb'. destruct Hb' as (b1 & <- & Hb1).
        destruct (lb_lbl_apartA _ _ _ _ _ _ HP Hb1 Hb) as [D|D]; unfold to_ablock, ab3_addr, ab3_size in *;
          cbn [AB.ab_addr AB.ab_size] in Cb; clear - D Cb Ha; lia.
      + assert (I1 : In b' (map to_ablock (LB ++ LBL) ++ FKl)) by (apply in_or_app; right; exact Hb').
        assert (NE : b' <> to_ablock blk).
        { intros E. subst b'. assert (I2 : In (to_ablock blk) (map to_ablock (LB ++ LBL))) by (apply in_map; apply in_or_app; right; exact Hb).
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcC2MainU.nodup_app_both _ _ _ ND I2 Hb'). }
        destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 IB NE) as [D|D]; unfold to_ablock in D;
          cbn [AB.ab_addr AB.ab_size] in D; clear - D Cb Ha; lia.
    - assert (A47 : 0 <= a' < 2^47).
      { pose proof (@ATOP_hi rc) as AH. destruct Ha' as [X|[X|X]].
        + clear - X; lia.
        + destruct X as (iv & Hiv & X1 & X2). pose proof (AM.AI_aci_img AI iv Hiv) as Y1. pose proof (AM.AI_aci_lo AI iv Hiv) as Y2.
          clear - X1 X2 Y1 Y2; unfold AB.AIMG_HI in *; lia.
        + destruct X as (cls & A & k & Hk & X1 & X2).
          assert (IK : In (AB.mkABlock (AB.ABFake cls) A k) (map to_ablock (LB ++ LBL) ++ FKl)).
          { apply in_app_or in Hk. apply in_or_app. destruct Hk as [Hk|Hk]; [left| right; exact Hk].
            rewrite map_app. apply in_or_app. left. exact Hk. }
          pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP IK) as (K1 & _ & K2). cbn [AB.ab_addr AB.ab_size] in K1, K2.
          clear - X1 X2 K1 K2 AH; unfold AB.AIMG_HI in *; lia. }
      pose proof (AB.shad_in_band a' A47) as BAND. subst a.
      destruct blk as [[p A] n]. cbn [fst snd] in *.
      destruct (AM.AI_block AI _ _ _ _ _ p A n HP IB) as (_ & (AK & _ & _ & _) & _).
      clear - AK BAND Ha. unfold AB.ablk, AB.AIMG_HI, AB.KLS in *. lia.
  Qed.

  (** ** Frames *)
  (** the refills store into the stream's two avail cells only; everything else of a loop point is kept *)
  Lemma u2_mem_refillA : forall x ai ao ai' ao' d s RNG LBL (mc mc' : mem),
    u2_bk x -> u2_memA x ai ao d s RNG LBL mc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S + 8, 4); (S + 32, 4)] mc mc' -> (forall y : word, mc y <> None -> mc' y <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mc' (S + 8) 4 ai' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mc' (S + 32) 4 ao' ->
    u2_memA x ai' ao' d s RNG LBL mc'.
  Proof using H_DL H_DSTF H_F H_FA H_FAKE H_OUT H_SC H_T0.
    intros x ai ao ai' ao' d s RNG LBL mc mc' BK MM AG G CI' CO'.
    pose proof BK as (_ & _ & _ & _ & B5 & B6 & B7 & _).
    pose proof (ZIface.zlength_nonneg (u2_out x)) as ZO.
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    pose proof H_FA as (ATL & HHI & LOD & FA16 & FAT & T47).
    pose proof H_FAKE as (_ & AMF & _ & _).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof u2_capA as (CP & SV).
    destruct MM as (SR & (Q1 & Q2 & Q3 & Q4) & OUT & (junk & ROOM) & HP & LR & AEF & (errv & ERR) & MI & RT & STK & SZ
                    & IDS & DSC & DCF & DFR & SO & TOT & PBL & RLE & KEEP).
    assert (WM : wmono psegs mc mc') by exact (ShadowKitA.wmono_grow psegs mc mc' G).
    assert (MU : munch [(S + 8, S + 8 + 4); (S + 32, S + 32 + 4)] mc mc')
      by exact (A_zallocA.agree_out_munch _ _ _ AG).
    assert (T : forall A cs, rw_cells psegs mc A cs ->
                  (forall z, A <= z < A + Z.of_nat (Cells.cells_size cs) ->
                     ~ (S + 8 <= z < S + 12) /\ ~ (S + 32 <= z < S + 36)) ->
                  rw_cells psegs mc' A cs).
    { intros A cs H HA. apply (ShadowKitA.rw_cells_agree psegs _ mc mc' A cs H AG).
      intros z Hz Hin. cbn [in_franges] in Hin. destruct (HA z Hz) as [N1 N2]. lia. }
    (* the output is apart from the z_stream (dst a caller's byte) *)
    assert (OUTW : forall a, s2v <= a < s2v + cap -> ~ (S <= a < S + 112)).
    { intros a Ha. unhideA H_OUT HO. destruct HO as (E1 & E2); rewrite E1, E2 in Ha.
      pose proof (H_DSTF a Ha) as X. clear - X. lia. }
    (* the new cursors *)
    assert (C2' : rw_cells psegs mc' (S + AddrAUo.o_z_stream__avail_in) [C4 (wz ai')]).
    { change (S + AddrAUo.o_z_stream__avail_in) with (S + 8).
      exact (ZdDeflRepA.rw4_of_cellA mc mc' _ ai' _ Q2 WM CI'). }
    assert (C4' : rw_cells psegs mc' (S + AddrAUo.o_z_stream__avail_out) [C4 (wz ao')]).
    { change (S + AddrAUo.o_z_stream__avail_out) with (S + 32).
      exact (ZdDeflRepA.rw4_of_cellA mc mc' _ ao' _ Q4 WM CO'). }
    assert (C1' : rw_cells psegs mc' (S + AddrAUo.o_z_stream__next_in) [C8 (wz (src + u2_in_pos x))]).
    { apply T; [exact Q1| intros z Hz; change AddrAUo.o_z_stream__next_in with 0 in Hz; cbn in Hz; lia]. }
    assert (C3' : rw_cells psegs mc' (S + AddrAUo.o_z_stream__next_out) [C8 (wz (s2v + zlength (u2_out x)))]).
    { apply T; [exact Q3| intros z Hz; change AddrAUo.o_z_stream__next_out with 24 in Hz; cbn in Hz; lia]. }
    assert (WMAP : Mem.mem_inv psegs mc').
    { intros y b Hy.
      destruct (Z_lt_le_dec (bv_unsigned y) AddrAU.img_hi) as [Hl|Hh]; [|apply ref_ro_addr_false; right; exact Hh].
      apply (MI y b). rewrite <- (AG y ltac:(cbn [in_franges]; clear - Hl FI; lia)). exact Hy. }
    assert (ISO : ZcC2KeepA.img_sh_out [(S + 8, 4); (S + 32, 4)]).
    { intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin AMF FL1 FL2 FI.
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *. rewrite Z.shiftr_div_pow2 in Hz by lia.
      change (2 ^ 3) with 8 in Hz. lia. }
    unfold u2_memA.
    split.
    { assert (H0 : 0 <= ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) by (unfold ZcHkStmtA.HKA_ZC; cbn; lia).
      apply (ZcU2CurA.srep_infA_hz_curA _ _ _ mc mc' _ _ _ _ _ H0 SR).
      - pose proof F_amemA as FAM.
        assert (SAM : amem_rng S 112) by (clear - FAM; unfold amem_rng in *; lia).
        intros a Ha HP0. split; [| intros Hw; exact (WM _ Hw)].
        apply AG. rewrite Mem.wa_unsigned by exact Ha. cbn [in_franges]. intros Hin.
        assert (HinF : F <= a < F + 256) by (clear - Hin; lia).
        destruct HP0 as [[HS HC]|[(b & blk & _ & Hb & Hr)|(a' & HR & Ea)]].
        + apply HC. unfold LibRepA.cur_ivlA. clear - Hin. lia.
        + destruct (lbl_whereA _ _ _ _ _ HP (LibRepAP.bmapA_In _ _ _ _ Hb)) as [D _].
          unfold ab3_addr, ab3_size in *. clear - D Hr HinF. lia.
        + subst a. destruct HR as [HS|(b & blk & _ & Hb & Hr)].
          * exact (shadow_apart S 112 F 256 a' SAM FAM HS HinF).
          * destruct (lbl_whereA _ _ _ _ _ HP (LibRepAP.bmapA_In _ _ _ _ Hb)) as [_ BAM].
            exact (shadow_apart _ _ F 256 a' BAM FAM Hr HinF).
      - exists (wz (src + u2_in_pos x)), (wz ai'), (wz (s2v + zlength (u2_out x))), (wz ao').
        split; [exact C1'|]. split; [exact C2'|]. split; [exact C3'| exact C4']. }
    split; [split; [exact C1'| split; [exact C2'| split; [exact C3'| exact C4']]]|].
    split.
    { apply T; [exact OUT|]. intros z Hz. cbn [Cells.cells_size Cells.csize] in Hz.
      pose proof (OUTW z ltac:(unfold zlength in *; lia)). lia. }
    split.
    { exists junk. apply T; [exact ROOM|]. intros z Hz. cbn [Cells.cells_size Cells.csize] in Hz.
      rewrite Nat.add_0_r, Z2Nat.id in Hz by lia. pose proof (OUTW z ltac:(lia)). lia. }
    assert (HP' : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FKl) mc').
    { apply (AM.AI_frame AI L RNG (psa_m s) _ mc mc' _ HP MU WM).
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; right; left; exists (FKBo 2 F);
        (split; [apply in_or_app; right; left; reflexivity|]);
        cbn [AB.ab_addr AB.ab_size]; change (AF.fk_fsize 2) with 256; lia. }
    split; [exact HP'|]. split; [exact LR|].
    split.
    { apply (ZcMainKitA.aef_cells_agreeA mc mc' d _ AEF AG). intros A n H0 H1 z Hz Hin. cbn [in_franges] in Hin.
      clear - Hz Hin H1 FI. lia. }
    split.
    { exists errv. apply T; [exact ERR|]. intros z Hz. cbn [Cells.cells_size Cells.csize] in Hz.
      assert (ER : RERRNO_A + 4 <= AddrAU.img_hi) by (vm_compute; discriminate).
      clear - Hz ER FI. lia. }
    split; [exact WMAP|].
    split.
    { apply (IbRt6a.rt_cellsA_agree _ mc mc' AG); [| exact RT]. intros z Hz Hin. cbn [in_franges] in Hin. lia. }
    split.
    { apply (ZcC2KeepA.stk_keep_pw mc mc' lo FA STK); [unfold HIGHMEM_LO in HHI; lia|].
      intros y Hy. apply AG. cbn [in_franges]. lia. }
    split.
    { unfold stk_shz0 in *. apply (ShadowE1.shz0_agree _ _ mc mc' _ _ AG); [| exact SZ].
      intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin AMF FL1 FL2 LOD HHI FA16 FAT T47.
      unfold amem_rng, nshz, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, ZcHkStmtIA.INFZ_STACK_A,
        A_infwStmt.INFW_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 in Hz by lia. change (2 ^ 3) with 8 in Hz. Z.div_mod_to_equations. lia. }
    split; [exact IDS|]. split; [exact DSC|]. split; [exact DCF|]. split; [exact DFR|]. split; [exact SO|].
    split; [exact TOT|]. split; [exact PBL|]. split; [exact RLE|].
    intros a Ha C NX. destruct (KEEP a Ha C NX) as [K1 K2].
    assert (NC : ~ in_franges [(S + 8, 4); (S + 32, 4)] (bv_unsigned (Mem.wa a))).
    { rewrite Mem.wa_unsigned by exact Ha. cbn [in_franges]. intros Hin. apply NX. left. clear - Hin. lia. }
    split; [rewrite (AG _ NC); exact K1|]. intros Hw. exact (WM _ (K2 Hw)).
  Qed.

  (** ** One pass's inflate call: from inflate's entry (the pass's refills done: the cursors hold [u2_ai] / [u2_ao]) to
      its return, under the loop's zliftD split at the call (ZcU2LiftA.u2_iterA) *)
  Lemma u2_callA : forall (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) (n : Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) (d : DS)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LBL : list ablk3) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra q0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) d s RNG LBL m ->
    (bv_unsigned ra = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2r1 \/ bv_unsigned ra = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2r2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (forall a1 (d1 : DS) (s1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
            (q0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       u2_bk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) -> u2_mdl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1 <= t0 + 2 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
          u2_tk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1) /\ u2_prime (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1))
          /\ u2M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) < u2M x) ->
       (exists LBL1, u2_memA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1))) d1 s1' RNG1 LBL1 m') ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) < 2^31 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m2 B REST inb n x a1) d1) s1' Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz FA) gp tp q0' t1' t2' s0w s1 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1))))
                  a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m B REST inb n x) d) s Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz FA) gp tp q0 t1 t2 s0w s1 (wz S) (wz 0) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwStmt.A_INFLATE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof using CARI H_ALU H_CF H_DL H_DSTF H_F H_FA H_FAKE H_HCI H_IMG1 H_INB H_INL H_M1S H_OUT H_OUTB H_OUTL H_RESV H_RNG H_SC H_SLF H_SLO H_SMF H_SRC H_SRCB H_SRCO H_T0 H_TP H_UCH IMG_FACTS IMG_FRAME IMG_TREES INF RU STUCK TOTI UIINF.
    intros Q n x d s RNG LBL m FR fc ra q0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           NPOS BK PU MDL TK MM RA FRM K.
    pose proof u2_capA as (CP & SV).
    destruct (SU.u2_refill inb cap t0 H_INL ltac:(lia) H_T0 x BK) as (AI0 & AO & LN & LF & AIR & AOR).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & HP & LR & AEF & (errv & ERR) & MI & RT & ST & SZ
                    & IDS & DSC & DCF & DFR & SO & TOT & PBL & RLE & KEEP).
    destruct MDL as (JS & CR & UIs). pose proof JS as (_ & _ & HD0 & _).
    pose proof TK as (TK1 & TK2).
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    pose proof H_FA as (ATL & HHI & LOD & FA16 & FAT & T47).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    assert (STKP : 0 <= ZcHkStmtIA.INFZ_STACK_A) by (vm_compute; discriminate).
    assert (FAU : bv_unsigned (wz FA) = FA) by (change (wz FA) with (zw FA); apply u_zw_small; lia).
    assert (ZO : 0 <= zlength (u2_out x)) by (apply ZIface.zlength_nonneg).
    assert (ZOL : zlength (u2_out x) <= cap) by (clear - B5 B6 B7; lia).
    pose proof H_INL as IL. assert (LI : 0 <= zlength inb) by (apply ZIface.zlength_nonneg).
    set (cin := zfirstn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (zskipn (u2_in_pos x) inb)).
    set (outp := s2v + zlength (u2_out x)) in *.
    (* ---- the           heap block of LB, apart from F; its bytes and pad kept from m1 ---- *)
    pose proof H_SRC as (SR0 & SRI & SRA & SRL).
    pose proof H_M1S as (INB1 & PAD1).
    destruct H_SRCB as (sb & Hsb & Sb1 & Sb2).
    assert (ISB : In (to_ablock sb) (map to_ablock (LB ++ LBL) ++ FKl))
      by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hsb).
    assert (IFK : In (FKBo 2 F) (map to_ablock (LB ++ LBL) ++ FKl)) by (apply in_or_app; right; left; reflexivity).
    assert (SBF : ab3_addr sb + ab3_size sb <= F \/ F + 256 <= ab3_addr sb).
    { destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP ISB IFK ltac:(unfold to_ablock; discriminate)) as [D|D];
        unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size] in D; change (AF.fk_fsize 2) with 256 in D;
        lia. }
    assert (ZCX : forall a, AddrAU.img_hi <= a -> ~ ZcHkStmtIA.zcXA a).
    { intros a Ha Hx. assert (EZ : PAEF_BLOCK + 12 <= AddrAU.img_hi /\ RERRNO_A + 4 <= AddrAU.img_hi)
        by (vm_compute; split; discriminate).
      unfold ZcHkStmtIA.zcXA in Hx. clear - Ha Hx EZ. lia. }
    assert (KSRC : ZiRepLawsA.agree_on m1 m (src - 4) (src + zlength inb)).
    { intros a Ha.
      assert (BND : 0 <= a < 2^64) by (clear - Ha SR0 SRL LOD FAT T47 STKP; lia).
      assert (CL : AM.aclient_addr CI LBa FA a).
      { right; right; left. exists (to_ablock sb). split; [apply in_or_app; left; apply in_map; exact Hsb|].
        unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size]. clear - Ha Sb1 Sb2; lia. }
      assert (NX : ~ u2X a).
      { intros [HX|[HX|HX]].
        + unfold ab3_addr, ab3_size in *. clear - HX Ha Sb1 Sb2 SBF. lia.
        + unhideA H_SRCO SO'. clear - HX Ha SO'. lia.
        + exact (ZCX a ltac:(clear - Ha SRI; lia) HX). }
      exact (proj1 (KEEP a BND CL NX)). }
    assert (INB : bytes_at psegs m src (Stdio.to_bytes inb)).
    { apply (ZiRepLawsA.bytes_keepK psegs m1 m src _ INB1). intros a Ha. apply KSRC.
      unfold Stdio.to_bytes in Ha. rewrite length_map in Ha. unfold zlength in *. clear - Ha; lia. }
    assert (PAD : bytes_at psegs m (src - 4) (Stdio.to_bytes [0; 0; 0; 0])).
    { apply (ZiRepLawsA.bytes_keepK psegs m1 m (src - 4) _ PAD1). intros a Ha. apply KSRC.
      cbn [Stdio.to_bytes map length] in Ha. change (Z.of_nat 4) with 4 in Ha. clear - Ha LI; lia. }
    assert (LCIN : zlength cin = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x).
    { subst cin. clear - AI0 B1 B4 B2 B3 LI. unfold zfirstn, zskipn, zlength in *. rewrite length_firstn, length_skipn. lia. }
    assert (CINB : cin = zskipn (u2_in_pos x) inb).
    { subst cin. unfold zfirstn, zskipn. apply firstn_all2. rewrite length_skipn. clear - AI0 B1 B4 B2 B3 LI.
      unfold zlength in *. lia. }
    (* ---- inflate's premises, in inflate_zcA's order ---- *)
    set (inp := src + u2_in_pos x) in *.
    set (ocap := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) in *.
    assert (P1 : A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FKl m ra (wz FA) tp fc lo ZcHkStmtIA.INFZ_STACK_A).
    { unfold A_irwStmt.zi_hook_preA. rewrite FAU. pose proof H_RNG as (R1 & R2 & R3 & R4).
      split; [exact HP|]. split; [exact H_RESV|]. split; [exact H_HCI|]. split; [exact LR|]. split; [exact AEF|].
      split; [rewrite DSC; exact H_SC|]. split; [clear - TK1 H_T0; lia|]. split; [clear - TK1 H_T0; lia|].
      split; [rewrite DCF; exact H_CF|]. split; [exact IDS|]. split; [exact MI|]. split; [exact RT|].
      split; [exact ST|]. split; [exact ATL|]. split; [exact HHI|]. split; [exact LOD|].
      split; [clear - FAT; lia|]. split; [exact FA16|]. split; [exact SZ|]. split; [exact H_TP|].
      split; [destruct RA as [E|E]; rewrite E; unfold ZcU2LoopA2.pcz_u2r1, ZcU2LoopA2.pcz_u2r2; vm_compute; reflexivity|]. split; [exact FRM|].
      split; [exact (ITreeAU2.rng_fp_le _ _ _ _ RLE R1)|]. split; [exact (ITreeAU2.rng_fp_le _ _ _ _ RLE R2)|].
      split; [exact (ITreeAU2.rng_fp_le _ _ _ _ RLE R3)| exact (ITreeAU2.rng_fp_le _ _ _ _ RLE R4)]. }
    assert (P2 : bv_unsigned (wz FA) < 2^47) by (rewrite FAU; clear - FAT T47; lia).
    assert (P3 : exists errv, rw_cells psegs m RERRNO_A [C4 errv]) by (exists errv; exact ERR).
    assert (P4 : 4096 <= bv_unsigned ra) by (destruct RA as [E|E]; rewrite E; unfold ZcU2LoopA2.pcz_u2r1, ZcU2LoopA2.pcz_u2r2; vm_compute; discriminate).
    assert (P5 : bv_unsigned ra <> AB.AMALLOC_PC) by (destruct RA as [E|E]; rewrite E; unfold ZcU2LoopA2.pcz_u2r1, ZcU2LoopA2.pcz_u2r2; vm_compute; discriminate).
    assert (P6 : bv_unsigned (wz FA) + 16 < AB.al_top L) by (rewrite FAU; clear - FAT; lia).
    (* BOTH (b3): the template's P8 (the chain carried from m1 to m) and P8b (s0 <> sp + 8) are not made: the both
       inflate_zcA takes the one row H_UCH; P4 / P5 / P6 stay as facts the call no longer takes *)
    assert (P9 : uar_on psegs m /\ shbase_ok psegs m) by (pose proof RT as (RSB & RUA & _); exact (conj RUA RSB)).
    assert (P11 : FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FKl) 0).
    { destruct H_SMF as (pos & Hpos & Hn). exists pos. split; [exact Hpos|]. intros Hin.
      apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| exact (Hn Hin)].
      apply in_map_iff in Hin. destruct Hin as (b & Eb & _). unfold to_ablock in Eb. discriminate Eb. }
    assert (P12 : AF.afake_rng L RNG) by exact (AF.afake_rng_mono L RNG0 RNG RLE (proj1 H_FAKE)).
    assert (P15 : S mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
    assert (P16 : A_infwStmt.in_blocksA (LB ++ LBL) S 112 \/ ZiBackStmtA.in_fake_listA FKl S 112).
    { right. exists 2, F, 256. split; [left; reflexivity| clear; lia]. }
    assert (P17 : A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) S (u2_s x) lo (wz FA)).
    { unfold A_irwStmt.zi_apartA, A_irwStmt.strm_ivlsIA, A_irwStmt.blk_ivlsIA. rewrite FAU. constructor.
      - cbn [fst snd]. right. clear - FT ATL LOD STKP; lia.
      - apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & _ & Hiv).
        destruct (LibRepA.bmapA (d_blocks d) LBL b) as [blk|] eqn:Eb; [| destruct Hiv].
        destruct Hiv as [<-|[]]. cbn [fst snd]. right.
        assert (IB : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FKl))
          by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ Eb)).
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP IB) as (_ & _ & BB).
        unfold to_ablock, ab3_addr, ab3_size in *. cbn [AB.ab_addr AB.ab_size] in BB. clear - BB ATL; lia. }
    assert (P18 : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) S (u2_s x)).
    { split; [exact (H_SLF RNG m RLE KEEP)|]. intros b blk Hb Eb P nn H1 H2 H3.
      assert (IB : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FKl))
        by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ Eb)).
      destruct blk as [[bp bA] bn]. unfold to_ablock, ab3_addr, ab3_size in *. cbn [fst snd] in *.
      exact (A_ksiteA.blk_factsK AI L RNG (psa_m s) _ m bp bA bn P nn HP IB H1 H2 H3). }
    assert (P20 : is_head (u2_s x) = 0) by exact HD0.
    assert (P21 : A_infwStmt.zi_cursorsA m S inp (zlength cin) outp ocap) by (rewrite LCIN; exact CUR).
    assert (P22 : bytes_at psegs m inp (Stdio.to_bytes cin)).
    { rewrite CINB. unfold zskipn, Stdio.to_bytes. pose proof INB as X. unfold Stdio.to_bytes in X.
      rewrite <- (firstn_skipn (Z.to_nat (u2_in_pos x)) inb), map_app in X.
      apply (proj1 (Mem.bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X].
      rewrite length_map, length_firstn in X. subst inp.
      replace (src + u2_in_pos x) with (src + Z.of_nat (Nat.min (Z.to_nat (u2_in_pos x)) (length inb))); [exact X|].
      clear - B1 B2 B3 B4 LI. unfold zlength in *. lia. }
    assert (P23 : Forall (fun b => 0 <= b < 256) cin)
      by (rewrite CINB; unfold zskipn; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcC2LoopU.Forall_skipn_c2; exact H_INB).
    assert (P24 : zlength cin + 4 < 2^31) by (rewrite LCIN; clear - AI0 IL B1; lia).
    assert (P25 : InflPadAt.pad_at psegs m inp cin ocap).
    { apply (InflPadAt.pad_at_slice psegs m src inb cin (u2_in_pos x) ocap PAD INB H_INB
               ltac:(clear - B1 B2 B3 B4 LI; unfold ZIface.zlength in *; lia)).
      destruct PU as [P0|[(PA & PL)|(PO & PLF)]].
      - left. exact P0.
      - right; left. rewrite LCIN, (SU.u2_ai_z inb cap t0 H_INL CP H_T0 x BK PA), PL. clear; lia.
      - right; right. subst ocap. rewrite (SU.u2_ao_z inb cap t0 H_INL CP H_T0 x BK PO), PLF. clear; lia. }
    assert (P26 : AddrAU.img_hi <= inp - 4) by (subst inp; clear - SRI B1; lia).
    assert (P27 : amem_rng (inp - 4) (zlength cin + 4))
      by (rewrite LCIN, AI0; subst inp; clear - SRA B1 B4 B2 B3; unfold amem_rng in *; lia).
    assert (P28 : A_infwStmt.in_blocksA (LB ++ LBL) (inp - 4) (zlength cin + 4)).
    { exists sb. split; [apply in_or_app; left; exact Hsb|]. rewrite LCIN, AI0. subst inp.
      clear - Sb1 Sb2 B1 B2 B3 B4. lia. }
    assert (P29 : inp + zlength cin <= lo \/ bv_unsigned (wz FA) <= inp - 4)
      by (left; rewrite LCIN, AI0; subst inp; clear - SRL B1; lia).
    assert (P30 : A_irwStmt.slice_okIA RNG m (inp - 4) (zlength cin + 4)).
    { intros P nn HP1 HP2 HN. rewrite LCIN, AI0 in HP2. subst inp.
      destruct sb as [[sq sA] sn]. unfold ab3_addr, ab3_size, to_ablock in *. cbn [fst snd] in *.
      exact (A_ksiteA.blk_factsK AI L RNG (psa_m s) _ m sq sA sn P nn HP ISB ltac:(clear - HP1 Sb1 B1; lia)
               ltac:(clear - HP2 Sb2 B1; lia) HN). }
    assert (P31 : forall a, inp - 4 <= a < inp + zlength cin ->
                    ~ LibRepA.fp_strmA S a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA (u2_s x)) a).
    { intros a Ha. rewrite LCIN, AI0 in Ha. subst inp. split.
      - unfold LibRepA.fp_strmA. unfold ab3_addr, ab3_size in *. clear - Ha Sb1 Sb2 SBF B1. lia.
      - intros (b & blk & _ & Hb & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ Hb) as Hblk.
        destruct (lb_lbl_apartA _ _ _ _ _ _ HP Hsb Hblk) as [D|D]; unfold ab3_addr, ab3_size in *;
          clear - D Ha Hr Sb1 Sb2 B1; lia. }
    assert (P32 : rw_cells psegs m outp [CB (Z.to_nat ocap) junk]) by (subst ocap; rewrite AO; exact OROOM).
    assert (P33 : 0 <= ocap < 2^31) by (subst ocap; rewrite AO; clear - ZO ZOL CP; lia).
    pose proof H_OUTL as (OL0 & OLI & OLL & OLA).
    assert (P34 : 0 < outp) by (subst outp; clear - OL0 ZO; lia).
    assert (P35 : AddrAU.img_hi <= outp) by (subst outp; clear - OLI ZO; lia).
    assert (P36 : outp + ocap <= lo \/ bv_unsigned (wz FA) <= outp)
      by (left; subst outp ocap; rewrite AO; clear - OLL; lia).
    assert (P37 : rng RNG outp ocap).
    { destruct (Z.eq_dec cap 0) as [C0|C0].
      - (* zlib 1.4: *destLen = 0 gives no room; the empty range at dest lies in dest's block *)
        assert (EO : ocap = 0 /\ outp = s2v) by (subst outp ocap; rewrite AO; clear - ZO ZOL C0; lia).
        destruct EO as (EO1 & EO2). rewrite EO1, EO2.
        destruct H_OUTB as [(b & Hb & Bb1 & Bb2)|(c & A & k & Hc & Ab1 & Ab2)].
        + destruct b as [[bp bA] bn]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          assert (Ib : In (AB.mkABlock (AB.ABHeap bp) bA bn) (map to_ablock (LB ++ LBL) ++ FKl))
            by (apply in_or_app; left; change (AB.mkABlock (AB.ABHeap bp) bA bn) with (to_ablock (bp, bA, bn));
                apply in_map; apply in_or_app; left; exact Hb).
          pose proof (AM.AI_block AI _ _ _ _ _ bp bA bn HP Ib) as (_ & _ & RB & _).
          exact (rng_sub RNG bA bn s2v 0 RB ltac:(clear - Bb1; lia) ltac:(clear - Bb1 Bb2 C0; lia)).
        + assert (Ic : In (AB.mkABlock (AB.ABFake c) A k) (map to_ablock (LB ++ LBL) ++ FKl))
            by (apply in_or_app; right; right; exact Hc).
          pose proof (AM.AI_zone AI _ _ _ _ _ HP) as (_ & ZF).
          pose proof (ZF c A k Ic) as (Z1 & Z2 & _).
          pose proof H_FAKE as ((RF1 & _ & _) & _).
          pose proof (ZcC2KeepA.rng_mono RNG0 RNG _ _ RLE RF1) as RF1'.
          exact (rng_sub RNG _ _ s2v 0 RF1' ltac:(clear - Z1 Ab1; lia)
                   ltac:(clear - Z1 Z2 Ab1 Ab2 C0; unfold AF.FAKESZ; lia)).
      - destruct (H_SLO RNG m (psa_m s) LBL RLE KEEP HP s2v cap ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & (W0 & W1 & W2) & _).
        subst outp ocap. rewrite AO. split; [clear - W0 ZO; lia|]. split; [clear - W1 ZOL; lia|].
        intros b j Hb Hj. apply W2; clear - Hb Hj ZO; lia. }
    assert (P38 : amem_rng outp ocap) by (subst outp ocap; rewrite AO; clear - OLA ZO ZOL; unfold amem_rng in *; lia).
    assert (P39 : 0 < ocap -> amem_rng outp ocap
                  /\ (A_infwStmt.in_blocksA (LB ++ LBL) outp ocap \/ ZiBackStmtA.in_fake_listA FKl outp ocap)
                  /\ A_irwStmt.slice_okIA RNG m outp ocap).
    { intros HO. split; [exact P38|]. split.
      - destruct H_OUTB as [(b & Hb & Bb1 & Bb2)|(c & A & k & Hc & Ab1 & Ab2)].
        + left. exists b. split; [apply in_or_app; left; exact Hb|]. subst outp ocap. rewrite AO.
          clear - Bb1 Bb2 ZO ZOL; lia.
        + right. exists c, A, k. split; [right; exact Hc|]. subst outp ocap. rewrite AO. clear - Ab1 Ab2 ZO ZOL; lia.
      - intros P nn H1 H2 H3. apply (H_SLO RNG m (psa_m s) LBL RLE KEEP HP P nn); subst outp ocap; rewrite AO in *; dlia_l. }
    assert (OAPALL : forall a, s2v <= a < s2v + cap ->
              ~ (S <= a < S + 112) /\ (forall blk, In blk LBL -> ~ (ab3_addr blk <= a < ab3_addr blk + ab3_size blk))
              /\ ~ (src - 4 <= a < src + zlength inb) /\ ~ ZcHkStmtIA.zcXA a).
    { intros a Ha. split; [| split; [| split]].
      - unhideA H_OUT HO. destruct HO as (E1 & E2); rewrite E1, E2 in Ha.
        pose proof (H_DSTF a Ha) as X. clear - X. lia.
      - intros blk Hblk Hr.
        destruct H_OUTB as [(b & Hb & Bb1 & Bb2)|(c & A & k & Hc & Ab1 & Ab2)].
        + destruct (lb_lbl_apartA _ _ _ _ _ _ HP Hb Hblk) as [D|D]; unfold ab3_addr, ab3_size in *;
            clear - D Ha Hr Bb1 Bb2; lia.
        + assert (I1 : In (AB.mkABlock (AB.ABFake c) A k) (map to_ablock (LB ++ LBL) ++ FKl))
            by (apply in_or_app; right; right; exact Hc).
          assert (I2 : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FKl))
            by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hblk).
          destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP I1 I2 ltac:(unfold to_ablock; discriminate)) as [D|D];
            unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size] in D; clear - D Ha Hr Ab1 Ab2; lia.
      - unhideA H_SRCO SO'. clear - Ha SO'. lia.
      - apply ZCX. clear - Ha OLI. lia. }
    assert (P40 : forall a, outp <= a < outp + ocap ->
                    ~ LibRepA.fp_strmA S a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA (u2_s x)) a
                    /\ ~ (inp - 4 <= a < inp + zlength cin) /\ ~ ZcHkStmtIA.zcXA a).
    { intros a Ha. subst outp ocap. rewrite AO in Ha.
      destruct (OAPALL a ltac:(clear - Ha ZO; lia)) as (N1 & N2 & N3 & N4).
      split; [unfold LibRepA.fp_strmA; exact N1|]. split.
      - intros (b & blk & _ & Hb & Hr). exact (N2 blk (LibRepAP.bmapA_In _ _ _ _ Hb) Hr).
      - split; [rewrite LCIN, AI0; subst inp; clear - N3 B1 B2 B3 B4; lia| exact N4]. }
    assert (P41 : ocap = 0 -> ~ (S < outp < S + 112) /\ ~ (inp - 4 < outp < inp + zlength cin)
                  /\ ~ (exists b blk, In b (LibRepA.inf_blksA (u2_s x)) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk
                                      /\ ab3_addr blk < outp < ab3_addr blk + ab3_size blk)).
    { intros O0. subst ocap. rewrite AO in O0.
      assert (EO : zlength (u2_out x) = cap) by (clear - O0; lia).
      destruct (Z.eq_dec cap 0) as [C0|C0].
      - (* zlib 1.4: *destLen = 0, so outp = dest, at the edge of dest's block at most: apart from F, the source and
           the library's blocks *)
        subst outp. rewrite EO, C0, Z.add_0_r.
        assert (I2 : In (FKBo 2 F) (map to_ablock (LB ++ LBL) ++ FKl)) by (apply in_or_app; right; left; reflexivity).
        pose proof (AM.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
        assert (BLK : exists bb, In bb (map to_ablock (LB ++ LBL) ++ FKl) /\ bb <> FKBo 2 F
                        /\ (forall blk, In blk LBL -> bb <> to_ablock blk)
                        /\ AB.ab_addr bb <= s2v <= AB.ab_addr bb + AB.ab_size bb).
        { destruct H_OUTB as [(b & Hb & Bb1 & Bb2)|(c & A & k & Hc & Ab1 & Ab2)].
          - exists (to_ablock b). split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
            split; [destruct b as [[bp bA] bn]; unfold to_ablock; discriminate|].
            split; [| destruct b as [[bp bA] bn]; unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size fst snd] in *;
                      rewrite C0 in Bb2; clear - Bb1 Bb2; lia].
            intros blk Hblk E. pose proof (NoDup_app_remove_r _ _ ND) as ND1. rewrite map_app in ND1.
            apply (ZcMainKitA.nodup_app_disj _ _ (to_ablock b) ND1).
            + apply in_map. exact Hb.
            + rewrite E. apply in_map. exact Hblk.
          - exists (AB.mkABlock (AB.ABFake c) A k). split; [apply in_or_app; right; right; exact Hc|].
            split; [| split; [intros blk _; destruct blk as [[bp bA] bn]; unfold to_ablock; discriminate
                             | cbn [AB.ab_addr AB.ab_size]; clear - Ab1 Ab2 C0; lia]].
            intros E. rewrite E in Hc.
            pose proof (NoDup_app_remove_l _ _ ND) as ND2. inversion ND2 as [|? ? NI _]. exact (NI Hc). }
        destruct BLK as (bb & Ibb & NEF & NEL & BB).
        split.
        + destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Ibb I2 NEF) as [D|D]; cbn [AB.ab_addr AB.ab_size] in D;
            rewrite ?ZcC2TopA1.fk_fsize2 in D; unfold AF.fk_fsize in D; cbn in D; clear - D BB; lia.
        + split.
          * unhideA H_SRCO SO'. rewrite LCIN, AI0. subst inp. clear - SO' C0 B1 B2 B3 B4; lia.
          * intros (b & blk & _ & Hb & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ Hb) as Hblk.
            assert (Iblk : In (to_ablock blk) (map to_ablock (LB ++ LBL) ++ FKl))
              by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hblk).
            destruct (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP Ibb Iblk (NEL blk Hblk)) as [D|D];
              destruct blk as [[bp bA] bn]; unfold to_ablock, ab3_addr, ab3_size in *;
              cbn [AB.ab_addr AB.ab_size fst snd] in *; clear - D BB Hr; lia.
      - destruct (OAPALL (s2v + cap - 1) ltac:(clear - CP C0; lia)) as (N1 & N2 & N3 & _).
        subst outp. rewrite EO. split; [clear - N1; lia|]. split.
        + rewrite LCIN, AI0. subst inp. clear - N3 B1 B2 B3 B4; lia.
        + intros (b & blk & _ & Hb & Hr). apply (N2 blk (LibRepAP.bmapA_In _ _ _ _ Hb)). clear - Hr; lia. }
    assert (P42 : Z_NO_FLUSH <= Z_NO_FLUSH <= Z_TREES) by (cbv; split; discriminate).
    assert (IMGm : INF_IMG m).
    { apply (IMG_FRAME m1 m H_IMG1). intros a Ha.
      assert (AB0 : 0 <= a < AB.AIMG_HI).
      { destruct Ha as (iv & Hiv & Hi1 & Hi2). pose proof (AM.AI_aci_img AI iv Hiv) as X1.
        pose proof (AM.AI_aci_lo AI iv Hiv) as X2. clear - Hi1 Hi2 X1 X2; lia. }
      assert (AMI : amem_rng 0 AB.AIMG_HI) by (left; vm_compute; split; discriminate).
      pose proof F_amemA as FAM.
      assert (BND : 0 <= shadow_of a < 2^64)
        by (clear - AB0; unfold shadow_of, SHB, AB.AIMG_HI in *; rewrite Z.shiftr_div_pow2 by lia;
            change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      assert (CL : AM.aclient_addr CI LBa FA (shadow_of a))
        by (right; right; right; exists a; split; [right; left; exact Ha|];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB; lia).
      assert (NX : ~ u2X (shadow_of a)).
      { intros [HX|[HX|HX]].
        - exact (shadow_apart 0 AB.AIMG_HI F 256 a AMI FAM AB0 ltac:(clear - HX; lia)).
        - exact (shadow_apart 0 AB.AIMG_HI s2v cap a AMI OLA AB0 HX).
        - apply (ZCX (shadow_of a)); [| exact HX]. assert (ES : AddrAU.img_hi <= SHB) by (vm_compute; discriminate).
          clear - AB0 ES. unfold shadow_of in *. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos a 8). lia. }
      exact (KEEP (shadow_of a) BND CL NX). }
    pose proof (IMG_FACTS m IMGm) as P43.
    pose proof (IMG_TREES m IMGm) as (T5 & T6 & T7 & T8).
    pose proof H_FAKE as (_ & _ & _ & ABF).
    destruct P9 as (UAR & SHBOK). destruct P43 as (T1 & T2 & T3 & T4).
    eapply (ZcU2LiftA.u2_iterA (amallocD RESV) afreeD B REST RU inb n x d RNG s _ Q _ NPOS).
    { exact (INF L RNG d s LB LBL FKl HA0A m ra (wz FA) gp tp q0 t1 t2 s0w s1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo S Z_NO_FLUSH inp outp ocap cin (u2_z x) (u2_s x) junk
               P1 P2 P3 H_ALU H_UCH UAR SHBOK P11 P12 ABF SR P15 P16 P17 P18 CR P20 P21 P22 P23 P24 P25
               P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37 P38 P39 P40 P41 P42 T1 T2 T3 T4 T5 T6 T7 T8). }
    intros a1 g1 d1 s1' RNG1 ms1 E1 POST Et Es Ec.
    destruct a1 as [[ist' zr] hd']. cbv beta iota in POST.
    destruct POST as (RLE1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                      & fc' & m' & nb & NL & EMS & FRM' & ED & TKB & IDN & NDN & LRN & HP' & SO' & AEF' & MI' & RT'
                      & (errv' & ERR') & ST' & SZ' & FRULE & RCR & PERM & SR' & CUR2 & (junk' & OUT2) & CONS & OLEN
                      & OBY & CR' & HD').
    subst ms1. rewrite FAU in ST', SZ', FRULE.
    cbn [fst snd] in E1. rewrite DSC, DCF in E1.
    rewrite LCIN in CONS.
    destruct (SU.u2_step STUCK CARI UIINF inb cap t0 b0 H_INB H_INL CP H_T0 x (d_alloc_n d) sc0 cf0 ((ist', zr), hd') g1
                BK (conj JS (conj CR UIs)) TK (srep_zrngA _ _ _ _ _ _ _ _ _ SR) E1 (proj2 CONS) OLEN OBY)
      as (BK' & MDL' & TKB' & OKF).
    destruct (SU.u2_zcall inb cap t0 H_INB H_INL CP H_T0 x BK (srep_zrngA _ _ _ _ _ _ _ _ _ SR)) as (ZOK & ZB).
    pose proof (TOTI _ _ _ _ _ _ _ _ _ ZOK ZB E1 CR) as TOT1. cbn [fst snd zc_strm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_zc] in TOT1.
    assert (DB1 : d_blocks d1 = nb ++ d_blocks d) by (rewrite ED; destruct d; reflexivity).
    (* the output: the old bytes, kept by the call's frame rule, then the call's *)
    assert (OPRE' : rw_cells psegs m' s2v [CB (length (u2_out x)) (Stdio.to_bytes (u2_out x))]).
    { apply (ZiRepLawsA.rw_cells_keepK psegs m m' s2v _ OPRE). intros a Ha. cbn [Cells.cells_size Cells.csize] in Ha.
      rewrite Nat.add_0_r in Ha.
      assert (Ha' : s2v <= a < s2v + cap) by (unfold zlength in ZOL; clear - Ha ZOL; lia).
      destruct (OAPALL a Ha') as (N1 & N2 & N3 & N4).
      assert (BND : 0 <= a < 2^64) by (clear - Ha' OL0 OLL LOD FAT T47 STKP; lia).
      assert (CL : AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKl) FA a).
      { right; right; left. destruct H_OUTB as [(b & Hb & Bb1 & Bb2)|(c & A & k & Hc & Ab1 & Ab2)].
        - exists (to_ablock b). split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
          unfold to_ablock, ab3_addr, ab3_size in *; cbn [AB.ab_addr AB.ab_size]. clear - Ha' Bb1 Bb2; lia.
        - exists (AB.mkABlock (AB.ABFake c) A k). split; [apply in_or_app; right; right; exact Hc|].
          cbn [AB.ab_addr AB.ab_size]. clear - Ha' Ab1 Ab2; lia. }
      assert (NI : ~ ZcHkStmtIA.infzX (LibRepA.bmapA (d_blocks d) LBL) S (u2_s x) outp ocap a).
      { intros [HX|[HX|[HX|HX]]].
        - exact (N1 HX).
        - destruct HX as (b & blk & _ & Hb & Hr). exact (N2 blk (LibRepAP.bmapA_In _ _ _ _ Hb) Hr).
        - subst outp. unfold zlength in *. clear - HX Ha; lia.
        - exact (N4 HX). }
      exact (proj1 (FRULE a BND CL NI)). }
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m' _ [_] [_])) in OUT2. destruct OUT2 as [O1 O2].
    cbn [Cells.cells_size Cells.csize] in O2.
    assert (OC : rw_cells psegs m' s2v [CB (length (u2_out x ++ zr_output zr)) (Stdio.to_bytes (u2_out x ++ zr_output zr))]).
    { assert (OC2 : rw_cells psegs m' s2v ([CB (length (u2_out x)) (Stdio.to_bytes (u2_out x))]
                                            ++ [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr))])).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m' s2v _ _)). split; [exact OPRE'|].
        cbn [Cells.cells_size Cells.csize].
        replace (s2v + Z.of_nat (length (u2_out x) + 0)) with outp by (subst outp; unfold zlength; rewrite Nat.add_0_r; ring).
        exact O1. }
      pose proof (rw_cells_merge psegs m' s2v [] [CB (length (u2_out x)) (Stdio.to_bytes (u2_out x));
                                                 CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr))] [] OC2) as OM.
      cbn [app Cells.cells_size Cells.cells_bytes Cells.csize Cells.cbytes] in OM. rewrite Nat.add_0_r, app_nil_r in OM.
      unfold Stdio.to_bytes in OM |- *. rewrite length_app, map_app. exact OM. }
    (* ---- the next loop point ---- *)
    assert (OUTY : u2_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (ist', zr)) = u2_out x ++ zr_output zr)
      by (rewrite SU.u2_out_next; reflexivity).
    assert (ZOY0 : 0 <= zlength (zr_output zr)) by (apply ZIface.zlength_nonneg).
    assert (AIY : u2_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (ist', zr)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x - zr_consumed zr).
    { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next u2_avail_in fst snd]. apply ZIface.wrap32_id. clear - CONS AIR. lia. }
    assert (AOY : u2_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (ist', zr)) = ocap - zlength (zr_output zr)).
    { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next u2_avail_out fst snd]. apply ZIface.wrap32_id. clear - OLEN AOR ZOY0. subst ocap. lia. }
    refine (K ((ist', zr), hd') d1 s1' RNG1 m' FR' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
              BK' MDL' _ _ _ FRM' RCR).
    - rewrite Et. exact TKB'.
    - intros EOK. destruct (OKF EOK) as (TKn & PRn & Mn). rewrite Et. split; [exact TKn|]. split; [exact PRn| exact Mn].
    - exists (NL ++ LBL). cbn [fst].
      split; [cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next u2_z u2_s fst snd]; rewrite DB1; exact SR'|].
      split.
      { rewrite AIY, AOY, OUTY. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next u2_in_pos fst snd].
        rewrite LCIN in CUR2. subst inp outp ocap.
        replace (s2v + zlength (u2_out x ++ zr_output zr)) with (s2v + zlength (u2_out x) + zlength (zr_output zr))
          by (unfold zlength; rewrite length_app; lia).
        replace (src + (u2_in_pos x + zr_consumed zr)) with (src + u2_in_pos x + zr_consumed zr) by ring.
        exact CUR2. }
      split; [rewrite OUTY; exact OC|].
      split.
      { exists junk'. rewrite OUTY. subst ocap. rewrite AO in O2. subst outp.
        replace (s2v + zlength (u2_out x ++ zr_output zr))
          with (s2v + zlength (u2_out x) + Z.of_nat (length (zr_output zr) + 0))
          by (unfold zlength; rewrite length_app, Nat.add_0_r; lia).
        replace (cap - zlength (u2_out x ++ zr_output zr)) with (cap - zlength (u2_out x) - zlength (zr_output zr))
          by (unfold zlength; rewrite length_app; lia).
        exact O2. }
      split; [exact HP'|]. split; [rewrite DB1; exact (LibRepAP.lbl_relA_app _ _ _ _ LRN LR)|].
      split; [exact AEF'|]. split; [exists errv'; exact ERR'|].
      split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'|].
      split; [rewrite DB1; exact (ids_ok_grantA nb (d_blocks d) (d_alloc_n d) (d_alloc_n d1) IDS (proj1 TKB) IDN NDN)|].
      split; [rewrite Es; exact DSC|]. split; [rewrite Ec; exact DCF|].
      split; [rewrite ED, sd_frameA; exact DFR|]. split; [rewrite SO'; exact SO|].
      split.
      { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next u2_z fst snd]. rewrite OUTY, TOT1, TOT. subst ocap. rewrite AO in OLEN.
        rewrite ZIface.wrap64_id
          by (clear - ZO ZOL OLEN ZOY0 CP; unfold ZIface.zlength, Prelim.zlength in *; try unfold zlength in *; lia).
        unfold ZIface.zlength, Prelim.zlength in *; try unfold zlength in *. rewrite length_app. lia. }
      split.
      { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next u2_s fst]. rewrite DB1, map_app.
        exact (Permutation_trans (Permutation_app_head (map fst nb) PBL) PERM). }
      split; [exact (ITreeAU2.fp_le_trans _ _ _ RLE RLE1)|].
      intros a Ha C NX. destruct (KEEP a Ha C NX) as [K1 K2].
      assert (C' : AM.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FKl) FA a).
      { apply (ZcMainKitA.aclient_addr_mono CI LBa _ FA a); [| exact C]. intros b Hb. apply in_app_or in Hb.
        apply in_or_app. destruct Hb as [Hb|Hb]; [left| right; exact Hb]. rewrite map_app. apply in_or_app. left. exact Hb. }
      assert (NI : ~ ZcHkStmtIA.infzX (LibRepA.bmapA (d_blocks d) LBL) S (u2_s x) outp ocap a).
      { intros [HX|[HX|[HX|HX]]].
        - apply NX. left. exact HX.
        - destruct HX as (b & blk & _ & Hb & Hr). exact (client_not_lblA _ _ _ _ _ _ HP C (LibRepAP.bmapA_In _ _ _ _ Hb) Hr).
        - apply NX. right; left. subst outp ocap. rewrite AO in HX. clear - HX ZO. lia.
        - apply NX. right; right. exact HX. }
      destruct (FRULE a Ha C' NI) as [F1 F2].
      split; [rewrite F1; exact K1|]. intros Hw. exact (F2 (K2 Hw)).
  Qed.

  (** ** The loop points, the model after a pass's call *)
  (** a loop point: the out-refill (+0x33c) when avail_out = 0, else the loop head (+0x320) *)
  Definition u2_pcA (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) : Z := if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out x =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA1.pcz_u2out else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2head.

  (** the loop's register file: s0 = the frame pointer, s1 = sp, s2 = len, s3 = dlc, s4 = the output, s5 / s6 = the
      length cells' shadow bytes, s7 = the stream, s8 = F's shadow, s9 = F, s10 = MAX, s11 = left *)
  Variables (dsh ssh : Z).
  (* BOTH (b3): s3 (x19) = destLen's cell, s5 (x21) = left (the template: x19 = left, x21 = sourceLen's shadow
     address `ssh`, which the both code parks at FA + 16) *)
  Definition u2R (ra : word) (ln lf : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) : bvmap 5 word :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz FA) gp tp t0 t1 t2 s0w (wz FA) a0 a1 a2 a3 a4 a5 a6 a7 (wz F) (wz dlc) (wz slc) (wz lf)
        (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA1.U2MAXZ) (wz S) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F)) (wz F) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz ln) t3 t4 t5 t6.

  Lemma zliftD_extA : forall {A} req garb (m m' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zhooks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.SM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost A) (d : DS) RNG s Q ms,
    (forall g, m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD req garb) g = m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD req garb) g) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD req garb m' d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD req garb m d) s Q ms.
  Proof using.
    intros A req garb m m' d RNG s Q ms E H. unfold ZHooksD.zliftD in *.
    rewrite ZS.bindD_getD_A in *. cbv beta in *. rewrite E. exact H.
  Qed.

  Lemma u2_m2_okA : forall n x (a1 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZRet) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK -> forall g,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m2 B REST inb n x a1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0) g
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m B REST inb (n - 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0) g.
  Proof using. intros n x a1 E g. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m. rewrite E. reflexivity. Qed.

  Lemma u2_m2_exitA : forall n x (a1 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZRet) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK -> forall g,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m2 B REST inb n x a1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0) g = REST (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) g.
  Proof using.
    intros n x a1 E g. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m2. replace (u2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst a1)) =? Z_OK) with false
      by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
  Qed.

  (** ** The passes *)
  Local Notation NX x ar := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_next x (fst ar)).

  (** the footprint of a loop point, the stream's 40 bytes in it, and its bytes mapped *)
  Lemma u2_fpleA : forall x ai ao d s RNG LBL (mc : mem), u2_memA x ai ao d s RNG LBL mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG.
  Proof using.
    intros x ai ao d s RNG LBL mc (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FP & _).
    exact FP.
  Qed.

  Lemma rng_S40A : forall RNG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 40.
  Proof using FA H_DL H_F H_FAKE H_SC H_T0.
    intros RNG FP. pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2). pose proof H_FAKE as ((RF1 & _) & _).
    assert (R0 : rng RNG0 S 40) by (apply (rng_sub _ _ _ _ _ RF1); unfold AF.FAKESZ in *; lia).
    destruct R0 as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2|]. intros b j H1 H2. apply FP, A3; assumption.
  Qed.

  Lemma u2_strm_mappedA : forall x ai ao d s RNG LBL (mc : mem), u2_memA x ai ao d s RNG LBL mc ->
    forall y : word, S <= bv_unsigned y < S + 40 -> mc y <> None.
  Proof using H_F.
    intros x ai ao d s RNG LBL mc (SR & _) y Hy.
    destruct SR as (s' & _ & S' & W & h & (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & WR) & _)).
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    apply (ZdDeflRepA.mapped_of_wr_atA mc S 112 WR ltac:(right; clear - FI; lia)). clear - Hy. lia.
  Qed.

  (** what follows a pass: the next pass on Z_OK (at the next loop point), the exit otherwise *)
  Definition u2_KA (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) (n : Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) : Prop :=
    forall (ar : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZRet) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (d1 : DS) (s1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LBL1 : list ablk3)
           (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
           (ra' q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 : word),
      u2_bk (NX x ar) -> u2_mdl (NX x ar) -> t0 + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1 <= t0 + 2 ->
      u2_memA (NX x ar) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_in (NX x ar)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out (NX x ar)) d1 s1 RNG1 LBL1 m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar) < 2^31 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
         u2_tk (NX x ar) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1) -> u2_prime (NX x ar) -> u2M (NX x ar) < u2M x ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m B REST inb (n - 1) (NX x ar)) d1) s1 Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (u2R ra' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6)
               FR' (wz (u2_pcA (NX x ar))) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk => REST hk (NX x ar)) d1) s1 Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (u2R ra' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x) q0 q1 q2 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar))) a1 a2 a3 a4 a5 a6 a7
                    q3 q4 q5 q6)
               FR' (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2exit) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))).

  (** a call's return at either site: ZcU2LoopA2's walk to the next loop point (Z_OK) or to the exit, then [u2_KA] *)
  Lemma u2_retA : forall (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) (n : Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) (d : DS)
      (site : Z),
    (site = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2r1 \/ site = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2r2) -> u2_tk x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) -> u2_KA Q n x ->
    forall (ar : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZRet) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (d1 : DS) (s1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m' : mem)
           (FR' : bvmap 5 word) (fc' : bv 32) (q0 q1 q2 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 : word),
      u2_bk (NX x ar) -> u2_mdl (NX x ar) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1 <= t0 + 2 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
         u2_tk (NX x ar) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1) /\ u2_prime (NX x ar) /\ u2M (NX x ar) < u2M x) ->
      (exists LBL1, u2_memA (NX x ar) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_in (NX x ar)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out (NX x ar)) d1 s1 RNG1 LBL1 m') ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar) < 2^31 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m2 B REST inb n x ar) d1) s1 Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (u2R (wz site) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x) q0 q1 q2 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err (NX x ar)))
                 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6)
            FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz site)) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof using H_DL H_F H_FAKE H_OUT H_SC H_T0.
    intros Q n x d site Hsite TK KS ar d1 s1 RNG1 m' FR' fc' q0 q1 q2 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6
           BK' MDL' TKB OKF (LBL1 & MM') FRM' RC.
    assert (DB : t0 + 1 <= d_alloc_n d1 <= t0 + 2) by (destruct TK as [TK1 _]; clear - TK1 TKB; lia).
    pose proof u2_capA as (CP & _). pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    pose proof (@ATOP_hi rc) as AHi.
    pose proof BK' as (_ & _ & _ & _ & C5 & C6 & C7 & _).
    pose proof (ZIface.zlength_nonneg (u2_out (NX x ar))) as ZO'.
    assert (AOR : 0 <= u2_avail_out (NX x ar) < 2 ^ 31) by (clear - C5 C6 C7 ZO' CP; lia).
    pose proof MM' as (_ & (_ & _ & _ & Q4) & _).
    pose proof (ZdDeflRepA.rw4_cellA m' _ _ Q4) as CAO.
    change (S + AddrAUo.o_z_stream__avail_out) with (S + 32) in CAO.
    assert (RS : rng RNG1 S 40) by exact (rng_S40A RNG1 (u2_fpleA _ _ _ _ _ _ _ _ MM')).
    replace (ret_pc (wz site)) with (wz site) by (destruct Hsite as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
    assert (RF0 : RF.rfull (u2R (wz site) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x) q0 q1 q2 (wz (u2_err (NX x ar)))
                              a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6)) by (unfold u2R; apply RF.rfull_mkR).
    destruct (Z.eq_dec (u2_err (NX x ar)) Z_OK) as [EOK|ENOK].
    - destruct (OKF EOK) as (TKn & PRn & Mn).
      apply (zliftD_extA _ _ _ _ d1 RNG1 s1 Q _ (u2_m2_okA n x ar EOK)).
      destruct (@ZcU2LoopA2.u2_ret_ok (OP.mkFP FR' fc') RNG1 m'
                  (u2R (wz site) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x) q0 q1 q2 (wz (u2_err (NX x ar)))
                       a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6)
                  S (u2_avail_out (NX x ar)) site Hsite
                  ltac:(unfold u2R; rewrite EOK; reflexivity) ltac:(unfold u2R; reflexivity)
                  ltac:(clear - FI; lia) ltac:(clear - FT AHi; lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)
                  AOR CAO RS)
        as (R' & MS1 & KEEP).
      rewrite !BK.mkst_MS in MS1.
      apply (implMDA_pre _ _ _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG1 _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eqU R' (wz site) (wz FA) gp tp q0 q1 q2 s0w (wz FA) (OP.getr R' 10) a1 a2 a3 a4 a5 a6 a7
                 (wz F) (wz dlc) (wz slc) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x)) (wz ZcU2LoopA1.U2MAXZ) (wz S) (wz (ZcC2EntA2.zfsh F)) (wz F)
                 (wz SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x)) q3 q4 q5 q6 RF1
                 (KEEP 1%bv eq_refl) (KEEP 2%bv eq_refl) (KEEP 3%bv eq_refl) (KEEP 4%bv eq_refl) (KEEP 5%bv eq_refl)
                 (KEEP 6%bv eq_refl) (KEEP 7%bv eq_refl) (KEEP 8%bv eq_refl) (KEEP 9%bv eq_refl) eq_refl
                 (KEEP 11%bv eq_refl) (KEEP 12%bv eq_refl) (KEEP 13%bv eq_refl) (KEEP 14%bv eq_refl) (KEEP 15%bv eq_refl)
                 (KEEP 16%bv eq_refl) (KEEP 17%bv eq_refl) (KEEP 18%bv eq_refl) (KEEP 19%bv eq_refl) (KEEP 20%bv eq_refl)
                 (KEEP 21%bv eq_refl) (KEEP 22%bv eq_refl) (KEEP 23%bv eq_refl) (KEEP 24%bv eq_refl) (KEEP 25%bv eq_refl)
                 (KEEP 26%bv eq_refl) (KEEP 27%bv eq_refl) (KEEP 28%bv eq_refl) (KEEP 29%bv eq_refl) (KEEP 30%bv eq_refl)
                 (KEEP 31%bv eq_refl)).
      destruct (KS ar d1 s1 RNG1 LBL1 m' FR' fc' (wz site) q0 q1 q2 (OP.getr R' 10) a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6
                  BK' MDL' DB MM' FRM' RC) as [KOK _].
      exact (KOK EOK TKn PRn Mn).
    - apply (zliftD_extA _ _ _ (fun hk => REST hk (NX x ar)) d1 RNG1 s1 Q _ (u2_m2_exitA n x ar ENOK)).
      destruct (@ZcU2LoopA2.u2_ret_err (OP.mkFP FR' fc') RNG1 m'
                  (u2R (wz site) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x) q0 q1 q2 (wz (u2_err (NX x ar)))
                       a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6)
                  (u2_err (NX x ar) mod 2 ^ 64) site Hsite
                  ltac:(rewrite zw_mod; unfold u2R; reflexivity) ltac:(apply Z.mod_pos_bound; lia)
                  ltac:(clear - ENOK RC; unfold Z_OK in ENOK; Z.div_mod_to_equations; lia))
        as (R' & MS1 & KEEP).
      rewrite !BK.mkst_MS in MS1.
      apply (implMDA_pre _ _ _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG1 _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eqU R' (wz site) (wz FA) gp tp q0 q1 q2 s0w (wz FA) (wz (u2_err (NX x ar))) a1 a2 a3 a4 a5 a6 a7
                 (wz F) (wz dlc) (wz slc) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x)) (wz ZcU2LoopA1.U2MAXZ) (wz S) (wz (ZcC2EntA2.zfsh F)) (wz F)
                 (wz SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x)) q3 q4 q5 q6 RF1
                 (KEEP 1%bv) (KEEP 2%bv) (KEEP 3%bv) (KEEP 4%bv) (KEEP 5%bv) (KEEP 6%bv) (KEEP 7%bv) (KEEP 8%bv)
                 (KEEP 9%bv) (KEEP 10%bv) (KEEP 11%bv) (KEEP 12%bv) (KEEP 13%bv) (KEEP 14%bv) (KEEP 15%bv) (KEEP 16%bv)
                 (KEEP 17%bv) (KEEP 18%bv) (KEEP 19%bv) (KEEP 20%bv) (KEEP 21%bv) (KEEP 22%bv) (KEEP 23%bv)
                 (KEEP 24%bv) (KEEP 25%bv) (KEEP 26%bv) (KEEP 27%bv) (KEEP 28%bv) (KEEP 29%bv) (KEEP 30%bv)
                 (KEEP 31%bv)).
      destruct (KS ar d1 s1 RNG1 LBL1 m' FR' fc' (wz site) q0 q1 q2 (wz (u2_err (NX x ar))) a1 a2 a3 a4 a5 a6 a7
                  q3 q4 q5 q6 BK' MDL' DB MM' FRM' RC) as [_ KEX].
      exact (KEX ENOK).
  Qed.

  (** one pass from a loop point: the refills the cursors need (ZcU2LoopA2's four walks), the call, its return *)
  Lemma u2_passA : forall (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) (n : Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) (d : DS)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LBL : list ablk3) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 : word),
    0 < n -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_in x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out x) d s RNG LBL m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> u2_KA Q n x ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m B REST inb n x) d) s Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (u2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_len x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6) FR (wz (u2_pcA x)) fc None m
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof using CARI H_ALU H_CF H_DL H_DSTF H_F H_FA H_FAKE H_HCI H_IMG1 H_INB H_INL H_M1S H_OUT H_OUTB H_OUTL H_RESV H_RNG H_SC H_SLF H_SLO H_SMF H_SRC H_SRCB H_SRCO H_T0 H_TP H_UCH IMG_FACTS IMG_FRAME IMG_TREES INF RU STUCK TOTI UIINF.
    intros Q n x d s RNG LBL m FR fc ra q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 NPOS BK PU MDL TK MM FRM KS.
    pose proof u2_capA as (CP & _). pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    pose proof (@ATOP_hi rc) as AHi. pose proof H_INL as IL.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    pose proof (ZIface.zlength_nonneg (u2_out x)) as ZO.
    destruct (SU.u2_refill inb cap t0 H_INL ltac:(lia) H_T0 x BK) as (_ & _ & LN & LF & _ & _).
    assert (RS : rng RNG S 40) by exact (rng_S40A RNG (u2_fpleA _ _ _ _ _ _ _ _ MM)).
    pose proof (u2_strm_mappedA _ _ _ _ _ _ _ _ MM) as MP.
    pose proof MM as (_ & (_ & Q2 & _ & Q4) & _).
    pose proof (ZdDeflRepA.rw4_cellA m _ _ Q2) as CAI. change (S + AddrAUo.o_z_stream__avail_in) with (S + 8) in CAI.
    pose proof (ZdDeflRepA.rw4_cellA m _ _ Q4) as CAO. change (S + AddrAUo.o_z_stream__avail_out) with (S + 32) in CAO.
    assert (S1 : AddrAU.img_hi <= S) by (clear - FI; lia).
    assert (S2 : S + 112 <= 2 ^ 47) by (clear - FT AHi; lia).
    assert (S3 : S mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
    assert (LFR : 0 <= u2_left x < 2 ^ 31) by (clear - B5 B6 B7 ZO CP; lia).
    assert (LNR : 0 <= u2_len x < 2 ^ 31) by (clear - B1 B2 B3 B4 IL; lia).
    assert (AIR : 0 <= u2_avail_in x < 2 ^ 31) by (clear - B1 B2 B3 B4 IL; lia).
    assert (RF0 : RF.rfull (u2R ra (u2_len x) (u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6))
      by (unfold u2R; apply RF.rfull_mkR).
    (* the call from a site, its return by u2_retA *)
    assert (CALL : forall (site : Z) (m2 : mem) (R2 : bvmap 5 word),
              (site = ZcU2LoopA2.pcz_u2r1 \/ site = ZcU2LoopA2.pcz_u2r2) ->
              u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) d s RNG LBL m2 ->
              R2 = mkR (wz site) (wz FA) gp tp q0 q1 q2 s0w (wz FA) (wz S) (wz 0) a2 a3 a4 a5 a6 a7
                       (wz F) (wz dlc) (wz slc) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x)) (wz ZcU2LoopA1.U2MAXZ) (wz S) (wz (ZcC2EntA2.zfsh F)) (wz F)
                       (wz SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x)) q3 q4 q5 q6 ->
              implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m B REST inb n x) d) s Q
                (MS R2 FR (zw ZcU2LoopA2.pcz_infl) fc None m2 (seg_rom psegs))).
    { intros site m2 R2 Hsite MM2 ->.
      apply (u2_callA Q n x d s RNG LBL m2 FR fc (wz site) q0 q1 q2 (wz FA) a2 a3 a4 a5 a6 a7
               (wz F) (wz dlc) (wz slc) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_lf x)) (wz ZcU2LoopA1.U2MAXZ) (wz S) (wz (ZcC2EntA2.zfsh F)) (wz F)
               (wz SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ln x)) q3 q4 q5 q6 NPOS BK PU MDL TK MM2
               ltac:(destruct Hsite as [-> | ->]; [left | right]; vm_compute; reflexivity) FRM).
      exact (u2_retA Q n x d site Hsite TK KS). }
    unfold u2_pcA. destruct (Z.eqb_spec (u2_avail_out x) 0) as [AO0|AON].
    - (* the out-refill (+0x33c) *)
      pose proof (SU.u2_ao_z inb cap t0 H_INL CP H_T0 x BK AO0) as EAO.
      destruct (Z.eqb_spec (u2_avail_in x) 0) as [AI0|AIN].
      + (* avail_in = 0: the in-refill too, site 2 *)
        pose proof (SU.u2_ai_z inb cap t0 H_INL CP H_T0 x BK AI0) as EAI.
        rewrite AI0 in CAI.
        destruct (@ZcU2LoopA2.u2_rout_in (OP.mkFP FR fc) RNG m
                    (u2R ra (u2_len x) (u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6) S (u2_left x) (u2_len x)
                    eq_refl eq_refl eq_refl eq_refl S1 S2 S3 LFR LNR CAI MP RS)
          as (R' & M' & MS1 & R1 & R10 & R11 & R18 & R27 & KEEP & C32 & C8 & AG & GR).
        rewrite !BK.mkst_MS in MS1.
        apply (implMDA_pre _ _ _ _ _ _ MS1).
        assert (MM1 : u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) d s RNG LBL M').
        { apply (u2_mem_refillA x (u2_avail_in x) (u2_avail_out x) _ _ d s RNG LBL m M' BK MM AG GR);
            [rewrite EAI; exact C8 | rewrite EAO; exact C32]. }
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
        cbn [ms_regs MS] in RF1.
        apply (CALL ZcU2LoopA2.pcz_u2r2 M' R' (or_intror eq_refl) MM1).
        apply (rfull_getr_eqU R').
        all: first [ exact RF1 | exact R1 | exact R10 | exact R11 | (rewrite LN; exact R18) | (rewrite LF; exact R27)
                   | (etransitivity; [apply KEEP; reflexivity | reflexivity]) ].
      + (* avail_in <> 0: site 1 *)
        destruct (SU.u2_ai_nz x AIN) as (EAI & ELN).
        assert (AIP : 0 < u2_avail_in x < 2 ^ 31) by (clear - AIR AIN; lia).
        destruct (@ZcU2LoopA2.u2_rout_s1 (OP.mkFP FR fc) RNG m
                    (u2R ra (u2_len x) (u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6) S (u2_left x)
                    (u2_avail_in x) eq_refl eq_refl eq_refl S1 S2 S3 LFR AIP CAI MP RS)
          as (R' & M' & MS1 & R1 & R10 & R11 & R27 & KEEP & C32 & AG & GR).
        rewrite !BK.mkst_MS in MS1.
        apply (implMDA_pre _ _ _ _ _ _ MS1).
        assert (AG2 : agree_out [(S + 8, 4); (S + 32, 4)] m M')
          by (eapply agree_out_weaken; [exact AG|]; intros z Hz; cbn [in_franges] in *; lia).
        assert (C8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs M' (S + 8) 4 (u2_avail_in x)).
        { apply (cell_agree_out Segs6a.s6a_segs [(S + 32, 4)] m M' (S + 8) 4 (u2_avail_in x) AG);
            [intros z Hz Hin; cbn [in_franges] in Hin; change (Z.of_nat 4) with 4 in Hz; lia | lia | lia | exact CAI]. }
        assert (MM1 : u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) d s RNG LBL M').
        { apply (u2_mem_refillA x (u2_avail_in x) (u2_avail_out x) _ _ d s RNG LBL m M' BK MM AG2 GR);
            [rewrite EAI; exact C8 | rewrite EAO; exact C32]. }
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
        cbn [ms_regs MS] in RF1.
        apply (CALL ZcU2LoopA2.pcz_u2r1 M' R' (or_introl eq_refl) MM1).
        apply (rfull_getr_eqU R').
        all: first [ exact RF1 | exact R1 | exact R10 | exact R11 | exact R27 | (rewrite ELN; (etransitivity; [apply KEEP; reflexivity | reflexivity]))
                   | (rewrite LF; exact R27) | (etransitivity; [apply KEEP; reflexivity | reflexivity]) ].
    - (* the loop head (+0x320) *)
      destruct (SU.u2_ao_nz x AON) as (EAO & ELF).
      destruct (Z.eqb_spec (u2_avail_in x) 0) as [AI0|AIN].
      + (* avail_in = 0: the in-refill, site 2 *)
        pose proof (SU.u2_ai_z inb cap t0 H_INL CP H_T0 x BK AI0) as EAI.
        rewrite AI0 in CAI.
        destruct (@ZcU2LoopA2.u2_head_in (OP.mkFP FR fc) RNG m
                    (u2R ra (u2_len x) (u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6) S (u2_len x)
                    eq_refl eq_refl eq_refl S1 S2 S3 LNR CAI MP RS)
          as (R' & M' & MS1 & R1 & R10 & R11 & R18 & KEEP & C8 & AG & GR).
        rewrite !BK.mkst_MS in MS1.
        apply (implMDA_pre _ _ _ _ _ _ MS1).
        assert (AG2 : agree_out [(S + 8, 4); (S + 32, 4)] m M')
          by (eapply agree_out_weaken; [exact AG|]; intros z Hz; cbn [in_franges] in *; lia).
        assert (C32 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs M' (S + 32) 4 (u2_avail_out x)).
        { apply (cell_agree_out Segs6a.s6a_segs [(S + 8, 4)] m M' (S + 32) 4 (u2_avail_out x) AG);
            [intros z Hz Hin; cbn [in_franges] in Hin; change (Z.of_nat 4) with 4 in Hz; lia | lia | lia | exact CAO]. }
        assert (MM1 : u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) d s RNG LBL M').
        { apply (u2_mem_refillA x (u2_avail_in x) (u2_avail_out x) _ _ d s RNG LBL m M' BK MM AG2 GR);
            [rewrite EAI; exact C8 | rewrite EAO; exact C32]. }
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
        cbn [ms_regs MS] in RF1.
        apply (CALL ZcU2LoopA2.pcz_u2r2 M' R' (or_intror eq_refl) MM1).
        apply (rfull_getr_eqU R').
        all: first [ exact RF1 | exact R1 | exact R10 | exact R11 | (rewrite LN; exact R18)
                   | (rewrite ELF; (etransitivity; [apply KEEP; reflexivity | reflexivity])) | (etransitivity; [apply KEEP; reflexivity | reflexivity]) ].
      + (* avail_in <> 0: straight to site 1 *)
        destruct (SU.u2_ai_nz x AIN) as (EAI & ELN).
        assert (AIP : 0 < u2_avail_in x < 2 ^ 31) by (clear - AIR AIN; lia).
        destruct (@ZcU2LoopA2.u2_head_s1 (OP.mkFP FR fc) RNG m
                    (u2R ra (u2_len x) (u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6) S (u2_avail_in x)
                    eq_refl S1 S2 S3 AIP CAI RS)
          as (R' & MS1 & R1 & R10 & R11 & KEEP).
        rewrite !BK.mkst_MS in MS1.
        apply (implMDA_pre _ _ _ _ _ _ MS1).
        assert (MM1 : u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ai x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_ao x) d s RNG LBL m) by (rewrite EAI, EAO; exact MM).
        pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
        cbn [ms_regs MS] in RF1.
        apply (CALL ZcU2LoopA2.pcz_u2r1 m R' (or_introl eq_refl) MM1).
        apply (rfull_getr_eqU R').
        all: first [ exact RF1 | exact R1 | exact R10 | exact R11 | (rewrite ELN; (etransitivity; [apply KEEP; reflexivity | reflexivity]))
                   | (rewrite ELF; (etransitivity; [apply KEEP; reflexivity | reflexivity])) | (etransitivity; [apply KEEP; reflexivity | reflexivity]) ].
  Qed.

  (** the loop's exit (+0x428, a0 = the code) for the final state *)
  Definition u2_XA (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) : Prop :=
    forall (y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st) (d1 : DS) (s1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LBL1 : list ablk3) (m' : mem) (FR' : bvmap 5 word)
           (fc' : bv 32) (ra' q0 q1 q2 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 : word),
      u2_bk y -> u2_mdl y -> t0 + 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d1 <= t0 + 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err y <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err y < 2^31 ->
      u2_memA y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_in y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out y) d1 s1 RNG1 LBL1 m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk => REST hk y) d1) s1 Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (u2R ra' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_len y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_left y) q0 q1 q2 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_err y)) a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6)
            FR' (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2LoopA2.pcz_u2exit) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** ** The loop, by the fuel: each Z_OK pass lowers the measure (INF_STUCK's progress conjunct, in u2_step) *)
  Lemma u2_loopA : forall (k : nat) (Q : B * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop) (n : Z) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2st)
      (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LBL : list ablk3) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 : word),
    u2M x < n -> n <= Z.of_nat k -> u2_bk x -> u2_prime x -> u2_mdl x -> u2_tk x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    u2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_in x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_avail_out x) d s RNG LBL m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> u2_XA Q ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LiftU.u2_m B REST inb n x) d) s Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (u2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_len x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Uncompr.u2_left x) q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6) FR (wz (u2_pcA x)) fc None m
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof using CARI H_ALU H_CF H_DL H_DSTF H_F H_FA H_FAKE H_HCI H_IMG1 H_INB H_INL H_M1S H_OUT H_OUTB H_OUTL H_RESV H_RNG H_SC H_SLF H_SLO H_SMF H_SRC H_SRCB H_SRCO H_T0 H_TP H_UCH IMG_FACTS IMG_FRAME IMG_TREES INF RU STUCK TOTI UIINF.
    induction k as [|k IH]; intros Q n x d s RNG LBL m FR fc ra q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6
                                   HM HK BK PU MDL TK MM FRM KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold SU.u2M in HM. clear - HM HK B2 B3 B5 B6. lia.
    - assert (NPOS : 0 < n).
      { pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold SU.u2M in HM. clear - HM B2 B3 B5 B6. lia. }
      apply (u2_passA Q n x d s RNG LBL m FR fc ra q0 q1 q2 a0 a1 a2 a3 a4 a5 a6 a7 q3 q4 q5 q6 NPOS BK PU MDL TK MM FRM).
      intros ar d1 s1 RNG1 LBL1 m' FR' fc' ra' c0 c1 c2 e0 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6 BK' MDL' DB MM' FRM' RC.
      split.
      + intros E TKn PRn Mn.
        assert (HM' : u2M (NX x ar) < n - 1) by (clear - Mn HM; lia).
        assert (HK' : n - 1 <= Z.of_nat k) by (clear - HK; lia).
        exact (IH Q (n - 1) (NX x ar) d1 s1 RNG1 LBL1 m' FR' fc' ra' c0 c1 c2 e0 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6
                  HM' HK' BK' PRn MDL' TKn MM' FRM' KX).
      + intros E.
        exact (KX (NX x ar) d1 s1 RNG1 LBL1 m' FR' fc' ra' c0 c1 c2 e1 e2 e3 e4 e5 e6 e7 c3 c4 c5 c6
                  BK' MDL' DB E RC MM' FRM').
  Qed.
End U2A.
