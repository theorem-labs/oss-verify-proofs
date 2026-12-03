(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2LoopA3.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   CHANGES: AddrAU.o_z_stream__<f> -> AddrAUo.o_z_stream__<f> (           's GAP-1 ruling: the AU home of the
   z_stream field offsets; the same values). Retarget: no image literal. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 1 full-path use(s) of shared modules that leave the cone written at the twin's path, 9 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                     (md5         ) with the patch list                             (2 patches). compress2's deflate loop at zlib's own hooks on the both image (c2_bookA, c2_memA, the refills, c2_callA, c2_retA, c2_passA, c2_loopA: compositions over my laid both loop walks and the deflate hook statement, a Section hypothesis as the template has it): the template's text but for its Requires; one doubled name (cell) written whole inside two proof bodies. *)
(* unit-d            (ZC on ASan, W1 loop part 1): compress2's deflate loop on the dsl ASan image, the twin of
   DU/Zc/ZcC2LoopU over the ASan heap interface. The memory at a pass boundary ([c2_memA]) is the stream's
   representation at the zc hooks, its cursors, the output so far and the room after it, the machine and heap facts a
   deflate call (W4, ZcDeflStmtA.deflate_hkA) takes, and how the memory stands to the loop's entry memory [m1]: it agrees
   outside [WL] (the z_stream, the stream's blocks, the destination, deflate's stack window, the fake region) and keeps
   the heap list's blocks outside [WLk] (FrameA.fk_keep_out), so every other fact of [m1] is read back at the end.
   This part: the bookkeeping (U's c2_book / c2_refill), the invariant, and the invariant across compress2's own cursor
   refills. NEW.
   r1 (            , zc item 1,          ): the deflate call is W4's deflate_hkA r1 (ZdDeflW4A.deflate_hkA1, which
   ZcDeflA1.deflate_hkA1_zc proves at HKA_ZC). Its extra premises come from four new Section hypotheses: lb_ablk
   (H_LBA), the source's and the destination's heap blocks (H_SB / H_DB, compress2_stmtA's zc_cbufsA r3) and the
   z_stream's slice at the entry memory (H_SLZ, kept to every pass by c2_memA's fk_keep_out; ZcDeflA1K). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2CurA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2LoopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2LoopA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2EntA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateDeqCore DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2LoopU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflA1K.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FakeOkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module LU := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcC2LoopU.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).

(** an agreement / a keep, extended by a later one inside it *)
Lemma agree_trans_sub : forall W1 W2 (m a b : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W1 m a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W2 a b ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges W2 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges W1 x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W1 m b.
Proof. intros W1 W2 m a b A1 A2 S x Hx. rewrite (A2 x (fun H => Hx (S _ H))). exact (A1 x Hx). Qed.

Lemma fk_trans_sub : forall W1 W2 LB (m a b : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out W1 LB m a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out W2 LB a b ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges W2 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges W1 x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out W1 LB m b.
Proof.
  intros W1 W2 LB m a b K1 K2 S x Hx HW HB. rewrite (K2 x Hx (fun H => HW (S _ H)) HB). exact (K1 x Hx HW HB).
Qed.

Lemma fk_of_agree : forall W LB (m m' : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out W LB m m'.
Proof.
  intros W LB m m' A x Hx HW _. apply A.
  change (Z_to_bv 64 x) with (zw x). rewrite u_zw_small by exact Hx. exact HW.
Qed.

Lemma zlength_appA {T} (l1 l2 : list T) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (l1 ++ l2) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma in_franges_app_l : forall (A B : list (Z * Z)) x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges A x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (A ++ B) x.
Proof. intros A B x H. apply ZcC2TopA0.in_franges_appZ. left. exact H. Qed.

(** a full register file is the mkR of its 31 reads *)
Lemma rfull_getr_eq : forall (R : bvmap 5 word) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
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

(** a machine prefix before an event *)
Lemma evtF_pre : forall RNG (Q : machine_state -> Prop) ms ms', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG ms ms' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q ms' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q ms.
Proof. intros RNG Q ms ms' H (ms2 & H2 & HQ). exists ms2. split; [eapply mstepsF_trans; [exact H| exact H2]| exact HQ]. Qed.

Section C2A.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Hypothesis DEF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.deflate_hkA1 AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC.
  (* FrameShA r3's frame_hb_a (                ), until it lands *)
  Hypothesis HHB : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= A.

  Variables (inb : list Z) (src dst dl dlc : Z) (L : AB.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
            (LBk : list AB.ablock) (NL : list ablk3) (BL : N -> option ablk3)
            (F FA SP lo level : Z) (gp tp : word) (m1 : mem).

  (** what the loop may write: the z_stream, the stream's blocks, the destination, deflate's stack window, the fake
      region; and the part of it inside live blocks *)
  Definition WLk : list (Z * Z) :=
    (F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL ++ [(dst, dl)].
  Definition WL : list (Z * Z) := WLk ++ [(FA - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A)] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L.

  (* the stream's blocks are the library's new blocks, live in the heap list; the z_stream in the fake frame *)
  Hypothesis H_BL : forall b blk, BL b = Some blk -> In blk NL.
  Hypothesis H_NLk : forall blk, In blk NL -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk.
  Hypothesis H_FK : In (FKBo 2 F) LBk.
  (* the frame and the stack *)
  Hypothesis H_F : 0 < F /\ F mod 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F /\ F + 256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ AB.al_fake L <= F
                   /\ F + 256 <= AB.al_fake L + AF.FAKESZ.
  Hypothesis H_FA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo /\ lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A <= FA /\ FA mod 32 = 0
                    /\ FA + 160 <= SP /\ SP <= AB.al_top L /\ AB.al_top L <= 2 ^ 47.
  (* the buffers *)
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_BUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb < 2 ^ 31 /\ 0 < src /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= src - 1 /\ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= lo
                     /\ 0 <= dl < 2 ^ 31 /\ 0 < dst /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= dst - 1 /\ dst + dl <= lo.
  Hypothesis H_SRCW : forall a, src - 1 <= a < src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges WL a.
  Hypothesis H_DSTW : forall a, dst - 1 <= a < dst + dl ->
    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) a
    /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) a /\ ~ (src - 1 <= a < src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb).
  Hypothesis H_SLS : forall mc, AHEAPa L RNG st LBk mc -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG mc src (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb).
  Hypothesis H_SLD : forall mc, AHEAPa L RNG st LBk mc -> 0 < dl -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG mc dst dl.
  (* r1: deflate_hkA r1's premises at each call (lb_ablk; F3 / F6 / F7 from the buffers' heap blocks; F5 from the
     z_stream's slice at the entry memory) *)
  Hypothesis H_LBA : forall b, In b LBk -> AB.ablk (AB.ab_addr b) (AB.ab_addr b + AB.ab_size b).
  Hypothesis H_SB : exists p A n, In (AB.mkABlock (AB.ABHeap p) A n) LBk /\ A <= src - 1 /\ src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb <= A + n.
  Hypothesis H_DB : exists p A n, In (AB.mkABlock (AB.ABHeap p) A n) LBk /\ A <= dst - 1 /\ dst + dl <= A + n.
  Hypothesis H_SLZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m1 (F + 32) 112.
  (* the fake region, the footprint *)
  Hypothesis H_FAKE : AF.afake_rng L RNG /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0.
  Hypothesis H_RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (AB.al_top L - lo)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (AB.al_top L) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
  (* the entry memory's facts the loop reads back *)
  Hypothesis H_M1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 src (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes inb) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A
                    /\ (forall x : word, F <= bv_unsigned x < F + 256 -> m1 x <> None).

  (** the bookkeeping across passes (U's c2_book) *)
  Definition c2_bookA (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) : Prop :=
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_in_pos x /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_in_pos x + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (LU.c2_out x) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x = dl
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x = 0) /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x = 0)
    /\ Forall (fun b => 0 <= b < 256) (LU.c2_out x).

  (** the memory at a pass boundary; [ai] / [ao] the cursor cells' avail values *)
  Definition c2_memA (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) (ai ao : Z) (mc : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_hdr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.HKA_ZC)
      mc BL (fun _ => None) (F + 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_z x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.zs_cursorsA mc (F + 32) (src + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_in_pos x) ai (dst + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (LU.c2_out x)) ao
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc dst [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length (LU.c2_out x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (LU.c2_out x))]
    /\ (exists junk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc (dst + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (LU.c2_out x)) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (dl - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (LU.c2_out x))) junk])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc lo FA
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mc FA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk mc
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 mc
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out WL m1 mc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out WLk LBk m1 mc /\ (forall x : word, m1 x <> None -> mc x <> None).

  (** the refills, from the bookkeeping (U's c2_refill) *)
  Lemma c2_refillA : forall x, c2_bookA x ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_in_pos x + LU.c2_ai x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb /\ LU.c2_ao x = dl - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (LU.c2_out x) /\ LU.c2_lf x = 0
    /\ LU.c2_sl x = 0 /\ LU.c2_fl x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_FINISH /\ 0 <= LU.c2_ai x /\ 0 <= LU.c2_ao x.
  Proof.
    intros x (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    pose proof H_BUF as (HL & _ & _ & _ & HD & _).
    assert (ZO : 0 <= zlength (LU.c2_out x)) by (unfold zlength; lia).
    assert (AIq : LU.c2_ai x = zlength inb - c2_in_pos x /\ LU.c2_sl x = 0).
    { unfold LU.c2_sl, LU.c2_ai. destruct (c2_avail_in x =? 0) eqn:EI; cbv iota.
      - apply Z.eqb_eq in EI. destruct (C2_MAX <? c2_sourceLen x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold C2_MAX in LT. lia.
        + lia.
      - apply Z.eqb_neq in EI. destruct B9 as [B9|B9]; [contradiction| lia]. }
    assert (AO : LU.c2_ao x = dl - zlength (LU.c2_out x) /\ LU.c2_lf x = 0).
    { unfold LU.c2_lf, LU.c2_ao. destruct (c2_avail_out x =? 0) eqn:EO; cbv iota.
      - apply Z.eqb_eq in EO. destruct (C2_MAX <? c2_left x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold C2_MAX in LT. lia.
        + lia.
      - apply Z.eqb_neq in EO. destruct B8 as [B8|B8]; [contradiction| lia]. }
    destruct AIq as [AIe SL]. destruct AO as [AOe LF].
    assert (FL : LU.c2_fl x = Z_FINISH) by (unfold LU.c2_fl; rewrite SL; reflexivity).
    repeat split; lia.
  Qed.

  Lemma c2_ao_nzA : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x <> 0 -> LU.c2_ao x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x /\ LU.c2_lf x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x.
  Proof. intros x H. unfold LU.c2_ao, LU.c2_lf. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma c2_ai_nzA : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x <> 0 -> LU.c2_ai x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x /\ LU.c2_sl x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x.
  Proof. intros x H. unfold LU.c2_ai, LU.c2_sl. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma c2_ao_zA : forall x, c2_bookA x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x = 0 -> LU.c2_ao x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x /\ LU.c2_lf x = 0.
  Proof.
    intros x (_ & _ & _ & _ & B5 & B6 & B7 & _) H. pose proof H_BUF as (_ & _ & _ & _ & HD & _).
    assert (ZO : 0 <= zlength (LU.c2_out x)) by (clear; unfold zlength; lia).
    unfold LU.c2_lf, LU.c2_ao. rewrite H. change (0 =? 0) with true. cbv iota.
    destruct (C2_MAX <? c2_left x) eqn:LT; [apply Z.ltb_lt in LT; unfold C2_MAX in LT; lia|].
    split; [reflexivity| ring].
  Qed.

  Lemma c2_ai_zA : forall x, c2_bookA x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x = 0 -> LU.c2_ai x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x /\ LU.c2_sl x = 0.
  Proof.
    intros x (B1 & B2 & B3 & B4 & _) H. pose proof H_BUF as (HL & _).
    unfold LU.c2_sl, LU.c2_ai. rewrite H. change (0 =? 0) with true. cbv iota.
    destruct (C2_MAX <? c2_sourceLen x) eqn:LT; [apply Z.ltb_lt in LT; unfold C2_MAX in LT; lia|].
    split; [reflexivity| ring].
  Qed.

  (** the invariant across compress2's own cursor writes ([S + 8, S + 12) and [S + 32, S + 36)) *)
  Lemma c2_mem_refillA : forall x ai ao ai' ao' (mc mc' : mem),
    c2_bookA x -> c2_memA x ai ao mc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F + 32 + 8, 4); (F + 32 + 32, 4)] mc mc' -> (forall y : word, mc y <> None -> mc' y <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mc' (F + 32 + 8) 4 ai' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mc' (F + 32 + 32) 4 ao' ->
    c2_memA x ai' ao' mc'.
  Proof.
    intros x ai ao ai' ao' mc mc' BK MM AG G CI CO.
    pose proof BK as (_ & _ & _ & _ & B5 & B6 & B7 & _).
    pose proof (ZIface.zlength_nonneg (LU.c2_out x)) as ZO.
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    pose proof H_FA as (ATL & HHI & LOD & FA32 & FASP & SPT & T47).
    pose proof H_BUF as (_ & _ & _ & _ & HD & HD0 & HDI & HDL).
    pose proof H_FAKE as (_ & AMF & _). pose proof H_M1 as (_ & _ & FM1).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    destruct MM as (SR & GZ & (Q1 & Q2 & Q3 & Q4) & OUT & (junk & ROOM) & MI & RT & STK & SZ & HP & TT & DC & CK
                    & AW & FK & GR).
    assert (WM : wmono psegs mc mc') by exact (ShadowKitA.wmono_grow psegs mc mc' G).
    assert (MU : munch [(F + 32 + 8, F + 32 + 8 + 4); (F + 32 + 32, F + 32 + 32 + 4)] mc mc')
      by exact (A_zallocA.agree_out_munch _ _ _ AG).
    assert (T : forall A cs, rw_cells psegs mc A cs ->
                  (forall z, A <= z < A + Z.of_nat (Cells.cells_size cs) ->
                     ~ (F + 32 + 8 <= z < F + 32 + 12) /\ ~ (F + 32 + 32 <= z < F + 32 + 36)) ->
                  rw_cells psegs mc' A cs).
    { intros A cs H HA. apply (ShadowKitA.rw_cells_agree psegs _ mc mc' A cs H AG).
      intros z Hz Hin. cbn [in_franges] in Hin. destruct (HA z Hz) as [N1 N2]. lia. }
    assert (OUTW : forall a, dst - 1 <= a < dst + dl -> ~ (F + 32 <= a < F + 32 + 112)).
    { intros a Ha. destruct (H_DSTW a Ha) as (N1 & _). intros Hs. apply N1. cbn [in_franges]. left. exact Hs. }
    (* the new cursors *)
    assert (C2' : rw_cells psegs mc' (F + 32 + AddrAUo.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai')]).
    { change (F + 32 + AddrAUo.o_z_stream__avail_in) with (F + 32 + 8).
      exact (ZdDeflRepA.rw4_of_cellA mc mc' _ ai' _ Q2 WM CI). }
    assert (C4' : rw_cells psegs mc' (F + 32 + AddrAUo.o_z_stream__avail_out) [C4 (Z_to_bv 64 ao')]).
    { change (F + 32 + AddrAUo.o_z_stream__avail_out) with (F + 32 + 32).
      exact (ZdDeflRepA.rw4_of_cellA mc mc' _ ao' _ Q4 WM CO). }
    assert (CUR' : ZdDeflRepA.zs_cursorsA mc' (F + 32) (src + c2_in_pos x) ai' (dst + zlength (LU.c2_out x)) ao').
    { split; [| split; [exact C2'| split; [| exact C4']]].
      - apply T; [exact Q1| intros z Hz; cbn in Hz; lia].
      - apply T; [exact Q3| intros z Hz; cbn in Hz; lia]. }
    assert (WMAP : forall y : word, in_franges [(F + 32 + 8, 4); (F + 32 + 32, 4)] (bv_unsigned y) -> mc y <> None).
    { intros y Hy. apply GR, FM1. cbn [in_franges] in Hy. lia. }
    assert (ISO : ZcC2KeepA.img_sh_out [(F + 32 + 8, 4); (F + 32 + 32, 4)]).
    { intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin AMF FL1 FL2 FI.
      unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ in *. rewrite Z.shiftr_div_pow2 in Hz by lia.
      change (2 ^ 3) with 8 in Hz. lia. }
    unfold c2_memA.
    split.
    { apply (ZcC2CurA.srep_cursA _ _ _ mc mc' _ _ _ _ _ _ (src + c2_in_pos x) ai' (dst + zlength (LU.c2_out x)) ao' SR MU WM).
      - repeat constructor; unfold ZcC2CurA.curz; cbn [fst snd]; lia.
      - unfold amem_rng, AF.FAKESZ in *. lia.
      - exact CUR'. }
    split; [exact GZ|]. split; [exact CUR'|].
    split.
    { apply T; [exact OUT|]. intros z Hz. cbn [Cells.cells_size Cells.csize] in Hz.
      pose proof (OUTW z ltac:(unfold zlength in *; lia)). lia. }
    split.
    { exists junk. apply T; [exact ROOM|]. intros z Hz. cbn [Cells.cells_size Cells.csize] in Hz.
      rewrite Nat.add_0_r, Z2Nat.id in Hz by lia. pose proof (OUTW z ltac:(lia)). lia. }
    split; [exact (IbRt6a.mem_inv_agree _ mc mc' AG WMAP MI)|].
    split.
    { apply (IbRt6a.rt_cellsA_agree _ mc mc' AG); [| exact RT]. intros z Hz Hin. cbn [in_franges] in Hin. lia. }
    split.
    { apply (ZcC2KeepA.stk_keep_pw mc mc' lo FA STK); [unfold HIGHMEM_LO in HHI; lia|].
      intros y Hy. apply AG. cbn [in_franges]. lia. }
    split.
    { unfold stk_shz0 in *. apply (ShadowE1.shz0_agree _ _ mc mc' _ _ AG); [| exact SZ].
      intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin AMF FL1 FL2 LOD HHI FASP SPT T47.
      unfold amem_rng, nshz, shadow_of, SHB, HIGHMEM_LO, AF.FAKESZ, ZcDeflStmtA.DEFL_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 in Hz by lia. change (2 ^ 3) with 8 in Hz. Z.div_mod_to_equations. lia. }
    assert (HP' : AHEAPa L RNG st LBk mc').
    { apply (AM.AI_frame AI L RNG st LBk mc mc' _ HP MU WM).
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; right; left; exists (FKBo 2 F); (split; [exact H_FK|]);
        cbn [AB.ab_addr AB.ab_size]; change (AF.fk_fsize 2) with 256; lia. }
    split; [exact HP'|].
    split; [exact (ZcC2KeepA.trees_tab_agreeA _ mc mc' AG ISO TT)|].
    split.
    { pose proof DC as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HP')|].
      eapply (ZcC2KeepA.img_shz0_agree _ mc mc'); [exact AG| exact ISO| vm_compute; discriminate| reflexivity
                                                 | vm_compute; discriminate| exact DCS]. }
    split; [exact (ZcC2KeepA.ck_tabs_agreeA _ mc mc' AG ISO CK)|].
    assert (SUB : forall z, in_franges [(F + 32 + 8, 4); (F + 32 + 32, 4)] z -> in_franges WLk z).
    { intros z Hz. cbn [in_franges] in Hz. unfold WLk. cbn [in_franges app]. left. lia. }
    split.
    { apply (agree_trans_sub WL _ m1 mc mc' AW AG). intros z Hz. unfold WL. apply in_franges_app_l. exact (SUB z Hz). }
    split; [exact (fk_trans_sub WLk _ LBk m1 mc mc' FK (fk_of_agree _ LBk mc mc' AG) SUB)|].
    intros y Hy. exact (G y (GR y Hy)).
  Qed.

  (** compress2's register file in the loop: s0 = SP, s1 = FA, s2 / s10 = F, s3 = dlc, s4 = sourceLen, s5 = left,
      s6 = MAX, s7 = level, s8 = the stream, s9 = F's shadow, s11 = *destLen's shadow byte *)
  Definition c2R (ra : word) (sl lf : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) : bvmap 5 word :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA) gp tp t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA) a0 a1 a2 a3 a4 a5 a6 a7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dlc) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sl) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lf)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA1.C2MAXZ) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw level) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dlc / 2 ^ 3 + 2147450880))
        t3 t4 t5 t6.

  Lemma slice_subA : forall (m : mem) A k A' k', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m A' k'.
  Proof. intros m A k A' k' H H1 H2 P n HP HPn Hn. apply H; lia. Qed.

  (** the stream's ranges lie in the loop's write set *)
  Lemma strm_in_WLk : forall ds z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcDeflStmtA.strm_rngsA BL (F + 32) ds) z ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) z.
  Proof.
    intros ds z H. unfold ZcDeflStmtA.strm_rngsA in H. cbn [in_franges] in H |- *. destruct H as [H|H]; [left; exact H|].
    right. induction (LibRepA.def_blksA ds) as [|b bs IH]; cbn [flat_map in_franges] in H; [destruct H|].
    rewrite ZcC2TopA0.in_franges_appZ in H. destruct H as [H|H]; [| exact (IH H)].
    destruct (BL b) as [blk|] eqn:EB; cbn [in_franges] in H; [| destruct H].
    destruct H as [H|[]]. pose proof (H_BL b blk EB) as IN.
    clear - IN H. induction NL as [|blk' NL' IHN]; [destruct IN|].
    destruct IN as [<-|IN]; cbn [map in_franges]; [left; exact H| right; exact (IHN IN)].
  Qed.

  (** r1: the loop's write set inside the live blocks misses the shadow band (the z_stream in the fake region, the
      stream's blocks and the destination in live blocks) *)
  Lemma WLk_out_shadow : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges WLk a.
  Proof.
    intros a Ha Hin. pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2). pose proof H_FAKE as (_ & AMF & _).
    unfold WLk in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin].
    { clear - Ha Hin AMF FL1 FL2. unfold amem_rng, SHB, HIGHMEM_LO, AF.FAKESZ in *. lia. }
    rewrite ZcC2TopA0.in_franges_appZ in Hin. destruct Hin as [Hin|Hin].
    - assert (EX : exists blk, In blk NL /\ snd (fst blk) <= a < snd (fst blk) + snd blk).
      { clear - Hin. induction NL as [|blk NL' IHN]; cbn [map in_franges] in Hin; [destruct Hin|].
        destruct Hin as [Hin|Hin]; [exists blk; split; [left; reflexivity| exact Hin]|].
        destruct (IHN Hin) as (b & Hb & Hr). exists b. split; [right; exact Hb| exact Hr]. }
      destruct EX as (blk & Hb & Hr). pose proof (H_LBA _ (H_NLk _ Hb)) as AB1.
      destruct blk as [[p A] n]. cbn [to_ablock AB.ab_addr AB.ab_size fst snd] in AB1, Hr.
      exact (ZcDeflA1K.ablk_out_shadowZ _ _ _ AB1 Ha Hr).
    - cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      pose proof H_DB as (p & A & n & IN & D1 & D2). pose proof (H_LBA _ IN) as AB1.
      cbn [AB.ab_addr AB.ab_size] in AB1. apply (ZcDeflA1K.ablk_out_shadowZ _ _ _ AB1 Ha). lia.
  Qed.

  (** ** One deflate call of the loop: from deflate's entry (the pass's refills done) to its return, with the next pass
      boundary's facts *)
  Lemma c2_callA : forall (Q : machine_state -> Prop) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) (mc : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    c2_bookA x -> c2_memA x (LU.c2_ai x) (LU.c2_ao x) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.dslp_window_bad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) = false ->
    bv_unsigned ra mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> tp = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    (forall (mc' : mem) (FR' : bvmap 5 word) (fc' : bv 32) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       c2_bookA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x) ->
       c2_memA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x)) mc' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x) < 2^31 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra 0 0 t0' t1' t2' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x))) a1' a2' a3' a4' a5' a6' a7'
                               t3' t4' t5' t6') FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None mc' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra 0 0 t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (LU.c2_fl x)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate) fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q x mc FR fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 BK MM WB RAE FRM TP K.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2).
    pose proof H_FA as (ATL & HHI & LOD & FA32 & FASP & SPT & T47).
    pose proof H_BUF as (HL & HS0 & HSI & HSL & HD & HD0 & HDI & HDL).
    pose proof H_FAKE as (RFK & AMF & AF8). pose proof H_RNG as (RLO & RLS & RIM & RIS).
    pose proof H_M1 as (INB1 & SHW1 & FM1).
    unfold ZcDeflStmtA.DEFL_STACK_A in LOD.
    destruct (c2_refillA x BK) as (RI & RO & RLF & RSL & RFL & AI0 & AO0).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    pose proof (ZIface.zlength_nonneg (LU.c2_out x)) as ZO.
    destruct MM as (SR & GZ & CUR & OPRE & (junk & OROOM) & MI & RT & STK & SZ & HP & TT & DC & CK & AW & FK & GR).
    assert (UFA : bv_unsigned (zw FA) = FA) by (apply u_zw_small; clear - FASP SPT T47 LOD ATL ALo; lia).
    (* the call's input: the rest of the source *)
    set (cin := zfirstn (LU.c2_ai x) (zskipn (c2_in_pos x) inb)).
    assert (LCIN : zlength cin = LU.c2_ai x).
    { subst cin. clear - RI B1 B4 AI0. unfold zfirstn, zskipn, zlength in *. rewrite length_firstn, length_skipn. lia. }
    assert (CINB : cin = zskipn (c2_in_pos x) inb).
    { subst cin. unfold zfirstn, zskipn. apply firstn_all2. rewrite length_skipn. clear - RI B1 B4 AI0.
      unfold zlength in *. lia. }
    assert (INB : bytes_at psegs mc src (Stdio.to_bytes inb)).
    { eapply (ShadowKitA.bytes_at_agree psegs _ m1 mc); [exact INB1| exact AW|].
      intros i Hi. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi. apply H_SRCW. unfold zlength. lia. }
    assert (BIN : bytes_at psegs mc (src + c2_in_pos x) (Stdio.to_bytes cin)).
    { rewrite CINB. unfold zskipn, Stdio.to_bytes. pose proof INB as X. unfold Stdio.to_bytes in X.
      rewrite <- (firstn_skipn (Z.to_nat (c2_in_pos x)) inb), map_app in X.
      apply (proj1 (Mem.bytes_at_app psegs _ _ _ _)) in X. destruct X as [_ X].
      rewrite length_map, length_firstn in X.
      replace (src + c2_in_pos x) with (src + Z.of_nat (Nat.min (Z.to_nat (c2_in_pos x)) (length inb))); [exact X|].
      clear - B1 B4 RI AI0. unfold zlength in *. lia. }
    assert (CBY : Forall (fun b => 0 <= b < 256) cin).
    { rewrite CINB. unfold zskipn. apply LU.Forall_skipn_c2. exact H_INB. }
    assert (CLEN : zlength cin < 2 ^ 31) by (rewrite LCIN; clear - RI B1 AI0 HL; lia).
    (* the deflate call (W4) *)
    pose proof (DEF L RNG st LBk mc BL (fun _ => None) FR fc ra (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) a2 a3 a4 a5 a6 a7
                  (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F))
                  (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 lo (F + 32) (LU.c2_fl x) (src + c2_in_pos x)
                  (dst + zlength (LU.c2_out x)) (LU.c2_ao x) cin (c2_z x) (c2_s x) junk) as D.
    rewrite UFA in D.
    assert (STRM_WL : forall ds z, in_franges (ZcDeflStmtA.strm_rngsA BL (F + 32) ds) z -> in_franges WL z).
    { intros ds z H. pose proof (strm_in_WLk ds z H) as H'. unfold WL, WLk. apply in_franges_app_l.
      cbn [in_franges] in H' |- *. destruct H' as [H'|H']; [left; exact H'| right; apply in_franges_app_l; exact H']. }
    assert (FAKE_WL : forall z, in_franges (FrameA.fake_out L) z -> in_franges WL z).
    { intros z H. unfold WL. apply ZcC2TopA0.in_franges_appZ. right. apply ZcC2TopA0.in_franges_appZ. right. exact H. }
    specialize (D SR GZ (fun b blk _ Hb => H_NLk _ (H_BL _ _ Hb))
                  ltac:(exists (FKBo 2 F); split; [exact H_FK|]; cbn [AB.ab_addr AB.ab_size];
                        change (AF.fk_fsize 2) with 256; clear - F0; lia)
                  HP H_LBA RFK AMF AF8 MI RT STK ATL ltac:(unfold ZcDeflStmtA.DEFL_STACK_A; lia) ltac:(clear - FASP SPT; lia)
                  ltac:(clear - FA32; Z.div_mod_to_equations; lia) SZ
                  ltac:(unfold ShadowWrA.stk_shw in *; exact (IbRt6a.shw_grow m1 mc _ _ GR SHW1))
                  TP RAE FRM TT DC CK ltac:(clear - FI; lia) ltac:(clear - FT ATL; lia)).
    assert (SPL : Forall (fun r => fst r + snd r <= lo \/ FA <= fst r) (ZcDeflStmtA.strm_rngsA BL (F + 32) (c2_s x))).
    { unfold ZcDeflStmtA.strm_rngsA. apply Forall_cons; [cbn [fst snd]; left; clear - FT ATL; lia|].
      apply Forall_forall. intros r Hr. apply in_flat_map in Hr. destruct Hr as (b & _ & Hr).
      destruct (BL b) as [blk|] eqn:EB; [| destruct Hr]. destruct Hr as [<-|[]].
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HP (H_NLk _ (H_BL _ _ EB))) as (_ & _ & BB).
      destruct blk as [[p A] n]. cbn in BB |- *. left. clear - BB ATL. lia. }
    specialize (D SPL ltac:(rewrite LCIN; exact CUR) BIN CBY CLEN ltac:(rewrite RO; exact OROOM)
                  ltac:(rewrite RO; clear - ZO B5 B6 B7 HD; lia) ltac:(clear - HS0 B1; lia) ltac:(clear - HD0 ZO; lia)
                  ltac:(clear - HSI B1; lia) ltac:(clear - HDI ZO; lia)
                  ltac:(rewrite LCIN; clear - RI B1 AI0 HSL LOD FASP SPT T47; lia)
                  ltac:(rewrite RO; clear - ZO B5 B6 B7 HDL LOD FASP SPT T47; lia)
                  ltac:(right; rewrite LCIN; clear - RI B1 AI0 HSL; lia)
                  ltac:(right; rewrite RO; clear - ZO HDL; lia)).
    (* r1: the buffers' F6 / F7 from their heap blocks, the output's block (F3), the stream's blocks apart from the
       fake region and the z_stream in compress2's fake frame (F4), the z_stream's slice (F5) *)
    pose proof H_SB as (sp0 & sA & sn & SIN & SB1 & SB2).
    pose proof H_DB as (dp0 & dA & dn & DIN & DB1 & DB2).
    pose proof (ZIface.zlength_nonneg cin) as ZC.
    destruct (ZcDeflA1K.blk_bufZ AI L RNG st LBk mc sp0 sA sn src (zlength inb) (src + c2_in_pos x) (zlength cin)
                HP SIN SB1 SB2 ltac:(clear - B1 RI AI0; lia) ltac:(clear - B1; lia)
                ltac:(rewrite LCIN; clear - RI; lia) ZC) as (IRW & IWS & IRG).
    destruct (ZcDeflA1K.blk_bufZ AI L RNG st LBk mc dp0 dA dn dst dl (dst + zlength (LU.c2_out x)) (LU.c2_ao x)
                HP DIN DB1 DB2 ltac:(clear - HD; lia) ltac:(clear - ZO; lia)
                ltac:(rewrite RO; clear - ZO; lia) ltac:(rewrite RO; clear - ZO B5 B6 B7; lia)) as (ORW & OWS & ORG).
    assert (OLV : LU.c2_ao x = 0 \/ exists b, In b LBk /\ AB.ab_addr b <= dst + zlength (LU.c2_out x)
                    /\ dst + zlength (LU.c2_out x) + LU.c2_ao x <= AB.ab_addr b + AB.ab_size b).
    { right. exists (AB.mkABlock (AB.ABHeap dp0) dA dn). split; [exact DIN|]. cbn [AB.ab_addr AB.ab_size].
      rewrite RO. clear - DB1 DB2 ZO. lia. }
    assert (FKB : Forall (fun r => fst r + snd r <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= fst r)
                    (ZdDeflW4A.blk_rngsA BL (c2_s x))).
    { apply Forall_forall. intros r Hr. unfold ZdDeflW4A.blk_rngsA in Hr. apply in_flat_map in Hr.
      destruct Hr as (b & _ & Hr). destruct (BL b) as [blk|] eqn:EB; [| destruct Hr]. destruct Hr as [<-|[]].
      destruct blk as [[p A] n]. cbn [fst snd].
      exact (HHB L RNG st LBk mc p A n HP (H_NLk _ (H_BL _ _ EB))). }
    assert (FKV : FakeOkA.fake_okA L LBk (F + 32, 112)).
    { right. right. do 3 eexists. split; [exact H_FK|]. change (AF.fk_fsize 2) with 256. cbn [fst snd].
      clear - F64 FL1 FL2. repeat split; try lia. }
    assert (PSL : ZdStmtA.slice_okA RNG mc (F + 32) 112).
    { apply (ZcDeflA1K.slice_fkZ RNG m1 mc WLk LBk _ F _ (F + 32) 112 H_SLZ FK GR H_FK).
      - clear - F64. Z.div_mod_to_equations. lia.
      - lia.
      - change (AF.fk_fsize 2) with 256. lia.
      - exact WLk_out_shadow. }
    specialize (D ltac:(intros a Ha Hin; rewrite LCIN in Ha; apply (H_SRCW a ltac:(clear - Ha B1 RI AI0; lia));
                        exact (STRM_WL _ _ Hin))
                  ltac:(intros a Ha; rewrite RO in Ha; destruct (H_DSTW a ltac:(clear - Ha ZO B5 B6 B7; lia)) as (N1 & _ & N3);
                        split; [intros Hin; exact (N1 (strm_in_WLk _ _ Hin))| rewrite LCIN; intros Hin2; apply N3;
                        clear - Hin2 B1 RI AI0; lia])
                  ltac:(intros a Ha Hin; rewrite LCIN in Ha; apply (H_SRCW a ltac:(clear - Ha B1 RI AI0; lia));
                        exact (FAKE_WL _ Hin))
                  ltac:(intros a Ha; rewrite RO in Ha; destruct (H_DSTW a ltac:(clear - Ha ZO B5 B6 B7; lia)) as (_ & N2 & _);
                        exact N2)
                  ltac:(intros Hn; rewrite LCIN in Hn |- *; apply (slice_subA mc src (zlength inb));
                        [apply H_SLS; [exact HP| clear - Hn B1 RI AI0; lia]| clear - B1; lia| clear - RI; lia])
                  ltac:(intros Hn; rewrite RO in Hn |- *; apply (slice_subA mc dst dl);
                        [apply H_SLD; [exact HP| clear - Hn ZO; lia]| clear - ZO; lia| clear; lia])
                  IRW ORW IWS OWS IRG ORG PSL OLV FKB FKV
                  RLO RLS RIM RIS ltac:(rewrite RFL; unfold Z_FINISH, Z_NO_FLUSH, Z_BLOCK; lia) WB).
    eapply evtF_cut; [exact D|]. clear D. intros ms1 POST. revert POST.
    destruct (deflate_m (c2_s x) (mkZCall cin (LU.c2_ao x) (c2_z x)) (LU.c2_fl x)) as [s' r] eqn:EDM.
    intros POST. cbv beta iota in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                      & junk' & -> & FRM' & RCB & AG & FKO & GRw & MI' & RT' & ST' & SZ' & HP' & TT' & DC' & CK' & SR'
                      & GZ' & CUR2 & OUT2 & CONS & OLEN & OBY).
    (* the model's pass *)
    assert (EY : compress2_body inb x = mkC2 s' (zr_strm r) (LU.c2_lf x) (LU.c2_sl x) (c2_in_pos x + zr_consumed r)
                   (LU.c2_ai x - zr_consumed r) (LU.c2_ao x - zlength (zr_output r))
                   (List.rev_append (zr_output r) (c2_out_rev x)) (zr_rc r)).
    { rewrite LU.c2_body_eq. unfold LU.c2_zc. change (zfirstn (LU.c2_ai x) (zskipn (c2_in_pos x) inb)) with cin.
      rewrite EDM. reflexivity. }
    rewrite EY in K.
    pose proof (ZIface.zlength_nonneg (zr_output r)) as ZOO.
    rewrite LCIN in CONS, CUR2.
    refine (K m' FR' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' _ _ FRM' RCB).
    - unfold c2_bookA. rewrite LU.c2_out_step. cbn [c2_in_pos c2_avail_in c2_sourceLen c2_avail_out c2_left].
      rewrite RLF, RSL, zlength_appA.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      all: try (clear - B1 CONS RI RO OLEN ZO ZOO AI0 AO0; lia).
      apply Forall_app. split; [exact B10| exact OBY].
    - unfold c2_memA. rewrite LU.c2_out_step. cbn [c2_s c2_z c2_in_pos c2_avail_in c2_avail_out].
      rewrite zlength_appA.
      split; [exact SR'|]. split; [exact GZ'|].
      split; [rewrite !Z.add_assoc; exact CUR2|].
      assert (OPRE' : rw_cells psegs m' dst [CB (length (LU.c2_out x)) (Stdio.to_bytes (LU.c2_out x))]).
      { apply (ShadowKitA.rw_cells_agree psegs _ mc m' dst _ OPRE AG). intros z Hz Hin.
        cbn [Cells.cells_size Cells.csize] in Hz. rewrite Nat.add_0_r in Hz.
        assert (Hz' : dst <= z < dst + zlength (LU.c2_out x)) by (unfold zlength; lia).
        destruct (H_DSTW z ltac:(clear - Hz' ZO B5 B6 B7; lia)) as (N1 & N2 & _).
        rewrite ZcC2TopA0.in_franges_appZ in Hin. destruct Hin as [Hin|Hin]; [exact (N1 (strm_in_WLk _ _ Hin))|].
        rewrite ZcC2TopA0.in_franges_appZ in Hin. destruct Hin as [Hin|Hin]; [| exact (N2 Hin)].
        cbn [in_franges] in Hin. clear - Hin Hz' ZO B5 B6 B7 HDL LOD. unfold ZcDeflStmtA.DEFL_STACK_A in *. lia. }
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m' _ [_] [_])) in OUT2. destruct OUT2 as [O1 O2].
      cbn [Cells.cells_size Cells.csize] in O2.
      assert (OC : rw_cells psegs m' dst [CB (length (LU.c2_out x ++ zr_output r))
                                              (Stdio.to_bytes (LU.c2_out x ++ zr_output r))]).
      { assert (OC2 : rw_cells psegs m' dst ([CB (length (LU.c2_out x)) (Stdio.to_bytes (LU.c2_out x))]
                                              ++ [CB (length (zr_output r)) (Stdio.to_bytes (zr_output r))])).
        { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m' dst _ _)). split; [exact OPRE'|].
          cbn [Cells.cells_size Cells.csize].
          replace (dst + Z.of_nat (length (LU.c2_out x) + 0)) with (dst + zlength (LU.c2_out x))
            by (unfold zlength; rewrite Nat.add_0_r; ring).
          exact O1. }
        pose proof (rw_cells_merge psegs m' dst [] [CB (length (LU.c2_out x)) (Stdio.to_bytes (LU.c2_out x));
                                                    CB (length (zr_output r)) (Stdio.to_bytes (zr_output r))] [] OC2) as OM.
        cbn [app Cells.cells_size Cells.cells_bytes Cells.csize Cells.cbytes] in OM. rewrite Nat.add_0_r, app_nil_r in OM.
        unfold Stdio.to_bytes in OM |- *. rewrite length_app, map_app. exact OM. }
      split; [exact OC|].
      split.
      { exists junk'.
        replace (dst + (zlength (LU.c2_out x) + zlength (zr_output r)))
          with (dst + zlength (LU.c2_out x) + Z.of_nat (length (zr_output r) + 0)) by (unfold zlength; rewrite Nat.add_0_r; ring).
        replace (dl - (zlength (LU.c2_out x) + zlength (zr_output r))) with (LU.c2_ao x - zlength (zr_output r))
          by (rewrite RO; ring).
        exact O2. }
      split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'|]. split; [exact HP'|].
      split; [exact TT'|]. split; [exact DC'|]. split; [exact CK'|].
      split.
      { apply (agree_trans_sub WL _ m1 mc m' AW AG). intros z Hz.
        rewrite ZcC2TopA0.in_franges_appZ in Hz. destruct Hz as [Hz|Hz]; [exact (STRM_WL _ _ Hz)|].
        rewrite ZcC2TopA0.in_franges_appZ in Hz. destruct Hz as [Hz|Hz]; [| exact (FAKE_WL _ Hz)].
        cbn [in_franges] in Hz. unfold WL, WLk. destruct Hz as [Hz|[Hz|[]]].
        - apply in_franges_app_l. cbn [in_franges]. right. apply ZcC2TopA0.in_franges_appZ. right. cbn [in_franges].
          left. clear - Hz ZO RO B5 B6 B7. lia.
        - apply ZcC2TopA0.in_franges_appZ. right. cbn [in_franges app]. left. exact Hz. }
      split.
      { apply (fk_trans_sub WLk _ LBk m1 mc m' FK FKO). intros z Hz.
        rewrite ZcC2TopA0.in_franges_appZ in Hz. destruct Hz as [Hz|Hz].
        - pose proof (strm_in_WLk _ _ Hz) as H'. unfold WLk. cbn [in_franges] in H' |- *.
          destruct H' as [H'|H']; [left; exact H'| right; apply in_franges_app_l; exact H'].
        - cbn [in_franges] in Hz. unfold WLk. cbn [in_franges]. right. apply ZcC2TopA0.in_franges_appZ. right.
          cbn [in_franges]. left. destruct Hz as [Hz|[]]. clear - Hz ZO RO B5 B6 B7. lia. }
      intros y Hy. exact (GRw y (GR y Hy)).
  Qed.

  (** what follows a pass: the next pass on Z_OK, the exit otherwise *)
  Definition c2_KA (Q : machine_state -> Prop) (y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) : Prop :=
    forall (mc : mem) (FR : bvmap 5 word) (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      c2_bookA y -> c2_memA y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out y) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y < 2^31 ->
      bv_unsigned ra mod 2 = 0 ->
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left y) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) FR
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out y =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA1.pcz_c2out else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2head))
                            fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)))
      /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left y) t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y)) a1 a2 a3 a4 a5 a6 a7
                                    t3 t4 t5 t6) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2exit) fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))).

  Lemma rng_S40 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (F + 32) 40.
  Proof.
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2). pose proof H_FAKE as ((RF1 & _) & _).
    apply (rng_sub _ _ _ _ _ RF1); unfold AF.FAKESZ in *; lia.
  Qed.

  (** at a call site's return: deflate's code decides *)
  Lemma c2_retA : forall (Q : machine_state -> Prop) (y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) (mc : mem) (FR : bvmap 5 word) (fc : bv 32) (site : Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    (site = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2r1 \/ site = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2r2) ->
    c2_bookA y -> c2_memA y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out y) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen y = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left y = 0 -> c2_KA Q y ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw site) 0 0 t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw site) fc
                         None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q y mc FR fc site t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hsite BK MM FRM RC SL0 LF0 KY.
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2). pose proof (@ATOP_hi rc) as AHi.
    pose proof BK as (_ & _ & _ & _ & B5 & B6 & B7 & _). pose proof H_BUF as (_ & _ & _ & _ & HD & _).
    pose proof (ZIface.zlength_nonneg (LU.c2_out y)) as ZO.
    assert (RAE : bv_unsigned (zw site) mod 2 = 0) by (destruct Hsite as [-> | ->]; vm_compute; reflexivity).
    pose proof MM as (_ & _ & (_ & _ & _ & Q4) & _).
    pose proof (ZdDeflRepA.rw4_cellA mc _ _ Q4) as CAO.
    change (F + 32 + AddrAUo.o_z_stream__avail_out) with (F + 32 + 32) in CAO.
    assert (RF0 : RF.rfull (c2R (zw site) 0 0 t0 t1 t2 (zw (c2_err y)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6))
      by (unfold c2R; apply RF.rfull_mkR).
    destruct (Z.eq_dec (c2_err y) Z_OK) as [EOK|ENOK].
    - destruct (@ZcC2LoopA2.c2_ret_ok (OP.mkFP FR fc) RNG mc
                  (c2R (zw site) 0 0 t0 t1 t2 (zw (c2_err y)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) (F + 32) (c2_avail_out y) site
                  Hsite ltac:(rewrite EOK; reflexivity) eq_refl ltac:(clear - FI; lia) ltac:(clear - FT AHi; lia)
                  ltac:(clear - F64; Z.div_mod_to_equations; lia) ltac:(clear - B5 B6 B7 ZO HD; lia) CAO rng_S40)
        as (R' & MS1 & KEEP).
      rewrite !BK.mkst_MS in MS1. apply (evtF_pre _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eq R' (zw site) (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) (OP.getr R' 10) a1 a2 a3 a4 a5 a6 a7
                 (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F))
                 (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 RF1
                 (KEEP 1%bv eq_refl) (KEEP 2%bv eq_refl) (KEEP 3%bv eq_refl) (KEEP 4%bv eq_refl) (KEEP 5%bv eq_refl)
                 (KEEP 6%bv eq_refl) (KEEP 7%bv eq_refl) (KEEP 8%bv eq_refl) (KEEP 9%bv eq_refl) eq_refl
                 (KEEP 11%bv eq_refl) (KEEP 12%bv eq_refl) (KEEP 13%bv eq_refl) (KEEP 14%bv eq_refl) (KEEP 15%bv eq_refl)
                 (KEEP 16%bv eq_refl) (KEEP 17%bv eq_refl) (KEEP 18%bv eq_refl) (KEEP 19%bv eq_refl) (KEEP 20%bv eq_refl)
                 (KEEP 21%bv eq_refl) (KEEP 22%bv eq_refl) (KEEP 23%bv eq_refl) (KEEP 24%bv eq_refl) (KEEP 25%bv eq_refl)
                 (KEEP 26%bv eq_refl) (KEEP 27%bv eq_refl) (KEEP 28%bv eq_refl) (KEEP 29%bv eq_refl) (KEEP 30%bv eq_refl)
                 (KEEP 31%bv eq_refl)).
      destruct (KY mc FR fc (zw site) t0 t1 t2 (OP.getr R' 10) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 BK MM FRM RC RAE)
        as [KOK _].
      rewrite SL0, LF0 in KOK. exact (KOK EOK).
    - destruct (@ZcC2LoopA2.c2_ret_err (OP.mkFP FR fc) RNG mc
                  (c2R (zw site) 0 0 t0 t1 t2 (zw (c2_err y)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) (c2_err y mod 2 ^ 64) site
                  Hsite ltac:(rewrite zw_mod; reflexivity) ltac:(apply Z.mod_pos_bound; lia)
                  ltac:(clear - ENOK RC; unfold Z_OK in ENOK; Z.div_mod_to_equations; lia))
        as (R' & MS1 & KEEP).
      rewrite !BK.mkst_MS in MS1. apply (evtF_pre _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eq R' (zw site) (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) (zw (c2_err y)) a1 a2 a3 a4 a5 a6 a7
                 (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F))
                 (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 RF1
                 (KEEP 1%bv) (KEEP 2%bv) (KEEP 3%bv) (KEEP 4%bv) (KEEP 5%bv) (KEEP 6%bv) (KEEP 7%bv) (KEEP 8%bv)
                 (KEEP 9%bv) (KEEP 10%bv) (KEEP 11%bv) (KEEP 12%bv) (KEEP 13%bv) (KEEP 14%bv) (KEEP 15%bv) (KEEP 16%bv)
                 (KEEP 17%bv) (KEEP 18%bv) (KEEP 19%bv) (KEEP 20%bv) (KEEP 21%bv) (KEEP 22%bv) (KEEP 23%bv)
                 (KEEP 24%bv) (KEEP 25%bv) (KEEP 26%bv) (KEEP 27%bv) (KEEP 28%bv) (KEEP 29%bv) (KEEP 30%bv)
                 (KEEP 31%bv)).
      destruct (KY mc FR fc (zw site) t0 t1 t2 (zw (c2_err y)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 BK MM FRM RC RAE)
        as [_ KEX].
      rewrite SL0, LF0 in KEX. exact (KEX ENOK).
  Qed.

  (** a call from either site, then its return *)
  Lemma c2_to_callA : forall (Q : machine_state -> Prop) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) (mc : mem) (FR : bvmap 5 word) (fc : bv 32) (site : Z)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    (site = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2r1 \/ site = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2r2) ->
    c2_bookA x -> c2_memA x (LU.c2_ai x) (LU.c2_ao x) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.dslp_window_bad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    tp = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A -> c2_KA Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw site) 0 0 t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (LU.c2_fl x)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                         FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate) fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q x mc FR fc site t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hsite BK MM WB FRM TP KX.
    assert (RAE : bv_unsigned (zw site) mod 2 = 0) by (destruct Hsite as [-> | ->]; vm_compute; reflexivity).
    destruct (c2_refillA x BK) as (_ & _ & RLF & RSL & _).
    pose proof (LU.c2_y_regs inb x) as (YL & YS).
    apply (c2_callA Q x mc FR fc (zw site) t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 BK MM WB RAE FRM TP).
    intros mc' FR' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    replace (ret_pc (zw site)) with (zw site) by (destruct Hsite as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
    exact (c2_retA Q _ mc' FR' fc' site t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Hsite BK' MM' FRM' RC
             ltac:(rewrite YS; exact RSL) ltac:(rewrite YL; exact RLF) KX).
  Qed.

  (** one pass from the loop's two entry points: the refills the cursors need, the call, its return *)
  Lemma c2_passA : forall (Q : machine_state -> Prop) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) (mc : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    c2_bookA x -> c2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.dslp_window_bad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) = false ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> tp = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A -> c2_KA Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) FR
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA1.pcz_c2out else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2head))
                         fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros Q x mc FR fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 BK MM WB FRM TP KX.
    pose proof H_F as (F0 & F64 & FI & FT & FL1 & FL2). pose proof (@ATOP_hi rc) as AHi.
    pose proof H_BUF as (HL & _ & _ & _ & HD & _). pose proof H_M1 as (_ & _ & FM1).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    pose proof (ZIface.zlength_nonneg (LU.c2_out x)) as ZO.
    destruct (c2_refillA x BK) as (RI & RO & RLF & RSL & RFL & AI0 & AO0).
    pose proof MM as (_ & _ & (Q1 & Q2 & Q3 & Q4) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GR).
    assert (WS : forall y : word, F + 32 <= bv_unsigned y < F + 32 + 40 -> mc y <> None)
      by (intros y Hy; apply GR, FM1; lia).
    assert (RF0 : RF.rfull (c2R ra (c2_sourceLen x) (c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6))
      by (unfold c2R; apply RF.rfull_mkR).
    assert (S8 : (F + 32) mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
    pose proof (ZdDeflRepA.rw4_cellA mc _ _ Q2) as CAI.
    change (F + 32 + AddrAUo.o_z_stream__avail_in) with (F + 32 + 8) in CAI.
    pose proof (ZdDeflRepA.rw4_cellA mc _ _ Q4) as CAO.
    change (F + 32 + AddrAUo.o_z_stream__avail_out) with (F + 32 + 32) in CAO.
    assert (LR : 0 <= c2_left x < 2 ^ 31) by (clear - B5 B6 B7 ZO HD; lia).
    assert (SR : 0 <= c2_sourceLen x < 2 ^ 31) by (clear - B1 B2 B3 B4 HL; lia).
    assert (EF4 : zw 4 = zw (LU.c2_fl x)) by (rewrite RFL; reflexivity).
    destruct (Z.eqb_spec (c2_avail_out x) 0) as [AOZ|AON]; destruct (Z.eqb_spec (c2_avail_in x) 0) as [AIZ|AIN].
    - (* the out-refill, the in-refill, site 2 *)
      destruct (c2_ao_zA x BK AOZ) as (EAO & ELF). destruct (c2_ai_zA x BK AIZ) as (EAI & ESL).
      rewrite AIZ in CAI.
      destruct (@ZcC2LoopA2.c2_rout_in (OP.mkFP FR fc) RNG mc
                  (c2R ra (c2_sourceLen x) (c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                  (F + 32) (c2_left x) (c2_sourceLen x) eq_refl eq_refl eq_refl eq_refl ltac:(clear - FI; lia)
                  ltac:(clear - FT AHi; lia) S8 LR SR CAI WS rng_S40)
        as (R' & M' & MS1 & G1 & G10 & G11 & G20 & G21 & KEEP & CO & CI & AG & GW).
      rewrite !BK.mkst_MS in MS1. apply (evtF_pre _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eq R' (zw ZcC2LoopA2.pcz_c2r2) (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) (zw (F + 32)) (zw 4)
                 a2 a3 a4 a5 a6 a7 (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32))
                 (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 RF1
                 G1 (KEEP 2%bv eq_refl) (KEEP 3%bv eq_refl) (KEEP 4%bv eq_refl) (KEEP 5%bv eq_refl) (KEEP 6%bv eq_refl)
                 (KEEP 7%bv eq_refl) (KEEP 8%bv eq_refl) (KEEP 9%bv eq_refl) G10 G11 (KEEP 12%bv eq_refl)
                 (KEEP 13%bv eq_refl) (KEEP 14%bv eq_refl) (KEEP 15%bv eq_refl) (KEEP 16%bv eq_refl) (KEEP 17%bv eq_refl)
                 (KEEP 18%bv eq_refl) (KEEP 19%bv eq_refl) G20 G21 (KEEP 22%bv eq_refl) (KEEP 23%bv eq_refl)
                 (KEEP 24%bv eq_refl) (KEEP 25%bv eq_refl) (KEEP 26%bv eq_refl) (KEEP 27%bv eq_refl) (KEEP 28%bv eq_refl)
                 (KEEP 29%bv eq_refl) (KEEP 30%bv eq_refl) (KEEP 31%bv eq_refl)).
      assert (MM1 : c2_memA x (LU.c2_ai x) (LU.c2_ao x) M').
      { rewrite EAI, EAO. exact (c2_mem_refillA x _ _ _ _ mc M' BK MM AG GW CI CO). }
      rewrite EF4.
      exact (c2_to_callA Q x M' FR fc ZcC2LoopA2.pcz_c2r2 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (or_intror eq_refl)
               BK MM1 WB FRM TP KX).
    - (* the out-refill, then site 1 *)
      destruct (c2_ao_zA x BK AOZ) as (EAO & ELF). destruct (c2_ai_nzA x AIN) as (EAI & ESL').
      assert (SL0 : c2_sourceLen x = 0) by (destruct B9 as [B9|B9]; [contradiction| exact B9]).
      destruct (@ZcC2LoopA2.c2_rout_s1 (OP.mkFP FR fc) RNG mc
                  (c2R ra (c2_sourceLen x) (c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                  (F + 32) (c2_left x) (c2_sourceLen x) (c2_avail_in x) eq_refl eq_refl eq_refl eq_refl
                  ltac:(clear - FI; lia) ltac:(clear - FT AHi; lia) S8 LR SR ltac:(clear - AIN B1 B2 B3 B4 HL; lia)
                  CAI WS rng_S40)
        as (R' & M' & MS1 & G1 & G10 & G11 & G21 & KEEP & CO & AG & GW).
      rewrite !BK.mkst_MS in MS1. apply (evtF_pre _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eq R' (zw ZcC2LoopA2.pcz_c2r1) (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) (zw (F + 32)) (zw 4)
                 a2 a3 a4 a5 a6 a7 (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32))
                 (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 RF1
                 G1 (KEEP 2%bv eq_refl) (KEEP 3%bv eq_refl) (KEEP 4%bv eq_refl) (KEEP 5%bv eq_refl) (KEEP 6%bv eq_refl)
                 (KEEP 7%bv eq_refl) (KEEP 8%bv eq_refl) (KEEP 9%bv eq_refl) G10 ltac:(rewrite G11, SL0; reflexivity)
                 (KEEP 12%bv eq_refl) (KEEP 13%bv eq_refl) (KEEP 14%bv eq_refl) (KEEP 15%bv eq_refl) (KEEP 16%bv eq_refl)
                 (KEEP 17%bv eq_refl) (KEEP 18%bv eq_refl) (KEEP 19%bv eq_refl)
                 (eq_trans (KEEP 20%bv eq_refl) (f_equal zw SL0)) G21 (KEEP 22%bv eq_refl) (KEEP 23%bv eq_refl)
                 (KEEP 24%bv eq_refl) (KEEP 25%bv eq_refl) (KEEP 26%bv eq_refl) (KEEP 27%bv eq_refl) (KEEP 28%bv eq_refl)
                 (KEEP 29%bv eq_refl) (KEEP 30%bv eq_refl) (KEEP 31%bv eq_refl)).
      assert (AG2 : agree_out [(F + 32 + 8, 4); (F + 32 + 32, 4)] mc M').
      { intros y Hy. apply AG. cbn [in_franges] in Hy |- *. tauto. }
      assert (CI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs M' (F + 32 + 8) 4 (c2_avail_in x)).
      { apply (cell_agree_out Segs6a.s6a_segs [(F + 32 + 32, 4)] mc M' _ _ _ AG); [| clear - FI; lia| clear - FT AHi; lia
                                                                               | exact CAI].
        intros z Hz Hin. cbn [in_franges] in Hin. cbn in Hz. lia. }
      assert (MM1 : c2_memA x (LU.c2_ai x) (LU.c2_ao x) M').
      { rewrite EAI, EAO. exact (c2_mem_refillA x _ _ _ _ mc M' BK MM AG2 GW CI CO). }
      rewrite EF4.
      exact (c2_to_callA Q x M' FR fc ZcC2LoopA2.pcz_c2r1 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (or_introl eq_refl)
               BK MM1 WB FRM TP KX).
    - (* the head, the in-refill, site 2 *)
      destruct (c2_ao_nzA x AON) as (EAO & ELF'). destruct (c2_ai_zA x BK AIZ) as (EAI & ESL).
      assert (LF0 : c2_left x = 0) by (destruct B8 as [B8|B8]; [contradiction| exact B8]).
      rewrite AIZ in CAI.
      destruct (@ZcC2LoopA2.c2_head_in (OP.mkFP FR fc) RNG mc
                  (c2R ra (c2_sourceLen x) (c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                  (F + 32) (c2_sourceLen x) eq_refl eq_refl eq_refl
                  ltac:(clear - FI; lia) ltac:(clear - FT AHi; lia) S8 SR CAI WS rng_S40)
        as (R' & M' & MS1 & G1 & G10 & G11 & G20 & KEEP & CI & AG & GW).
      rewrite !BK.mkst_MS in MS1. apply (evtF_pre _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eq R' (zw ZcC2LoopA2.pcz_c2r2) (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) (zw (F + 32)) (zw 4)
                 a2 a3 a4 a5 a6 a7 (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32))
                 (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 RF1
                 G1 (KEEP 2%bv eq_refl) (KEEP 3%bv eq_refl) (KEEP 4%bv eq_refl) (KEEP 5%bv eq_refl) (KEEP 6%bv eq_refl)
                 (KEEP 7%bv eq_refl) (KEEP 8%bv eq_refl) (KEEP 9%bv eq_refl) G10 G11
                 (KEEP 12%bv eq_refl) (KEEP 13%bv eq_refl) (KEEP 14%bv eq_refl) (KEEP 15%bv eq_refl) (KEEP 16%bv eq_refl)
                 (KEEP 17%bv eq_refl) (KEEP 18%bv eq_refl) (KEEP 19%bv eq_refl) G20
                 (eq_trans (KEEP 21%bv eq_refl) (f_equal zw LF0)) (KEEP 22%bv eq_refl) (KEEP 23%bv eq_refl)
                 (KEEP 24%bv eq_refl) (KEEP 25%bv eq_refl) (KEEP 26%bv eq_refl) (KEEP 27%bv eq_refl) (KEEP 28%bv eq_refl)
                 (KEEP 29%bv eq_refl) (KEEP 30%bv eq_refl) (KEEP 31%bv eq_refl)).
      assert (AG2 : agree_out [(F + 32 + 8, 4); (F + 32 + 32, 4)] mc M').
      { intros y Hy. apply AG. cbn [in_franges] in Hy |- *. tauto. }
      assert (CO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell Segs6a.s6a_segs M' (F + 32 + 32) 4 (c2_avail_out x)).
      { apply (cell_agree_out Segs6a.s6a_segs [(F + 32 + 8, 4)] mc M' _ _ _ AG); [| clear - FI; lia| clear - FT AHi; lia
                                                                              | exact CAO].
        intros z Hz Hin. cbn [in_franges] in Hin. cbn in Hz. lia. }
      assert (MM1 : c2_memA x (LU.c2_ai x) (LU.c2_ao x) M').
      { rewrite EAI, EAO. exact (c2_mem_refillA x _ _ _ _ mc M' BK MM AG2 GW CI CO). }
      rewrite EF4.
      exact (c2_to_callA Q x M' FR fc ZcC2LoopA2.pcz_c2r2 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (or_intror eq_refl)
               BK MM1 WB FRM TP KX).
    - (* the head, site 1 *)
      destruct (c2_ao_nzA x AON) as (EAO & ELF'). destruct (c2_ai_nzA x AIN) as (EAI & ESL').
      assert (LF0 : c2_left x = 0) by (destruct B8 as [B8|B8]; [contradiction| exact B8]).
      assert (SL0 : c2_sourceLen x = 0) by (destruct B9 as [B9|B9]; [contradiction| exact B9]).
      destruct (@ZcC2LoopA2.c2_head_s1 (OP.mkFP FR fc) RNG mc
                  (c2R ra (c2_sourceLen x) (c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                  (F + 32) (c2_sourceLen x) (c2_avail_in x) eq_refl eq_refl
                  ltac:(clear - FI; lia) ltac:(clear - FT AHi; lia) S8 SR ltac:(clear - AIN B1 B2 B3 B4 HL; lia)
                  CAI rng_S40)
        as (R' & MS1 & G1 & G10 & G11 & KEEP).
      rewrite !BK.mkst_MS in MS1. apply (evtF_pre _ _ _ _ MS1).
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ MS1) RF0) as RF1.
      cbn [ms_regs MS] in RF1.
      rewrite (rfull_getr_eq R' (zw ZcC2LoopA2.pcz_c2r1) (zw FA) gp tp t0 t1 t2 (zw SP) (zw FA) (zw (F + 32)) (zw 4)
                 a2 a3 a4 a5 a6 a7 (zw F) (zw dlc) (zw 0) (zw 0) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32))
                 (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3 t4 t5 t6 RF1
                 G1 (KEEP 2%bv eq_refl) (KEEP 3%bv eq_refl) (KEEP 4%bv eq_refl) (KEEP 5%bv eq_refl) (KEEP 6%bv eq_refl)
                 (KEEP 7%bv eq_refl) (KEEP 8%bv eq_refl) (KEEP 9%bv eq_refl) G10 ltac:(rewrite G11, SL0; reflexivity)
                 (KEEP 12%bv eq_refl) (KEEP 13%bv eq_refl) (KEEP 14%bv eq_refl) (KEEP 15%bv eq_refl) (KEEP 16%bv eq_refl)
                 (KEEP 17%bv eq_refl) (KEEP 18%bv eq_refl) (KEEP 19%bv eq_refl)
                 (eq_trans (KEEP 20%bv eq_refl) (f_equal zw SL0)) (eq_trans (KEEP 21%bv eq_refl) (f_equal zw LF0))
                 (KEEP 22%bv eq_refl) (KEEP 23%bv eq_refl)
                 (KEEP 24%bv eq_refl) (KEEP 25%bv eq_refl) (KEEP 26%bv eq_refl) (KEEP 27%bv eq_refl) (KEEP 28%bv eq_refl)
                 (KEEP 29%bv eq_refl) (KEEP 30%bv eq_refl) (KEEP 31%bv eq_refl)).
      assert (MM1 : c2_memA x (LU.c2_ai x) (LU.c2_ao x) mc) by (rewrite EAI, EAO; exact MM).
      rewrite EF4.
      exact (c2_to_callA Q x mc FR fc ZcC2LoopA2.pcz_c2r1 t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (or_introl eq_refl)
               BK MM1 WB FRM TP KX).
  Qed.

  (** the loop's exit (+0x258, a0 = the code) for the final state *)
  Definition c2_XA (Q : machine_state -> Prop) (y : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) : Prop :=
    forall (mc : mem) (FR : bvmap 5 word) (fc : bv 32) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      c2_bookA y -> c2_memA y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out y) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y < 2^31 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen y) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left y) t0 t1 t2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_err y)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
                           FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2exit) fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** the window invariant across a pass (U's c2_body_hwl) *)
  Lemma c2_body_hwlA : forall B x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.CI B dl x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateDeqCore.HWL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) -> c2_bookA x ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateDeqCore.HWL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_body inb x)).
  Proof.
    intros B x C HW BK. pose proof C as [Hdwf HDI Hlbs Had Hz Hleft Hao Hai Hsl Hpos Hout Hblks Hlen0 Htot Hrc0].
    destruct (c2_refillA x BK) as (_ & _ & _ & ESL & EFL & _).
    assert (AOq : 0 <= LU.c2_ao x < 2^32).
    { unfold LU.c2_ao, C2_MAX. destruct (Z.eqb_spec (c2_avail_out x) 0); [destruct (Z.ltb_spec 4294967295 (c2_left x)) |];
        lia. }
    assert (AIq : 0 <= LU.c2_ai x < 2^32).
    { unfold LU.c2_ai, C2_MAX. destruct (Z.eqb_spec (c2_avail_in x) 0);
        [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x)) |]; lia. }
    assert (Hzc : RefDeflateRel.zcall_ok (LU.c2_zc inb x)).
    { unfold RefDeflateRel.zcall_ok, LU.c2_zc. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|].
      split; [exact AOq|].
      split; [pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.zlength_zfirstn_le (LU.c2_ai x) (zskipn (c2_in_pos x) inb) ltac:(lia)); lia|].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.bytes_zfirstn_zskipn. exact H_INB. }
    assert (Hdok : RefDeflateRel.DOK (c2_s x) (LU.c2_zc inb x) (LU.c2_fl x)).
    { unfold RefDeflateRel.DOK, RefDeflateRel.DADLER, LU.c2_zc. cbn [zc_strm].
      split; [exact Hdwf|]. split; [exact Hzc|]. split; [rewrite EFL; unfold Z_FINISH; lia|].
      split; [exact Had| exact HDI]. }
    pose proof (ZcHwlU.HWL_pres_deflate_m (c2_s x) (LU.c2_zc inb x) (LU.c2_fl x) Hlbs Hdok HW) as H1.
    rewrite LU.c2_body_eq. destruct (deflate_m (c2_s x) (LU.c2_zc inb x) (LU.c2_fl x)) as [s1 r]. exact H1.
  Qed.

  (** ** The loop from either entry point, with fuel above the measure: it reaches the exit with the model's final
      state *)
  Lemma c2_loopA : forall (n : nat) B (Q : machine_state -> Prop) (x : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2st) (mc : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    LU.c2M x < Z.of_nat n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.CI B dl x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateDeqCore.HWL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_s x) -> c2_bookA x ->
    c2_memA x (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_in x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x) mc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> tp = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    c2_XA Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.compress2_loop n inb x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (c2R ra (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_sourceLen x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_left x) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6) FR
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.c2_avail_out x =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA1.pcz_c2out else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2LoopA2.pcz_c2head))
                         fc None mc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction n as [|n IH];
      intros B Q x mc FR fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HM CI HW BK MM FRM TP KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold LU.c2M in HM. lia.
    - apply (c2_passA Q x mc FR fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 BK MM
               (LU.window_good _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ci_DI _ _ _ CI) (LU.hw_ok_of_HWL _ HW)) FRM TP).
      intros mc' FR' fc' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC RA'.
      change (compress2_loop (S n) inb x) with
        (if c2_err (compress2_body inb x) =? Z_OK then compress2_loop n inb (compress2_body inb x)
         else compress2_body inb x) in KX.
      split.
      + intros EOK. rewrite (proj2 (Z.eqb_eq _ _) EOK) in KX.
        apply (IH B Q (compress2_body inb x) mc' FR' fc' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6');
          [| exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.c2_body_CI inb B dl H_INB x CI)| exact (c2_body_hwlA B x CI HW BK)| exact BK'
           | exact MM'| exact FRM'| exact TP| exact KX].
        destruct (c2_refillA x BK) as (_ & _ & _ & ESL & _).
        pose proof (LU.c2_body_prog inb B dl x H_INB CI ESL EOK). lia.
      + intros ENOK. rewrite (proj2 (Z.eqb_neq _ _) ENOK) in KX.
        exact (KX mc' FR' fc' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC ENOK).
  Qed.
End C2A.
