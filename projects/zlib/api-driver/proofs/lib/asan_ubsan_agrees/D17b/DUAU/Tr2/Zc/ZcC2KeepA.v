(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcC2KeepA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ZC on ASan, W1 keep kit): what compress2's post needs to say "every client byte of the caller off
   zcXA is kept" across its three writers: the prologue (ZcC2TopA1.c2_di_post's agree list and fk_keep_out; the
   stack window's shadow is zero before and after), deflateInit2_ / deflateEnd / deflate (their own client keep, at the
   callee's sp and the caller's list plus the fake frame), and the frame's release (its three cells are no client
   address of the caller: compress2's fake frame and its shadow lie apart from every caller block, and the slot flag
   is in no block and no image range). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2TopA5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.
#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).

(** equal bytes, equal writable views *)
Lemma wview_eqA : forall (m m' : mem) x, m' x = m x -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' x = wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

(** a range of a footprint stays one of a larger footprint *)
Lemma rng_mono : forall (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le R R' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros R R' lo n LE (A & B & C). split; [exact A|]. split; [exact B|]. intros b j Hb Hj. apply LE. apply C; assumption. Qed.

(** release path (              ): a range zone-apart by numbers keeps its footprint across a free (AFpZone.fpk): the
    stack (at or above ATOP) and its shadow, the image (below AIMG_HI) and its shadow, client memory (ablk), the fake
    region's shadow *)
Module FZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.
Lemma rng_fpk_atop `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, FZ.fpk L R R' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros L R R' lo n K H X. eapply FZ.rng_fpk; [exact K| exact X|]. apply FZ.zapart_atop. exact H. Qed.

Lemma rng_fpk_hi `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, FZ.fpk L R R' -> AE.shad OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros L R R' lo n K H X. eapply FZ.rng_fpk; [exact K| exact X|]. apply FZ.zapart_hi. exact H. Qed.

Lemma rng_fpk_img `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, FZ.fpk L R R' -> lo + n <= AB.AIMG_HI ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros L R R' lo n K H X. eapply FZ.rng_fpk; [exact K| exact X|]. apply FZ.zapart_img. exact H. Qed.

Lemma rng_fpk_low `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, FZ.fpk L R R' -> lo + n <= AE.shad AB.AIMG_HI ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros L R R' lo n K H X. eapply FZ.rng_fpk; [exact K| exact X|]. apply FZ.zapart_low. exact H. Qed.

Lemma rng_fpk_ablk `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, FZ.fpk L R R' -> AB.ablk lo (lo + n) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros L R R' lo n K H X. eapply FZ.rng_fpk; [exact K| exact X|]. apply FZ.zapart_ablk. exact H. Qed.

Lemma rng_fpk_fake `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo n, FZ.fpk L R R' ->
  AE.shad (AB.al_fake L) <= lo -> lo + n <= AE.shad (AB.al_fake L + 11571200) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo n.
Proof. intros L R R' lo n K H1 H2 X. eapply FZ.rng_fpk; [exact K| exact X|]. apply FZ.zapart_fake; assumption. Qed.

(** ... the fake region, its shadow and the dtls page (AFake_iface.afake_rng), the region one ablk (HFAKE) and the
    page clear of the shadow gap (AMalloc_iface.AI_zone) *)
Lemma afake_rng_fpk `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint), FZ.fpk L R R' ->
  AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ) ->
  AB.sclr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ALayout.al_dtls L) 4096 ->
  AF.afake_rng L R -> AF.afake_rng L R'.
Proof.
  intros L R R' K FB DT (A & B & C). split; [| split].
  - eapply FZ.rng_fpk; [exact K| exact A|]. apply FZ.zapart_ablk. exact FB.
  - eapply FZ.rng_fpk; [exact K| exact B|]. apply FZ.zapart_fake; [lia|]. unfold AF.FAKESZ. apply FZ.shad_end_le.
  - eapply FZ.rng_fpk; [exact K| exact C|]. apply FZ.zapart_sclr. exact DT.
Qed.

(** ... the stack to the run's top and its shadow, the image and its shadow (a statement's four footprint ranges) *)
Lemma rng4_fpk `{rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L (R R' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) lo top, FZ.fpk L R R' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R lo (top - lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of top - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' lo (top - lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of top - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof.
  intros L R R' lo top K H (A & B & C & D). split; [| split; [| split]].
  - eapply FZ.rng_fpk; [exact K| exact A|]. apply FZ.zapart_atop. exact H.
  - eapply FZ.rng_fpk; [exact K| exact B|]. apply FZ.zapart_hi.
    pose proof (FZ.shr3_mono _ _ H). unfold shadow_of, SHB, AE.shad, AE.ASHOFF. lia.
  - eapply FZ.rng_fpk; [exact K| exact C|]. apply FZ.zapart_img. unfold AB.AIMG_HI. lia.
  - eapply FZ.rng_fpk; [exact K| exact D|]. apply FZ.zapart_low.
    unfold shadow_of, SHB, AE.shad, AE.ASHOFF, AB.AIMG_HI. lia.
Qed.

(** the complement of a range, as agree_out's list *)
Lemma agree_of_pw : forall (m m' : mem) A n, 0 <= A -> 0 <= n -> A + n <= 2 ^ 64 ->
  (forall x : word, A <= bv_unsigned x < A + n -> m' x = m x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(0, A); (A + n, 2 ^ 64)] m m'.
Proof.
  intros m m' A n H0 Hn H1 K x Hx. apply K. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range 64 x) as Rx.
  unfold bv_modulus in Rx. change (2 ^ Z.of_N 64) with (2 ^ 64) in Rx. lia.
Qed.

(** cells whose bytes a run keeps one by one (ZcC2TopA1.cell_keep_pw for rw_cells) *)
Lemma rw_cells_keep_pw : forall (m m' : mem) A cs, 0 <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= 2 ^ 64 ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) -> m' x = m x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros m m' A cs H0 H1 K C. eapply (ShadowKitA.rw_cells_agree psegs _ m m'); [exact C| exact (agree_of_pw m m' A (Z.of_nat (Cells.cells_size cs)) H0 ltac:(lia) H1 K)|].
  intros x Hx Hin. cbn [in_franges] in Hin. lia.
Qed.

(** a zero-shadow range whose shadow bytes a run keeps *)
Lemma shz0_keep_pw : forall (m m' : mem) P n, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) <= 2 ^ 64 ->
  (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) -> m' x = m x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' P n.
Proof.
  intros m m' P n H0 H1 K S. eapply (shz0_agree s6a_segs _ m m'); [exact (agree_of_pw m m' (shadow_of P) (Z.of_nat (nshz P n)) H0 ltac:(lia) H1 K)| | exact S].
  intros x Hx Hin. cbn [in_franges] in Hin. lia.
Qed.

(** a mapped stack range whose bytes a run keeps *)
Lemma stk_keep_pw : forall (m m' : mem) lo hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo ->
  (forall x : word, lo <= bv_unsigned x < hi -> m' x = m x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) Hlo K. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a ltac:(lia)) as (W & b & B).
  assert (E : m' (Mem.wa a) = m (Mem.wa a)) by (apply K; rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_wview_overlay in W by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_mrd_overlay in B by (rewrite Mem.wa_unsigned by lia; lia).
  split; [rewrite ref_wview_overlay by (rewrite Mem.wa_unsigned by lia; lia); rewrite E; exact W|].
  exists b. rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia). rewrite E. exact B.
Qed.

(** cells recast to another cell list over the same bytes (AsanW/Stdio_kit2.rw_cells_recast3 at psegs) *)
Lemma rw_cells_recastA : forall (m : mem) A cs cs', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf cs' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes cs' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes cs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (Cells.cells_bytes_length cs' W'), E, (Cells.cells_bytes_length cs W). exact R.
Qed.

(** the image's shadow across a run that writes none of it *)
Definition img_sh_out (W : list (Z * Z)) : Prop :=
  forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges W x.

Lemma img_shz0_agree : forall W (m m' : mem) P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> img_sh_out W -> 0 <= P -> 0 < n ->
  P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' P n.
Proof.
  intros W m m' P n AG IO P0 N0 PN S. apply (shz0_agree s6a_segs W m m' P n AG); [| exact S].
  intros x Hx. apply IO. unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. clear - Hx P0 N0 PN. Z.div_mod_to_equations. lia.
Qed.

Lemma img_shz_agree : forall W (m m' : mem) P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> img_sh_out W -> 0 <= P -> 0 < n ->
  P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m P n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' P n.
Proof.
  intros W m m' P n AG IO P0 N0 PN S. apply (shz_agree s6a_segs W m m' P n P0 N0 AG); [| exact S].
  intros x Hx. apply IO. unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. clear - Hx P0 N0 PN. Z.div_mod_to_equations. lia.
Qed.

Lemma trees_tab_agreeA : forall W (m m' : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> img_sh_out W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m'.
Proof.
  intros W m m' AG IO (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
  all: first [ eapply (img_shz0_agree W m m'); [exact AG| exact IO| vm_compute; discriminate| reflexivity
                                                 | vm_compute; discriminate| eassumption]
             | eapply (img_shz_agree W m m'); [exact AG| exact IO| vm_compute; discriminate| reflexivity
                                                | vm_compute; discriminate| eassumption] ].
Qed.

Lemma ck_tabs_agreeA : forall W (m m' : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out W m m' -> img_sh_out W ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m'.
Proof.
  intros W m m' AG IO (T1 & T2 & T3).
  refine (conj _ (conj _ _)).
  all: eapply (img_shz0_agree W m m'); [exact AG| exact IO| vm_compute; discriminate| reflexivity
                                       | vm_compute; discriminate| eassumption].
Qed.

(** a client address at an sp stays one at a lower sp *)
Lemma aclient_addr_sp : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (CI : list (Z * Z)) LB SP SP' a, SP' <= SP ->
  AM.aclient_addr CI LB SP a -> AM.aclient_addr CI LB SP' a.
Proof. intros rc CI LB SP SP' a HS [H|H]; [left; lia| right; exact H]. Qed.

Section Keep.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  (** every block of a heap list is application memory: a heap block by its range, a fake frame in the fake region *)
  Lemma blk_amem : forall L RNG st LB m b, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ -> In b LB ->
    AB.ab_addr b + AB.ab_size b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= AB.ab_addr b.
  Proof.
    intros L RNG st LB m b AH DAF Hb. destruct b as [[p|cls] A n]; cbn [AB.ab_addr AB.ab_size].
    - pose proof (AM.AI_block AI _ _ _ _ _ p A n AH Hb) as (_ & (BA & _) & _).
      unfold AB.ablk, AB.KLS in BA. unfold SHB, HIGHMEM_LO. lia.
    - pose proof (FFA _ _ _ _ _ cls A n AH Hb) as (_ & _ & _ & _ & _ & _ & _ & FA1 & FA2).
      unfold amem_rng, AF.FAKESZ in *. unfold SHB, HIGHMEM_LO in *. lia.
  Qed.

  (** compress2's fake frame and its shadow hold no client address of the caller *)
  Lemma frame_notclient : forall L RNG st LBk m SP F a,
    AHEAPa L RNG st (FKBo 2 F :: LBk) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
    AB.al_fake L <= F -> F + 256 <= AB.al_fake L + AF.FAKESZ -> F mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= SP ->
    AM.aclient_addr CI LBk SP a -> ~ (F <= a < F + 256) /\ ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F + 32).
  Proof.
    intros L RNG st LBk m SP F a AH DAF FL1 FL2 F64 HSP HC.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold AB.AIMG_HI in AF1. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF. unfold AF.FAKESZ in FL2.
    assert (NDUP : List.NoDup (FKBo 2 F :: LBk)) by exact (AM.AI_blocks_nodup AI _ _ _ _ _ AH).
    assert (DJ : forall b, In b LBk -> AB.ab_addr b + AB.ab_size b <= F \/ F + 256 <= AB.ab_addr b).
    { intros b Hb. assert (NE : b <> FKBo 2 F) by (intros ->; inversion NDUP; contradiction).
      pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ b (FKBo 2 F) AH (or_intror Hb) (or_introl eq_refl) NE) as D.
      cbn [AB.ab_addr AB.ab_size] in D. change (AF.fk_fsize 2) with 256 in D. exact D. }
    unfold zfsh. change (2 ^ 3) with 8.
    destruct HC as [H|[H|[(b & Hb & H)|(a' & Ha' & ->)]]].
    - split; [lia|]. Z.div_mod_to_equations. lia.
    - destruct H as (iv & Hin & H1 & H2). pose proof (AM.AI_aci_img AI iv Hin) as C1. unfold AB.AIMG_HI in C1.
      split; [lia|]. Z.div_mod_to_equations. lia.
    - pose proof (DJ b Hb) as D. pose proof (blk_amem _ _ _ _ _ b AH ltac:(unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO; lia)
                                               (or_intror Hb)) as BA.
      unfold SHB, HIGHMEM_LO in BA. split; [lia|]. Z.div_mod_to_equations. lia.
    - unfold AE.shad, AE.ASHOFF. rewrite Z.shiftr_div_pow2 by (destruct Ha' as [X|[X|X]]; lia). change (2 ^ 3) with 8.
      destruct Ha' as [X|[(iv & Hin & H1 & H2)|(cls & A & n & Hin & H1 & H2)]].
      + split; Z.div_mod_to_equations; lia.
      + pose proof (AM.AI_aci_img AI iv Hin) as C1. pose proof (AM.AI_aci_lo AI iv Hin) as C0. unfold AB.AIMG_HI in C1.
        split; Z.div_mod_to_equations; lia.
      + pose proof (DJ _ Hin) as D. cbn [AB.ab_addr AB.ab_size] in D.
        pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH (or_intror Hin)) as (B1 & B2 & B3).
        cbn [AB.ab_addr AB.ab_size] in B1, B2, B3. unfold AB.AIMG_HI in B1.
        split; Z.div_mod_to_equations; lia.
  Qed.

  (** the prologue's keep: every client byte of the caller off *destLen (ZcC2TopA1.c2_di_post's agree list and
      fk_keep_out; the stack window's shadow is zero at both ends) *)
  Lemma c2_keep_t1 : forall L RNG st LBk (m M : mem) SP FA lo dlc a,
    AHEAPa L RNG st LBk m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((FA - 4096, SP - FA + 4096) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 4096), 512); (dlc, 8)]) m M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(dlc, 8)] LBk m M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP 65536 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M FA 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + 65536 <= SP -> SP <= 2 ^ 47 -> SP - 191 <= FA <= SP - 160 -> FA mod 32 = 0 ->
    0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk SP a -> ~ (dlc <= a < dlc + 8) ->
    M (Z_to_bv 64 a) = m (Z_to_bv 64 a).
  Proof.
    intros L RNG st LBk m M SP FA lo dlc a AH DAF AG FK SZ SZ1 ATL LOSP SPT Fa1 Fa2 Ha HC HD.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold AB.AIMG_HI in AF1.
    assert (Ux : bv_unsigned (Z_to_bv 64 a) = a) by (change (Z_to_bv 64 a) with (zw a); apply u_zw_small; lia).
    assert (AGa : ~ in_franges ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                                ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) a ->
                  M (Z_to_bv 64 a) = m (Z_to_bv 64 a)) by (intros N; apply AG; rewrite Ux; exact N).
    unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF.
    destruct HC as [H|[H|[H|(a' & Ha' & ->)]]].
    - apply AGa. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - destruct H as (iv & Hin & H1 & H2). pose proof (AM.AI_aci_img AI iv Hin) as C1. unfold AB.AIMG_HI in C1.
      apply AGa. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - apply FK; [exact Ha| cbn [in_franges]; lia| left; exact H].
    - assert (EA : AE.shad a' = a' / 8 + 2147450880).
      { unfold AE.shad, AE.ASHOFF. rewrite Z.shiftr_div_pow2 by (destruct Ha' as [X|[(iv & Hin & X1 & X2)|X]];
          [lia| pose proof (AM.AI_aci_lo AI iv Hin); lia| destruct X as (c & A & n & Hin & X1 & X2);
           pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & _); cbn [AB.ab_addr] in B1;
           unfold AB.AIMG_HI in B1; lia]).
        change (2 ^ 3) with 8. lia. }
      destruct Ha' as [X|[(iv & Hin & H1 & H2)|X]].
      + destruct (Z_lt_le_dec a' (FA - 4096)) as [Lo|Lo]; [| destruct (Z_lt_le_dec a' FA) as [Hi|Hi]].
        * apply AGa. rewrite EA. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        * (* the stack window's shadow: zero before and after *)
          assert (ES : AE.shad a' = shadow_of a') by (rewrite EA; unfold shadow_of, SHB;
                                                       rewrite Z.shiftr_div_pow2 by lia; reflexivity).
          pose proof (stk_shz0_cell s6a_segs m SP 65536 a' ltac:(lia) ltac:(lia) ltac:(lia) SZ ltac:(lia)) as C0.
          pose proof (stk_shz0_cell s6a_segs M FA 4096 a' ltac:(lia) ltac:(lia) ltac:(lia) SZ1 ltac:(lia)) as C1.
          rewrite ES. rewrite (ZcC2TopA5.cell1_ownZ M _ 0 C1 ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
                                                                change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)).
          rewrite (ZcC2TopA5.cell1_ownZ m _ 0 C0 ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
                                                    change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)).
          reflexivity.
        * apply AGa. rewrite EA. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + pose proof (AM.AI_aci_img AI iv Hin) as C1. pose proof (AM.AI_aci_lo AI iv Hin) as C0. unfold AB.AIMG_HI in C1.
        apply AGa. rewrite EA. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + apply FK; [exact Ha| cbn [in_franges]; rewrite EA; Z.div_mod_to_equations; lia|].
        right. exists a'. split; [exact X|]. rewrite EA. unfold shadow_of, SHB.
        rewrite Z.shiftr_div_pow2 by (destruct X as (c & A & n & Hin & X1 & X2);
          pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & _); cbn [AB.ab_addr] in B1;
          unfold AB.AIMG_HI in B1; lia).
        reflexivity.
  Qed.

  (** c2_keep_t1 at any stack budget K that covers the window below FA (zlib 1.4: the inner statements' ZC_STACK_Z) *)
  Lemma c2_keep_tK : forall L RNG st LBk (m M : mem) SP FA lo dlc a K,
    AHEAPa L RNG st LBk m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ((FA - 4096, SP - FA + 4096) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (FA - 4096), 512); (dlc, 8)]) m M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(dlc, 8)] LBk m M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP K -> 4288 <= K -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M FA 4096 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + K <= SP -> SP <= 2 ^ 47 -> SP - 191 <= FA <= SP - 160 -> FA mod 32 = 0 ->
    0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk SP a -> ~ (dlc <= a < dlc + 8) ->
    M (Z_to_bv 64 a) = m (Z_to_bv 64 a).
  Proof.
    intros L RNG st LBk m M SP FA lo dlc a K AH DAF AG FK SZ HK SZ1 ATL LOSP SPT Fa1 Fa2 Ha HC HD.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold AB.AIMG_HI in AF1.
    assert (Ux : bv_unsigned (Z_to_bv 64 a) = a) by (change (Z_to_bv 64 a) with (zw a); apply u_zw_small; lia).
    assert (AGa : ~ in_franges ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L
                                ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) a ->
                  M (Z_to_bv 64 a) = m (Z_to_bv 64 a)) by (intros N; apply AG; rewrite Ux; exact N).
    unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF.
    destruct HC as [H|[H|[H|(a' & Ha' & ->)]]].
    - apply AGa. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - destruct H as (iv & Hin & H1 & H2). pose proof (AM.AI_aci_img AI iv Hin) as C1. unfold AB.AIMG_HI in C1.
      apply AGa. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - apply FK; [exact Ha| cbn [in_franges]; lia| left; exact H].
    - assert (EA : AE.shad a' = a' / 8 + 2147450880).
      { unfold AE.shad, AE.ASHOFF. rewrite Z.shiftr_div_pow2 by (destruct Ha' as [X|[(iv & Hin & X1 & X2)|X]];
          [lia| pose proof (AM.AI_aci_lo AI iv Hin); lia| destruct X as (c & A & n & Hin & X1 & X2);
           pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & _); cbn [AB.ab_addr] in B1;
           unfold AB.AIMG_HI in B1; lia]).
        change (2 ^ 3) with 8. lia. }
      destruct Ha' as [X|[(iv & Hin & H1 & H2)|X]].
      + destruct (Z_lt_le_dec a' (FA - 4096)) as [Lo|Lo]; [| destruct (Z_lt_le_dec a' FA) as [Hi|Hi]].
        * apply AGa. rewrite EA. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        * (* the stack window's shadow: zero before and after *)
          assert (ES : AE.shad a' = shadow_of a') by (rewrite EA; unfold shadow_of, SHB;
                                                       rewrite Z.shiftr_div_pow2 by lia; reflexivity).
          pose proof (stk_shz0_cell s6a_segs m SP K a' ltac:(lia) ltac:(lia) ltac:(lia) SZ ltac:(lia)) as C0.
          pose proof (stk_shz0_cell s6a_segs M FA 4096 a' ltac:(lia) ltac:(lia) ltac:(lia) SZ1 ltac:(lia)) as C1.
          rewrite ES. rewrite (ZcC2TopA5.cell1_ownZ M _ 0 C1 ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
                                                                change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)).
          rewrite (ZcC2TopA5.cell1_ownZ m _ 0 C0 ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia;
                                                    change (2 ^ 3) with 8; Z.div_mod_to_equations; lia)).
          reflexivity.
        * apply AGa. rewrite EA. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + pose proof (AM.AI_aci_img AI iv Hin) as C1. pose proof (AM.AI_aci_lo AI iv Hin) as C0. unfold AB.AIMG_HI in C1.
        apply AGa. rewrite EA. cbn [in_franges app FrameA.fake_out]. unfold shadow_of, SHB, AF.FAKESZ.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      + apply FK; [exact Ha| cbn [in_franges]; rewrite EA; Z.div_mod_to_equations; lia|].
        right. exists a'. split; [exact X|]. rewrite EA. unfold shadow_of, SHB.
        rewrite Z.shiftr_div_pow2 by (destruct X as (c & A & n & Hin & X1 & X2);
          pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & _); cbn [AB.ab_addr] in B1;
          unfold AB.AIMG_HI in B1; lia).
        reflexivity.
  Qed.

  (** the release's keep: its three cells are no client address of the caller *)
  Lemma c2_keep_rel : forall L RNG st LBk (m M : mem) SP F a,
    AHEAPa L RNG st (FKBo 2 F :: LBk) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (AB.al_fake L) AF.FAKESZ ->
    AB.al_fake L <= F -> F + 256 <= AB.al_fake L + AF.FAKESZ -> F mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= SP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] m M ->
    0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk SP a -> M (Z_to_bv 64 a) = m (Z_to_bv 64 a).
  Proof.
    intros L RNG st LBk m M SP F a AH DAF FL1 FL2 F64 HSP AG Ha HC.
    pose proof (frame_notclient L RNG st LBk m SP F a AH DAF FL1 FL2 F64 HSP HC) as (N1 & N2).
    assert (Ux : bv_unsigned (Z_to_bv 64 a) = a) by (change (Z_to_bv 64 a) with (zw a); apply u_zw_small; lia).
    destruct (FFA L RNG st _ m 2 F (AF.fk_fsize 2) AH (or_introl eq_refl))
      as (_ & _ & _ & FLtop & FLdis & FLci & FLbnd & _ & _).
    apply AG. rewrite Ux. cbn [in_franges]. intros [X|[X|[X|[]]]]; [lia| lia|].
    assert (EF : a = AF.fflag L 2 F) by lia. subst a.
    pose proof (@ATOP_lo rc) as ALo.
    unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF.
    destruct HC as [H|[H|[(b & Hb & H)|(a' & Ha' & EA)]]].
    - lia.
    - exact (FLci H).
    - pose proof (FLdis b (or_intror Hb)) as D. lia.
    - assert (B : 2147450880 <= AE.shad a' < 17594333495296).
      { unfold AE.shad, AE.ASHOFF. destruct Ha' as [Y|[(iv & Hin & Y1 & Y2)|(c & A & n & Hin & Y1 & Y2)]].
        - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        - pose proof (AM.AI_aci_lo AI iv Hin). pose proof (AM.AI_aci_img AI iv Hin). unfold AB.AIMG_HI in *.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        - pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH (or_intror Hin)) as (B1 & B2 & B3).
          cbn [AB.ab_addr AB.ab_size] in B1, B2, B3. unfold AB.AIMG_HI in B1.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      lia.
  Qed.
End Keep.
