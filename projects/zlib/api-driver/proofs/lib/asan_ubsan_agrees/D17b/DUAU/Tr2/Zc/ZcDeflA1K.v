(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcDeflA1K.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   CHANGE (                     ,    ): its 2 uses of SDICT lemmas name my restate kit Zc/ZcSdKitA's zcsd_*
   (word-for-word restates) instead of ZdSetDictBrA, and the kit's Require replaces it; statements unchanged
   (proof-only). Retarget: no image literal (retarget_r5 made no change). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (0 patches). The kit of deflate's call from compress2 on the both image (rwin_subZ, blk_bufZ, ablk_out_shadowZ, slice_of_frameZ, frame_shadow_keepZ, slice_fkZ): the template's text but for its Requires (no machine code, no code point, no register). *)
(*              (zc item 1): what compress2's / compress's deflate loops (ZcC2LoopA3 / ZcCLoopA3) need to call
   deflate_hkA r1 (ZdDeflW4A.deflate_hkA1) at each pass:
   - [rwin_subZ]: a runtime window restricts to any sub-window, any length;
   - [blk_bufZ]: a buffer from P - 1 inside a live heap block (compress2_stmtA's zc_cbufsA r3) has, at every sub-buffer
     and any length, r1's F6 (rwin, the shadow windows' footprint) and F7 (the footprint);
   - [slice_fkZ]: the z_stream's slice facts (r1's F5) are kept across a memory change that keeps the shadow of the
     caller's fake frames (FrameA.fk_keep_out) and keeps every mapped byte mapped;
   - [ablk_out_shadowZ]: a live block's range misses the shadow band. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcSdKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.

Lemma rwin_subZ : forall (m : mem) R n R' n', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin m R n -> R <= R' -> R' + n' <= R + n -> 0 <= n' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin m R' n'.
Proof.
  intros m R n R' n' [AM (RLO & RHI & H1 & H2 & H3 & H4 & H5 & SW)] A B C.
  split; [unfold amem_rng in *; lia|]. exists RLO, RHI.
  refine (conj H1 (conj H2 (conj _ (conj _ (conj H5 SW))))); lia.
Qed.

Section Blk.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

Lemma blk_bufZ : forall L RNG st LB (m : mem) p A k P len P' n',
  AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABHeap p) A k) LB -> A <= P - 1 -> P + len <= A + k -> 0 <= len ->
  P <= P' -> P' + n' <= P + len -> 0 <= n' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin m P' n' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P' n' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P' n'.
Proof.
  intros L RNG st LB m p A k P len P' n' HP IN H1 H2 H3 H4 H5 H6.
  destruct (A_ksiteA.blk_factsK AI L RNG st LB m p A k (P - 1) (len + 1) HP IN ltac:(lia) ltac:(lia) ltac:(lia))
    as (_ & W & R & S).
  assert (P0 : 0 <= P - 1) by (destruct R as (R0 & _); exact R0).
  split; [|split].
  - apply (rwin_subZ m (P - 1) (len + 1));
      [exact (ZcSdKitA.zcsd_rwin_of_winA m (P - 1) (len + 1) (len + 1) W ltac:(lia) ltac:(lia)) | lia | lia | lia].
  - exact (ZcSdKitA.zcsd_wsr_subA RNG (P - 1) (len + 1) P' n' S P0 ltac:(lia) H6 ltac:(lia)).
  - exact (rng_sub RNG (P - 1) (len + 1) P' n' R ltac:(lia) ltac:(lia)).
Qed.
End Blk.

(** a live block's range lies outside the shadow band *)
Lemma ablk_out_shadowZ {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall lo hi a, AB.ablk lo hi -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> ~ (lo <= a < hi).
Proof. intros lo hi a H Ha. unfold AB.ablk, AB.AIMG_HI, AB.KLS, SHB, HIGHMEM_LO in *. lia. Qed.

(** a range of a frame (64-aligned, a multiple of 64 long, application memory with 8 bytes of slack after the range)
    with zero shadow and the frame's writable shadow, both in the footprint: its slice facts *)
Lemma slice_of_frameZ : forall RNG (m : mem) F0 FN A k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m F0 FN -> F0 mod 64 = 0 -> FN mod 64 = 0 ->
  F0 <= A -> A + k + 8 <= F0 + FN -> 0 < k -> k <= 2 ^ 40 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng F0 FN ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad F0)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen FN) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m A k.
Proof.
  intros RNG m F0 FN A k SZ SW F64 N64 L1 L2 K0 K40 AM RA RS P n H1 H2 H3.
  assert (B : 0 <= F0 /\ F0 + FN <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
  split; [|split; [|split]].
  - apply (shz0_shz psegs m P n); [lia | exact H3 |].
    exact (ShadowKitA.shz0_sub psegs m A k P n ltac:(lia) H1 H3 H2 ltac:(lia) SZ).
  - split; [unfold amem_rng in *; lia|]. split; [lia|]. exists F0, (F0 + FN).
    split; [exact F64|]. split; [clear - F64 N64; Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|]. replace (F0 + FN - F0) with FN by lia. exact SW.
  - exact (rng_sub RNG A k P n RA ltac:(lia) ltac:(lia)).
  - unfold CalleeF6a.win_shad_rng.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in *.
    eapply rng_sub; [exact RS| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
      change (2 ^ 3) with 8; clear - F64 N64 L1 L2 H1 H2 H3 B; Z.div_mod_to_equations; lia.
Qed.

(** a frame's zero-shadow range and the frame's writable shadow, across a change that keeps the bytes and the
    writability of the frame's shadow *)
Lemma frame_shadow_keepZ : forall (m m' : mem) F0 FN A k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m F0 FN ->
  F0 mod 8 = 0 -> F0 <= A -> A + k <= F0 + FN -> 0 < k -> 0 <= F0 -> F0 + FN <= 2 ^ 47 ->
  (forall x, F0 <= x < F0 + FN -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x))
            /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of x)) <> None)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A k /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' F0 FN.
Proof.
  intros m m' F0 FN A k SZ SW F8 L1 L2 K0 F0p T KS.
  assert (E : forall a, shadow_of (8 * (a - SHB)) = a).
  { intros a. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia. }
  split.
  - unfold shz0, u8ro in *. eapply ZiRepLawsA.bytes_keepK; [exact SZ|].
    intros a Ha. rewrite repeat_length in Ha. unfold nshz, shadow_of in Ha.
    rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
    rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
    rewrite <- (E a). apply KS. unfold SHB in *. Z.div_mod_to_equations. lia.
  - unfold ShadowWrA.shw, Mem.wr_at in *. destruct SW as (W0 & W1 & W). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W i Hi). unfold nshz, shadow_of in Hi, W |- *.
    rewrite !Z.shiftr_div_pow2 in Hi, W |- * by lia. change (2 ^ 3) with 8 in Hi, W |- *.
    rewrite Z2Nat.id in Hi by (Z.div_mod_to_equations; lia).
    set (a := F0 / 8 + SHB + i) in *.
    assert (Ea : shadow_of (8 * (a - SHB)) = a) by exact (E a).
    unfold shadow_of in Ea. rewrite Z.shiftr_div_pow2 in Ea by lia. change (2 ^ 3) with 8 in Ea.
    assert (XB : F0 <= 8 * (a - SHB) < F0 + FN).
    { subst a. clear - Hi F8 F0p T. rewrite ?Z.shiftr_div_pow2 in Hi by lia. change (2 ^ 3) with 8 in Hi.
      Z.div_mod_to_equations. lia. }
    destruct (KS (8 * (a - SHB)) XB) as [_ K2].
    unfold shadow_of in K2. rewrite Z.shiftr_div_pow2 in K2 by lia. change (2 ^ 3) with 8 in K2.
    rewrite Ea in K2. exact (K2 W).
Qed.

(** the slice facts of a range inside a live fake frame, across a change that keeps the fake frames' shadow outside
    [W] (W misses the shadow band) and keeps every mapped byte mapped *)
Lemma slice_fkZ : forall RNG (m m' : mem) W (LB : list AB.ablock) c FA0 FN A k,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m A k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out W LB m m' -> (forall x : word, m x <> None -> m' x <> None) ->
  In (AB.mkABlock (AB.ABFake c) FA0 FN) LB -> FA0 mod 8 = 0 -> FA0 <= A -> A + k <= FA0 + FN ->
  (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges W a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' W LB c FA0 FN A k H FK GR IN F8 L1 L2 W0 P n H1 H2 H3.
  destruct (H P n H1 H2 H3) as (SZ & (AM & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RG & WS).
  assert (PB : 0 <= P /\ P + n <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
  split; [| split; [| exact (conj RG WS)]].
  - destruct SZ as (r & Hr & U). exists r. split; [exact Hr|]. unfold u8ro in *.
    eapply ZiRepLawsA.bytes_keepK; [exact U|].
    assert (LEN : length (shz_bytes P n r) = nshz P n).
    { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
      pose proof (nshz_pos P n ltac:(lia) H3). lia. }
    intros x Hx. rewrite LEN in Hx. unfold nshz, shadow_of in Hx.
    rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
    rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
    assert (E : shadow_of (8 * (x - SHB)) = x).
    { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z.mul_comm, Z.div_mul by lia. lia. }
    apply (FK x).
    + unfold SHB in *. Z.div_mod_to_equations. lia.
    + apply W0. unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia.
    + right. exists (8 * (x - SHB)). split; [| symmetry; exact E].
      exists c, FA0, FN. split; [exact IN|]. unfold SHB in *. Z.div_mod_to_equations. lia.
  - split; [exact AM|]. split; [exact NB|]. exists RLO, RHI. split; [exact R1|]. split; [exact R2|].
    split; [exact R3|]. split; [exact R4|]. exact (IbRt6a.shw_grow m m' RLO (RHI - RLO) GR SW).
Qed.
