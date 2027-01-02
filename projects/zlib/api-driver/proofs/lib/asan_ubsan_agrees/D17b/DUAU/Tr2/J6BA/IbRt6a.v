(*                      (                               ,                 ;          's P2 list item,             GO
            ):                            , the AU twin of the PLACED ASan r2 text                            (                  ,
   md5                                 , replay guard clean; the refused Both text was never opened). A walk-free text, so a relabel: module paths
   D17b.DUA(.Tr2) -> D17b.DUAU(.Tr2) and AddrA -> AddrAU only (                 ). The AU names it uses (RtCellsA.rt_cellsA,
   A_UARGOT, ShadowA.A_SHGOT / A_SHVAR / shbase_ok, StackA.A_UAR / uar_on) have the ASan twin's shapes. The ASan header
   follows. Symbol plus offset only. *)
(*            (shared C5               , rules               ):                            ,                 11-15 text                    (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A (g-residue,           ): the runtime's static cells (         's D6A/RtCellsA.rt_cellsA,         the shadow
   base, the use-after-return flag and its .got slot, __asan_memcpy / __asan_memset's cells, the layout cells) are kept
   by any change that misses the image below img_hi: every such cell lies there. IBMEM carries rt_cellsA as bm_rt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** r5 (                ): mem_inv (no mapped byte in a read-only segment) and r3's asan_win, kept by stores at
    mapped addresses and by growth *)
Lemma in_franges_dec : forall (F : franges) (x : Z), {in_franges F x} + {~ in_franges F x}.
Proof.
  induction F as [|[lo n] F IH]; intros x; cbn [in_franges]; [right; tauto|].
  destruct (IH x) as [H|H]; [left; right; exact H|].
  destruct (Z_le_dec lo x) as [H1|H1]; [destruct (Z_lt_dec x (lo + n)) as [H2|H2]|].
  - left; left; lia.
  - right; intros [Hc|Hc]; [lia | exact (H Hc)].
  - right; intros [Hc|Hc]; [lia | exact (H Hc)].
Qed.

Lemma mem_inv_agree : forall (F : franges) (m m' : word -> option byte),
  agree_out F m m' -> (forall x : word, in_franges F (bv_unsigned x) -> m x <> None) ->
  Mem.mem_inv s6a_segs m -> Mem.mem_inv s6a_segs m'.
Proof.
  intros F m m' HA Hm Hinv x b Hx.
  destruct (in_franges_dec F (bv_unsigned x)) as [Hin|Hout].
  - destruct (m x) as [b0|] eqn:E; [exact (Hinv x b0 E) | exfalso; exact (Hm x Hin E)].
  - rewrite (HA x Hout) in Hx. exact (Hinv x b Hx).
Qed.

Lemma mem_inv_wbytes : forall (m : word -> option byte) (a : Z) (bs : list byte),
  Mem.mem_inv s6a_segs m -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m x <> None) ->
  Mem.mem_inv s6a_segs (wbytes m (zw a) bs).
Proof.
  intros m a bs Hinv H0 H1 Hm. apply (mem_inv_agree [(a, Z.of_nat (length bs))] m); [| | exact Hinv].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia |]. intros x Hx. cbn [in_franges]. lia.
  - intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. exact (Hm x Hx).
Qed.

Lemma shw_grow : forall (m m' : word -> option byte) (a n : Z),
  (forall x : word, m x <> None -> m' x <> None) -> ShadowWrA.shw s6a_segs m a n -> ShadowWrA.shw s6a_segs m' a n.
Proof.
  intros m m' a n HG (W0 & W1 & W). unfold ShadowWrA.shw, Mem.wr_at. split; [exact W0|]. split; [exact W1|].
  intros i Hi. specialize (W i Hi). unfold wview in *.
  destruct (m' (Mem.wa (shadow_of a + i))) eqn:E1; [discriminate|].
  destruct (m (Mem.wa (shadow_of a + i))) eqn:E2; [exfalso; apply (HG _ ltac:(rewrite E2; discriminate)); exact E1|].
  exact W.
Qed.

Lemma asan_win_grow : forall (m m' : word -> option byte) (P n : Z),
  (forall x : word, m x <> None -> m' x <> None) -> Callee6a.asan_win m P n -> Callee6a.asan_win m' P n.
Proof.
  intros m m' P n HG (A & B & RLO & RHI & H1 & H2 & H3 & H4 & H5).
  split; [exact A|]. split; [exact B|]. exists RLO, RHI.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. exact (shw_grow m m' _ _ HG H5).
Qed.

(** an rw_cells fact survives a change that misses its bytes *)
Lemma rw_cells_agree : forall (F : franges) (m m' : word -> option byte) (A : Z) (cs : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
  agree_out F m m' -> disj_franges F A (Z.of_nat (length (cells_bytes cs))) ->
  disj_franges F A (Z.of_nat (cells_size cs)) ->
  Step.rw_cells s6a_segs m A cs -> Step.rw_cells s6a_segs m' A cs.
Proof.
  intros F m m' A cs HA D1 D2 ((Hwf & B0 & B1 & B) & W0 & W1 & Wv).
  split; [split; [exact Hwf|] |].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd, Mem.wa.
    change (Z_to_bv 64 (A + Z.of_nat i)) with (zw (A + Z.of_nat i)).
    rewrite (HA (zw (A + Z.of_nat i))); [reflexivity|]. rewrite u_zw_small by lia. apply D1. lia.
  - split; [exact W0|]. split; [exact W1|]. intros i Hi. specialize (Wv i Hi).
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))).
    { unfold Mem.wa. change (Z_to_bv 64 (A + i)) with (zw (A + i)).
      apply HA. rewrite u_zw_small by lia. apply D2. lia. }
    unfold wview in *. rewrite E. exact Wv.
Qed.

(** E1 cells below img_hi *)
Lemma cell_agree_img : forall (F : franges) (m m' : word -> option byte) (a : Z) (w : nat) (v : Z),
  agree_out F m m' -> disj_franges F 0 AddrAU.img_hi -> 0 <= a -> a + Z.of_nat w <= AddrAU.img_hi ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m a w v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs m' a w v.
Proof.
  intros F m m' a w v HA D H0 H1 C. eapply cell_agree_out; [exact HA | | lia | lia | exact C].
  intros x Hx. apply D. lia.
Qed.

Lemma rw_cells_agree_img : forall (F : franges) (m m' : word -> option byte) (A : Z) (cs : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell),
  agree_out F m m' -> disj_franges F 0 AddrAU.img_hi -> 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi ->
  Step.rw_cells s6a_segs m A cs -> Step.rw_cells s6a_segs m' A cs.
Proof.
  intros F m m' A cs HA D H0 H2 C.
  assert (Lb : length (cells_bytes cs) = cells_size cs) by (apply cells_bytes_length; exact (proj1 (proj1 C))).
  eapply rw_cells_agree; [exact HA | | | exact C].
  - rewrite Lb. intros x Hx. apply D. lia.
  - intros x Hx. apply D. lia.
Qed.

(** the runtime's cells survive any change that misses the image below img_hi *)
Lemma rt_cellsA_agree : forall (F : franges) (m m' : word -> option byte),
  agree_out F m m' -> disj_franges F 0 AddrAU.img_hi -> RtCellsA.rt_cellsA m -> RtCellsA.rt_cellsA m'.
Proof.
  intros F m m' HA D (Hsb & Huar & Hgot & Hrt & Hlay).
  unfold RtCellsA.rt_cellsA.
  Local Ltac rwi HA D := eapply rw_cells_agree_img; [exact HA | exact D | | | ];
    [unfold A_SHGOT, A_SHVAR, A_UAR, RtCellsA.A_UARGOT; lia
    | cbn [cells_size csize]; unfold A_SHGOT, A_SHVAR, A_UAR, RtCellsA.A_UARGOT; lia | ].
  split.
  { destruct Hsb as (S1 & S2). split; [rwi HA D; exact S1 | rwi HA D; exact S2]. }
  split; [unfold uar_on in *; rwi HA D; exact Huar|].
  split; [rwi HA D; exact Hgot|].
  split.
  { unfold RtCellsA.rt_asan_mem in *. destruct Hrt as (R1 & R2 & R3 & R4).
    split; [eapply cell_agree_img; [exact HA | exact D | | | exact R1]; lia|].
    split; [eapply cell_agree_img; [exact HA | exact D | | | exact R2]; lia|].
    split; [eapply cell_agree_img; [exact HA | exact D | | | exact R3]; lia|].
    eapply cell_agree_img; [exact HA | exact D | | | exact R4]; lia. }
  unfold RtCellsA.rt_layoutA in *. destruct Hlay as (L1 & L2).
  split; [rwi HA D; exact L1 | rwi HA D; exact L2].
Qed.

(** r5b: a range that ends on a granule has no partial last granule, so its shz is an shz0 (the window, bx_W8) *)
Lemma shz_shz0 : forall (m : word -> option byte) (P len : Z),
  0 <= P -> 0 < len -> (P + len) mod 8 = 0 -> shz s6a_segs m P len -> shz0 s6a_segs m P len.
Proof.
  intros m P len HP Hl H8 (r & Hok & H). unfold shz0.
  assert (Hr : r = 0).
  { destruct Hok as [Hr | (Hr1 & Hr2)]; [exact Hr|]. exfalso.
    assert (E : (P + len - 1) mod 8 = 7) by (rewrite Zminus_mod, H8; reflexivity). lia. }
  subst r. unfold shz_bytes in H.
  pose proof (nshz_pos P len HP Hl) as Hn.
  destruct (nshz P len) as [|k] eqn:E; [lia|]. cbn [Nat.pred] in H.
  rewrite <- repeat_cons in H. exact H.
Qed.
