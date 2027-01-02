(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                 (ASan text md5                                 ): its Require lines and qualified names point at Both/, and the numbers of its rules are re-ported (            has every changed line,              every number in the image's range). Comments below are the ASan text's and may name ASan numbers. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_UwB.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): byte cells (E1's OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells with width 1) as Lib's byte lists, for
   driving pc-inflate's A_updwinStmt contracts (rw_cells / bytes_at over CB) from LMEMA (cells): fbytes f n is the
   list of f's first n values as bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Import ListNotations.
Local Open Scope Z_scope.

Definition fbytes (f : Z -> Z) (n : Z) : list byte := map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 (Z.to_nat n)).

Lemma fbytes_length : forall f n, length (fbytes f n) = Z.to_nat n.
Proof. intros f n. unfold fbytes. rewrite length_map, length_seq. reflexivity. Qed.

Lemma fbytes_nth : forall f n i, (i < Z.to_nat n)%nat -> nth_error (fbytes f n) i = Some (Z_to_bv 8 (f (Z.of_nat i))).
Proof.
  intros f n i Hi. unfold fbytes. rewrite nth_error_map.
  rewrite (nth_error_nth' _ 0%nat) by (rewrite length_seq; exact Hi). rewrite seq_nth by exact Hi. reflexivity.
Qed.

(* one byte cell is one defined byte *)
Lemma cell1_mrd : forall (M : word -> option byte) a v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a 1 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = Some (Z_to_bv 8 v).
Proof.
  intros M a v H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in H. rewrite rdn_unfold in H.
  destruct (mrd s6a_segs M (zw a)) as [b|] eqn:E; [|discriminate H].
  rewrite rdn_unfold in H. cbn [Z_to_le_bytes] in H. injection H as <-. exact E.
Qed.
Lemma mrd_cell1 : forall (M : word -> option byte) a v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = Some (Z_to_bv 8 v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a 1 v.
Proof.
  intros M a v H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell. rewrite rdn_unfold. change (mrd s6a_segs M (zw a)) with (mrd psegs M (wa a)).
  rewrite H. rewrite rdn_unfold. cbn [Z_to_le_bytes]. reflexivity.
Qed.

Lemma cells1_bytes_at : forall (M : word -> option byte) a n f, 0 <= a -> a + n <= 2 ^ 64 -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a 1 1 n f -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a (fbytes f n).
Proof.
  intros M a n f Ha Hn Hn0 HC. split; [exact Ha|]. split; [rewrite fbytes_length; lia|].
  intros i Hi. rewrite fbytes_length in Hi. rewrite fbytes_nth by exact Hi.
  specialize (HC (Z.of_nat i) ltac:(lia)). rewrite Z.mul_1_l in HC. exact (cell1_mrd M _ _ HC).
Qed.

Lemma bytes_at_cells1 : forall (M : word -> option byte) a n f, 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M a (fbytes f n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a 1 1 n f.
Proof.
  intros M a n f Hn0 (Ha & Hn & H) i Hi. rewrite Z.mul_1_l. apply mrd_cell1.
  specialize (H (Z.to_nat i) ltac:(rewrite fbytes_length; lia)).
  rewrite fbytes_nth in H by lia. rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma rw_CB_of : forall (m : word -> option byte) a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length bs) bs].
Proof.
  intros m a bs Hb Hw. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize].
  rewrite app_nil_r, Nat.add_0_r. split; [split; [split; [reflexivity | exact I] | exact Hb] | exact Hw].
Qed.

Lemma CB_bytes_at : forall (m : word -> option byte) a n bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a bs.
Proof.
  intros m a n bs ((_ & Hb) & _). cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. exact Hb.
Qed.

Lemma CB_length : forall (m : word -> option byte) a n bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs] -> length bs = n.
Proof. intros m a n bs (((E & _) & _) & _). exact E. Qed.

(** cell lists split and joined *)
Lemma ro_cells_app : forall (m : word -> option byte) a cs1 cs2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a cs1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (a + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs1)) cs2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (cs1 ++ cs2).
Proof.
  intros m a cs1 cs2 (W1 & B1) (W2 & B2). split; [apply cells_wf_app; split; assumption|].
  rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact W1. exact B2.
Qed.
Lemma ro_cells_app_inv : forall (m : word -> option byte) a cs1 cs2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (cs1 ++ cs2) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a cs1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (a + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs1)) cs2.
Proof.
  intros m a cs1 cs2 (W & B). apply cells_wf_app in W as (W1 & W2). rewrite cells_bytes_app in B.
  apply bytes_at_app in B as (B1 & B2). rewrite cells_bytes_length in B2 by exact W1.
  split; split; assumption.
Qed.

(* a split point's address, normalized *)
Local Ltac adr X := match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells _ _ ?A _ => replace A with X by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]; lia) end.
Local Ltac adrH H X :=
  match type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.ro_cells _ _ ?A _ => replace A with X in H by (cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]; lia) end.

(** updatewindow's view of the state's window block, from and to the scalar cells.
    zlib 1.4 (                 , A_updwinStmt.uw_blk): two pieces, the four counters at S + 68 .. S + 84 and the window
    pointer at S + 88 (4 bytes of padding at S + 84) *)
Lemma uw_cells_of : forall (M : word -> option byte) S wbits wsize whave wnext win,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 68) 4 wbits -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 72) 4 wsize ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 76) 4 whave -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 80) 4 wnext ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 88) 8 win -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (S + 68) 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (S + 88) 8 -> 0 <= S ->
  S + 96 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (S + 68) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wbits); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wsize); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 whave);
                             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wnext)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 win)].
Proof.
  intros M S a b c d e Ha Hb Hc Hd He Hw Hw8 H0 H1. split.
  - split; [|exact Hw].
    change [C4 (Z_to_bv 64 a); C4 (Z_to_bv 64 b); C4 (Z_to_bv 64 c); C4 (Z_to_bv 64 d)]
      with ([C4 (Z_to_bv 64 a)] ++ [C4 (Z_to_bv 64 b)] ++ [C4 (Z_to_bv 64 c)] ++ [C4 (Z_to_bv 64 d)]).
    apply ro_cells_app; [exact (CellBridge.cell_ro_cells_C4 s6a_segs M _ _ Ha ltac:(lia) ltac:(lia))|]. adr (S + 72).
    apply ro_cells_app; [exact (CellBridge.cell_ro_cells_C4 s6a_segs M _ _ Hb ltac:(lia) ltac:(lia))|]. adr (S + 76).
    apply ro_cells_app; [exact (CellBridge.cell_ro_cells_C4 s6a_segs M _ _ Hc ltac:(lia) ltac:(lia))|]. adr (S + 80).
    exact (CellBridge.cell_ro_cells_C4 s6a_segs M _ _ Hd ltac:(lia) ltac:(lia)).
  - split; [exact (CellBridge.cell_ro_cells_C8 s6a_segs M _ _ He ltac:(lia) ltac:(lia)) | exact Hw8].
Qed.

Lemma uw_cells_to : forall (M : word -> option byte) S (a b c d e : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (S + 68) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 a; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 b; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 c; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 d] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 e] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 68) 4 (bv_unsigned a) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 72) 4 (bv_unsigned b)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 76) 4 (bv_unsigned c) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 80) 4 (bv_unsigned d)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 88) 8 (bv_unsigned e).
Proof.
  intros M S a b c d e (H & Hw) (He & Hwe).
  change [C4 a; C4 b; C4 c; C4 d] with ([C4 a] ++ [C4 b] ++ [C4 c] ++ [C4 d]) in H.
  apply ro_cells_app_inv in H as (Ha & H). adrH H (S + 72).
  apply ro_cells_app_inv in H as (Hb & H). adrH H (S + 76).
  apply ro_cells_app_inv in H as (Hc & Hd). adrH Hd (S + 80).
  split; [exact (CellBridge.ro_cells_C4_cell s6a_segs M _ _ Ha)|].
  split; [exact (CellBridge.ro_cells_C4_cell s6a_segs M _ _ Hb)|].
  split; [exact (CellBridge.ro_cells_C4_cell s6a_segs M _ _ Hc)|].
  split; [exact (CellBridge.ro_cells_C4_cell s6a_segs M _ _ Hd) | exact (CellBridge.ro_cells_C8_cell s6a_segs M _ _ He)].
Qed.
