(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

Definition w8at (bs : list byte) (k : nat) : Z := bv_unsigned (le_bytes_to_word (firstn 8 (skipn k bs))).

Lemma w8at_le8 : forall bs k, (k + 8 <= length bs)%nat ->
  le8 (Z_to_bv 64 (w8at bs k)) = firstn 8 (skipn k bs).
Proof.
  intros bs k L. unfold w8at. rewrite Z_to_bv_bv_unsigned.
  apply GzDpostSeqP.gzpn_le8_inv. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma cut_4_8 : forall (bs : list byte), (12 <= length bs)%nat ->
  bs = firstn 4 bs ++ firstn 8 (skipn 4 bs) ++ skipn 12 bs.
Proof.
  intros bs L. rewrite <- (firstn_skipn 4 bs) at 1. f_equal.
  rewrite <- (firstn_skipn 8 (skipn 4 bs)) at 1. f_equal. rewrite skipn_skipn. reflexivity.
Qed.
Lemma cut_4_8e : forall (bs : list byte), length bs = 12%nat -> bs = firstn 4 bs ++ firstn 8 (skipn 4 bs).
Proof.
  intros bs L. rewrite (cut_4_8 bs) at 1 by lia. rewrite (skipn_all2 (n := 12) bs) by lia. rewrite app_nil_r.
  reflexivity.
Qed.

Lemma zs_cur_to_head : forall (m : mem) (a ni ai no ao : Z) (zr1 zr2 : list byte),
  length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m a (GzReadBridgeU.zs_cur ni ai no ao zr1 zr2) ->
  rw_cells psegsUS m a (RehostTac.zs_head ni ai (w8at zr1 4) no ao (w8at zr2 4) (firstn 4 zr1) (firstn 4 zr2))
  /\ rw_cells psegsUS m (a + 48) [CB 64 (skipn 12 zr2)].
Proof.
  intros m a ni ai no ao zr1 zr2 L1 L2 H.
  pose proof (cut_4_8e zr1 L1) as E1. pose proof (cut_4_8 zr2 ltac:(lia)) as E2.
  assert (H' : rw_cells psegsUS m a
                 (RehostTac.zs_head ni ai (w8at zr1 4) no ao (w8at zr2 4) (firstn 4 zr1) (firstn 4 zr2)
                  ++ [CB 64 (skipn 12 zr2)])).
  { eapply GzReadBridgeU.rw_cells_rebytes; [exact H| |].
    - cbn [RehostTac.zs_head app cells_wf cell_wf]. rewrite !length_firstn, length_skipn, L1, L2.
      repeat split; reflexivity.
    - unfold RehostTac.zs_head, GzReadBridgeU.zs_cur, GzStateP.c4, GzStateP.c8.
      cbn [app cells_bytes cbytes].
      rewrite !w8at_le8 by lia.
      rewrite E1 at 3. rewrite E2 at 4. rewrite ?app_nil_r, <- ?app_assoc. reflexivity. }
  apply GzReadBridgeU.rw_cells_split2 in H'. destruct H' as [H1 H2].
  split; [exact H1|]. cbn [RehostTac.zs_head cells_size csize] in H2. exact H2.
Qed.

Lemma zs_head_to_cur : forall (m : mem) (a ni ai ti no ao to : Z) (pd1 pd2 rest : list byte),
  length pd1 = 4%nat -> length pd2 = 4%nat -> length rest = 64%nat ->
  rw_cells psegsUS m a (RehostTac.zs_head ni ai ti no ao to pd1 pd2) ->
  rw_cells psegsUS m (a + 48) [CB 64 rest] ->
  rw_cells psegsUS m a (GzReadBridgeU.zs_cur ni ai no ao (pd1 ++ le8 (Z_to_bv 64 ti))
                                            (pd2 ++ le8 (Z_to_bv 64 to) ++ rest)).
Proof.
  intros m a ni ai ti no ao to pd1 pd2 rest L1 L2 L3 H1 H2.
  assert (H : rw_cells psegsUS m a (RehostTac.zs_head ni ai ti no ao to pd1 pd2 ++ [CB 64 rest])).
  { apply GzReadBridgeU.rw_cells_join2; [exact H1|]. cbn [RehostTac.zs_head cells_size csize]. exact H2. }
  eapply GzReadBridgeU.rw_cells_rebytes; [exact H| |].
  - cbn [GzReadBridgeU.zs_cur GzStateP.c4 GzStateP.c8 cells_wf cell_wf].
    rewrite !length_app, length_le8, L1, L2, L3. repeat split; reflexivity.
  - unfold RehostTac.zs_head, GzReadBridgeU.zs_cur, GzStateP.c4, GzStateP.c8.
    cbn [app cells_bytes cbytes]. rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

Lemma zs_cur_to_head_ex : forall (p : Z) (m : mem) (ni ai no ao : Z) (zr1 zr2 : list byte),
  length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (p + 136) (GzReadBridgeU.zs_cur ni ai no ao zr1 zr2) ->
  exists (ti to : Z) (zp1 zp2 : list byte),
    rw_cells psegsUS m (p + 136) (RehostTac.zs_head ni ai ti no ao to zp1 zp2).
Proof.
  intros p m ni ai no ao zr1 zr2 L1 L2 H.
  destruct (zs_cur_to_head m (p + 136) ni ai no ao zr1 zr2 L1 L2 H) as (H1 & _).
  exists (w8at zr1 4), (w8at zr2 4), (firstn 4 zr1), (firstn 4 zr2). exact H1.
Qed.
