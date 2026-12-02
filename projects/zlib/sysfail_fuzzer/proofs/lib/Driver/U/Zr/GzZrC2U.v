(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Notation PS := GzCallConcU.gzc_psegsU.

Lemma rw_cells_cb1 : forall (m : mem) A n b,
  rw_cells PS m A [CB n b] <-> length b = n /\ bytes_at PS m A b /\ wr_at PS m A (Z.of_nat n).
Proof.
  intros m A n b. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize].
  rewrite app_nil_r, Nat.add_0_r. tauto.
Qed.

Lemma rw_cells_cb3 : forall (m : mem) A n1 b1 n2 b2 n3 b3,
  rw_cells PS m A [CB n1 b1; CB n2 b2; CB n3 b3] <->
  (length b1 = n1 /\ length b2 = n2 /\ length b3 = n3) /\ bytes_at PS m A (b1 ++ b2 ++ b3)
  /\ wr_at PS m A (Z.of_nat (n1 + (n2 + n3))).
Proof.
  intros m A n1 b1 n2 b2 n3 b3. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize].
  rewrite app_nil_r, Nat.add_0_r. tauto.
Qed.

Lemma bytes_at_agree : forall (m m' : mem) A bs,
  bytes_at PS m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at PS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & Hb) Ha. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (Hb i Hi). unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma splice0_repeat : forall (bs : list Z) (N : nat), (N <= length bs)%nat ->
  splice bs 0 (repeat 0 N) = repeat 0 N ++ skipn N bs.
Proof.
  intros bs N HN. unfold splice, zfirst, zskip, zlen. rewrite repeat_length. cbn [Z.to_nat firstn app].
  rewrite Z.add_0_l, Nat2Z.id. reflexivity.
Qed.

Lemma buf_ok_memset0 : forall (m m' : mem) (L : N -> option block) (b : N) (bs : list Z) (ia n : Z),
  buf_ok PS m L (Some (b, bs)) ia 0 0 -> 0 < n <= zlen bs ->
  Frame.wmono PS m m' ->
  (forall a, ia + n <= a < ia + zlen bs -> m' (wa a) = m (wa a)) ->
  rw_cells PS m' ia [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
  buf_ok PS m' L (Some (b, splice bs 0 (repeat 0 (Z.to_nat n)))) ia 0 n.
Proof.
  intros m m' L b bs ia n (Hblk & _ & Hh & j1 & j2 & Hc) Hn WM Ha Hz.
  unfold zlen in Hn, Ha.
  set (N := Z.to_nat n) in *.
  assert (EN : Z.of_nat N = n) by (unfold N; lia).
  assert (NL : (N <= length bs)%nat) by lia.
  rewrite (splice0_repeat bs N NL).
  assert (LS : length (repeat 0 N ++ skipn N bs) = length bs)
    by (rewrite app_length, repeat_length, skipn_length; lia).
  apply rw_cells_cb3 in Hc. destruct Hc as ((L1 & L2 & L3) & Hb & Hw).
  apply rw_cells_cb1 in Hz. destruct Hz as (_ & Hzb & _).
  assert (Ej1 : j1 = []) by (apply length_zero_iff_nil; rewrite L1; reflexivity).
  subst j1.
  assert (Esl : gz_slice bs 0 0 = []) by reflexivity. rewrite Esl in Hb. cbn [zbytes map app] in Hb.
  assert (Lj2 : length j2 = length bs) by (rewrite L3; lia).
  assert (Esl' : gz_slice (repeat 0 N ++ skipn N bs) 0 n = repeat 0 N).
  { unfold gz_slice. rewrite Z.sub_0_r. fold N. cbn [Z.to_nat skipn].
    rewrite firstn_app, repeat_length, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    apply firstn_all2. rewrite repeat_length. lia. }
  split; [rewrite LS; exact Hblk|]. split; [lia|]. split; [rewrite LS; lia|].
  exists [], (skipn N j2).
  apply rw_cells_cb3. rewrite Esl'.
  assert (Ez : zbytes (repeat 0 N) = repeat (Z_to_bv 8 0) N) by (unfold zbytes; apply map_repeat).
  rewrite Ez.
  split; [split; [reflexivity| split; [rewrite repeat_length, Z.sub_0_r; reflexivity| rewrite skipn_length, LS; lia]]|].
  split.
  - cbn [app]. apply bytes_at_app. split; [exact Hzb|].
    rewrite repeat_length.
    rewrite <- (firstn_skipn N j2) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb2].
    rewrite firstn_length_le in Hb2 by lia.
    apply (bytes_at_agree m m' _ _ Hb2). intros a Har. apply Ha.
    rewrite skipn_length in Har. lia.
  - pose proof (wr_at_transport PS m m' ia _ Hw WM) as Hw'.
    replace (Z.of_nat (Z.to_nat 0 + (Z.to_nat (n - 0) + (length (repeat 0 N ++ skipn N bs) - Z.to_nat n))))
      with (Z.of_nat (Z.to_nat 0 + (Z.to_nat (0 - 0) + (length bs - Z.to_nat 0)))) by (rewrite LS; lia).
    exact Hw'.
Qed.
