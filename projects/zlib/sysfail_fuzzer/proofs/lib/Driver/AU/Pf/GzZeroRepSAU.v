(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU GzLeafStateAU GzLeafKeepAU GzLeafRebuildAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation wmono := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono.

Lemma rw_cells_cb1Z : forall (m : mem) A n b,
  rw_cells psegsAUS m A [CB n b] <->
  length b = n /\ bytes_at psegsAUS m A b /\ wr_at psegsAUS m A (Z.of_nat n).
Proof.
  intros m A n b. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize].
  rewrite app_nil_r, Nat.add_0_r. tauto.
Qed.

Lemma rw_cells_cb3Z : forall (m : mem) A n1 b1 n2 b2 n3 b3,
  rw_cells psegsAUS m A [CB n1 b1; CB n2 b2; CB n3 b3] <->
  (length b1 = n1 /\ length b2 = n2 /\ length b3 = n3) /\ bytes_at psegsAUS m A (b1 ++ b2 ++ b3)
  /\ wr_at psegsAUS m A (Z.of_nat (n1 + (n2 + n3))).
Proof.
  intros m A n1 b1 n2 b2 n3 b3. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize].
  rewrite app_nil_r, Nat.add_0_r. tauto.
Qed.

Lemma bytes_at_agreeZ : forall (m m' : mem) A bs,
  bytes_at psegsAUS m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) ->
  bytes_at psegsAUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & Hb) Ha. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (Hb i Hi). unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma splice0_repeatZ : forall (bs : list Z) (N : nat), (N <= length bs)%nat ->
  splice bs 0 (repeat 0 N) = repeat 0 N ++ skipn N bs.
Proof.
  intros bs N HN. unfold splice, zfirst, zskip, zlen. rewrite repeat_length.
  cbn [Z.to_nat firstn app]. rewrite Z.add_0_l, Nat2Z.id. reflexivity.
Qed.

Section GzZeroRepSAU.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma buf_okA_widenZ : forall (m : mem) (L : N -> option ablk3) (b : N) (s1 : list Z) (ia n : Z),
    buf_okA m L (Some (b, s1)) ia 0 0 -> 0 <= n <= zlen s1 ->
    bytes_at psegsAUS m ia (GzStateP.zbytes (firstn (Z.to_nat n) s1)) ->
    buf_okA m L (Some (b, s1)) ia 0 n.
  Proof.
    intros m L b s1 ia n (Hblk & _ & Hh & (j1 & j2 & Hc) & Hsh) Hn Hz. unfold zlen in Hn.
    apply rw_cells_cb3Z in Hc. destruct Hc as ((L1 & L2 & L3) & Hb & Hw).
    assert (Ej1 : j1 = []) by (apply length_zero_iff_nil; rewrite L1; reflexivity). subst j1.
    assert (Esl : gz_slice s1 0 0 = []) by reflexivity. rewrite Esl in Hb. cbn [GzStateP.zbytes map app] in Hb.
    set (N := Z.to_nat n) in *.
    assert (Esl' : gz_slice s1 0 n = firstn N s1) by (unfold gz_slice; rewrite Z.sub_0_r; reflexivity).
    split; [exact Hblk|]. split; [lia|]. split; [lia|]. split; [| exact Hsh].
    exists [], (skipn N j2).
    apply rw_cells_cb3Z. rewrite Esl'.
    assert (LF : length (GzStateP.zbytes (firstn N s1)) = N)
      by (unfold GzStateP.zbytes; rewrite map_length, firstn_length_le; lia).
    split; [split; [reflexivity| split; [rewrite LF, Z.sub_0_r; reflexivity| rewrite skipn_length; lia]]|].
    split.
    - cbn [app]. apply bytes_at_app. split; [exact Hz|]. rewrite LF.
      rewrite <- (firstn_skipn N j2) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb2].
      rewrite firstn_length_le in Hb2 by lia. exact Hb2.
    - replace (Z.of_nat (Z.to_nat 0 + (Z.to_nat (n - 0) + (length s1 - Z.to_nat n))))
        with (Z.of_nat (Z.to_nat 0 + (Z.to_nat (0 - 0) + (length s1 - Z.to_nat 0)))) by lia.
      exact Hw.
  Qed.

  Lemma buf_okA_memset0Z : forall (m m' : mem) (L : N -> option ablk3) (b : N) (bs : list Z) (ia n : Z),
    buf_okA m L (Some (b, bs)) ia 0 0 -> 0 < n <= zlen bs ->
    wmono psegsAUS m m' ->
    (forall a, ia + n <= a < ia + zlen bs -> m' (wa a) = m (wa a)) ->
    (forall a, ia <= a < ia + zlen bs -> m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
    rw_cells psegsAUS m' ia [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
    buf_okA m' L (Some (b, splice bs 0 (repeat 0 (Z.to_nat n)))) ia 0 n.
  Proof.
    intros m m' L b bs ia n (Hblk & _ & Hh & (j1 & j2 & Hc) & (SZ & RV)) Hn WM Ha Hs Hz.
    unfold zlen in Hn, Ha, Hs.
    set (N := Z.to_nat n) in *.
    assert (EN : Z.of_nat N = n) by (unfold N; lia).
    assert (NL : (N <= length bs)%nat) by lia.
    rewrite (splice0_repeatZ bs N NL).
    assert (LS : length (repeat 0 N ++ skipn N bs) = length bs)
      by (rewrite app_length, repeat_length, skipn_length; lia).
    apply rw_cells_cb3Z in Hc. destruct Hc as ((L1 & L2 & L3) & Hb & Hw).
    pose proof (rw_cells_bound psegsAUS _ _ _ Hz) as [B0 _].
    apply rw_cells_cb1Z in Hz. destruct Hz as (_ & Hzb & _).
    assert (Ej1 : j1 = []) by (apply length_zero_iff_nil; rewrite L1; reflexivity).
    subst j1.
    assert (Esl : gz_slice bs 0 0 = []) by reflexivity. rewrite Esl in Hb. cbn [GzStateP.zbytes map app] in Hb.
    assert (Lj2 : length j2 = length bs) by (rewrite L3; lia).
    assert (Esl' : gz_slice (repeat 0 N ++ skipn N bs) 0 n = repeat 0 N).
    { unfold gz_slice. rewrite Z.sub_0_r. fold N. cbn [Z.to_nat skipn].
      rewrite firstn_app, repeat_length, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
      apply firstn_all2. rewrite repeat_length. lia. }
    split; [rewrite LS; exact Hblk|]. split; [lia|]. split; [rewrite LS; lia|].
    split.
    - exists [], (skipn N j2).
      apply rw_cells_cb3Z. rewrite Esl'.
      assert (Ez : GzStateP.zbytes (repeat 0 N) = repeat (Z_to_bv 8 0) N) by (unfold GzStateP.zbytes; apply map_repeat).
      rewrite Ez.
      split; [split; [reflexivity| split; [rewrite repeat_length, Z.sub_0_r; reflexivity
                                         | rewrite skipn_length, LS; lia]]|].
      split.
      + cbn [app]. apply bytes_at_app. split; [exact Hzb|].
        rewrite repeat_length.
        rewrite <- (firstn_skipn N j2) in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb2].
        rewrite firstn_length_le in Hb2 by lia.
        apply (bytes_at_agreeZ m m' _ _ Hb2). intros a Har. apply Ha.
        rewrite skipn_length in Har. lia.
      + pose proof (Frame.wr_at_transport psegsAUS m m' ia _ Hw WM) as Hw'.
        replace (Z.of_nat (Z.to_nat 0 + (Z.to_nat (n - 0) + (length (repeat 0 N ++ skipn N bs) - Z.to_nat n))))
          with (Z.of_nat (Z.to_nat 0 + (Z.to_nat (0 - 0) + (length bs - Z.to_nat 0)))) by (rewrite LS; lia).
        exact Hw'.
    - rewrite LS. split; [| exact RV].
      apply (shz_agreeA psegsAUS m m' ia _ B0 SZ); [apply Hs; lia|].
      intros x Hx. apply Hs. exact Hx.
  Qed.

  Lemma gzrepA_passZ : forall (m m' : mem) (L : N -> option ablk3) (p : Z) (g0 : gzst) (b : N) (s1 : list Z) (n : Z)
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GZA_DEFREP_HEAP_FRAME gz_defrep -> GZA_INFREP_HEAP_FRAME gz_infrep ->
    gzrepA gz_defrep gz_infrep m L p g0 -> gzrestA gz_defrep gz_infrep m L p g0 pa ma ia oa -> gz_ranges g0 ->
    gz_in g0 = Some (b, s1) -> gz_in_live g0 = (0, 0) -> GzStateP.gz_bufs g0 = true -> gz_mode g0 = GZ_WRITE ->
    0 < n < 2^31 -> n <= zlen s1 ->
    bytes_at psegsAUS m ia (GzStateP.zbytes (firstn (Z.to_nat n) s1)) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' ->
    gz_stw_keepA L p g0 m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) pa ma ia oa nx st jk
                              hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrepA gz_defrep gz_infrep m' L p (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)).
  Proof.
    intros m m' L p g0 b s1 n pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Hrest Hr Ein
           Hlive Bf Hmd Hn Hns Hz L1 L2 L3 L4 WM Ha Hc.
    set (g1 := gz_set_next_in (GpBuf 0) (gz_set_avail_in n g0)) in *.
    destruct Hrest as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
    destruct (Hbuf Bf) as [Hbi Hbo]. rewrite Ein, Hlive in Hbi. cbn [fst snd] in Hbi.
    apply (gzrepA_rebuild gz_defrep gz_infrep m m' L p g0 g1 pa ma ia oa nx st jk hw ef rs fn ni no ao
             pad1 pad2 zr1 zr2 FDH FIH Hrep).
    - unfold GzStateRebuildP.gz_same_blocks, g1. cbn [gz_set_next_in gz_set_avail_in gz_self gz_path_blk gz_path gz_in
        gz_out gz_strm gz_msg]. repeat split. left. reflexivity.
    - split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hpsh|]. split; [exact Hmsg|]. split; [| exact Hst].
      intros _. split; [| exact Hbo].
      assert (El : gz_in_live g1 = (0, 0 + n)).
      { unfold gz_in_live, g1. cbn [gz_set_next_in gz_set_avail_in gz_next_in gz_avail_in].
        rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)). reflexivity. }
      change (gz_in g1) with (gz_in g0). rewrite El, Ein. cbn [fst snd]. rewrite Z.add_0_l.
      apply (buf_okA_widenZ m L b s1 ia n Hbi ltac:(lia) Hz).
    - revert Hr Hn. unfold gz_ranges, g1, gz_u32. cbn -[gz_s32 gz_s64]. intuition lia.
    - intros E. exfalso. change (GzStateP.gz_bufs g1) with (GzStateP.gz_bufs g0) in E. congruence.
    - right. exact Hmd.
    - exact L1.
    - exact L2.
    - exact L3.
    - exact L4.
    - exact WM.
    - exact Ha.
    - exact Hc.
  Qed.
End GzZeroRepSAU.
