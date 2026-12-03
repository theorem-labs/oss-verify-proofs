(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import G_in_append.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA GzHandleSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac dlia := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
#[local] Abbreviation psegsS := DAUSImg.psegsAUS.

Lemma rw_cells_upd3 : forall (m m' : mem) A (c0 c1 c2 : list cell) (x1 x2 x3 y1 y2 y3 : cell),
  rw_cells psegsS m A (c0 ++ x1 :: c1 ++ x2 :: x3 :: c2) -> Frame.wmono psegsS m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size c0) -> m' (wa a) = m (wa a)) ->
  (forall a, A + Z.of_nat (cells_size c0 + csize x1) <= a < A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1) ->
     m' (wa a) = m (wa a)) ->
  (forall a, A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2 + csize x3) <= a
             < A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2 + csize x3 + cells_size c2) ->
     m' (wa a) = m (wa a)) ->
  csize y1 = csize x1 -> csize y2 = csize x2 -> csize y3 = csize x3 ->
  rw_cells psegsS m' (A + Z.of_nat (cells_size c0)) [y1] ->
  rw_cells psegsS m' (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1)) [y2] ->
  rw_cells psegsS m' (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2)) [y3] ->
  rw_cells psegsS m' A (c0 ++ y1 :: c1 ++ y2 :: y3 :: c2).
Proof.
  intros m m' A c0 c1 c2 x1 x2 x3 y1 y2 y3 H WM A0 A1 A2 S1 S2 S3 Y1 Y2 Y3.
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as (H0 & H).
  change (x1 :: c1 ++ x2 :: x3 :: c2) with ([x1] ++ (c1 ++ [x2] ++ [x3] ++ c2)) in H.
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as (_ & H).
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as (H1 & H).
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as (_ & H).
  apply Malloc_ifaceP.rw_cells_app in H. destruct H as (_ & H2).
  cbn [cells_size] in H1, H2.
  apply Malloc_ifaceP.rw_cells_app. split.
  { apply (rw_cells_agree psegsS m m' A c0 H0 WM). exact A0. }
  change (y1 :: c1 ++ y2 :: y3 :: c2) with ([y1] ++ (c1 ++ [y2] ++ [y3] ++ c2)).
  apply Malloc_ifaceP.rw_cells_app. split; [exact Y1 |].
  apply Malloc_ifaceP.rw_cells_app. split.
  { cbn [cells_size]. rewrite S1.
    replace (A + Z.of_nat (cells_size c0) + Z.of_nat (csize x1 + 0)) with (A + Z.of_nat (cells_size c0 + csize x1)) in H1 |- *
      by lia.
    apply (rw_cells_agree psegsS m m' _ c1 H1 WM). intros a Ha. apply A1. lia. }
  apply Malloc_ifaceP.rw_cells_app. split.
  { cbn [cells_size]. rewrite S1.
    replace (A + Z.of_nat (cells_size c0) + Z.of_nat (csize x1 + 0) + Z.of_nat (cells_size c1))
      with (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1)) by lia. exact Y2. }
  apply Malloc_ifaceP.rw_cells_app. split.
  { cbn [cells_size]. rewrite S1, S2.
    replace (A + Z.of_nat (cells_size c0) + Z.of_nat (csize x1 + 0) + Z.of_nat (cells_size c1) + Z.of_nat (csize x2 + 0))
      with (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2)) by lia. exact Y3. }
  cbn [cells_size]. rewrite S1, S2, S3.
  replace (A + Z.of_nat (cells_size c0) + Z.of_nat (csize x1 + 0) + Z.of_nat (cells_size c1) + Z.of_nat (csize x2 + 0)
             + Z.of_nat (csize x3 + 0))
    with (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2 + csize x3)) in H2 |- * by lia.
  apply (rw_cells_agree psegsS m m' _ c2 H2 WM). intros a Ha. apply A2. lia.
Qed.

Section InAppend.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GZA_DEFREP_HEAP_FRAME gz_defrep.
  Hypothesis FIH : GZA_INFREP_HEAP_FRAME gz_infrep.

  Lemma append_rep : forall (m m' : mem) (ceiling:Z) L p g b s k_in (bs : list Z) (ni : gzptr) (have : Z),
    gzrepA gz_defrep gz_infrep m L p g -> NoDup (gz_blks g) -> gz_size g <> 0 ->
    gz_in g = Some (b, s) -> L b = Some k_in ->
    (forall b' k', In b' (gz_owned g) -> b' <> b -> L b' = Some k' ->
       ab3_addr k' + ab3_size k' <= ab3_addr k_in \/ ab3_addr k_in + Z.of_nat (length s) <= ab3_addr k') ->
    (gz_avail_in g <> 0 -> exists q, gz_next_in g = GpBuf q) ->
    ni = (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g) -> have = GzWrite_m.ptr_off ni + gz_avail_in g ->
    0 < gz_avail_in g + GzWrite_m.zlen bs -> have + GzWrite_m.zlen bs <= Z.of_nat (length s) -> gz_avail_in g + GzWrite_m.zlen bs < 2^32 ->
    gz_pos g + gz_skip g + gz_have g + GzWrite_m.zlen bs <= GZ_OFF_MAX ->
    GzWrite_m.byte_list bs ->
    (forall b' k', In b' (gz_blks g) -> L b' = Some k' -> 0 <= ab3_addr k' /\ ab3_addr k' + ab3_size k' <= ceiling) ->
    (forall b' k', In b' (gz_blks g) -> L b' = Some k' -> ab3_addr k' <= ceiling) ->
    0 <= p -> p + 248 <= ceiling -> ceiling < 2^47 ->
    (forall a, 0 <= a <= ceiling -> m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
    Frame.wmono psegsS m m' ->
    (forall a, 0 <= a < ceiling -> ~ (p + 16 <= a < p + 24) -> ~ (p + 136 <= a < p + 148) ->
       ~ (ab3_addr k_in + have <= a < ab3_addr k_in + have + GzWrite_m.zlen bs) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsS m' (p + 16) [c8 (SysState.s64 (gz_pos g + GzWrite_m.zlen bs))] ->
    rw_cells psegsS m' (p + 136) [c8 (gz_ptr_val (ab3_addr k_in) ni)] ->
    rw_cells psegsS m' (p + 144) [c4 (gz_avail_in g + GzWrite_m.zlen bs)] ->
    rw_cells psegsS m' (ab3_addr k_in + have) [CB (length bs) (zbytes bs)] ->
    gzrepA gz_defrep gz_infrep m' L p
      (gz_set_pos (SysState.s64 (gz_pos g + GzWrite_m.zlen bs)) (gz_set_avail_in (gz_avail_in g + GzWrite_m.zlen bs)
         (gz_set_in (GzWrite_m.buf_set (gz_in g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) have bs)) (gz_set_next_in ni g)))).
  Proof.
    intros m m' ceiling L p g b s k_in bs ni have Hrep ND SZ IN Lk HD NIB ENI EHV BNE HK AVU PBI BYB HBND BLKBASE P0 Ptop TMAX SH WM AG C16 C136 C144 CIN.
    assert (KP : 0 <= GzWrite_m.zlen bs) by apply Nat2Z.is_nonneg.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni0 & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap & Hblk).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as (HP0 & HP1). cbn [gz_cells cells_size csize c4 c8] in HP1.
    destruct Hrest as (Hpb & Hpc & HPS & Hmsg & Hbuf & Hst).
    assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ).
    pose proof Hr as Hr0. unfold gz_ranges in Hr0.
    destruct Hr0 as (_ & _ & _ & _ & RSZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV & _).
    unfold gz_u32 in RSZ, RAV.
    assert (NIQ : exists q, ni = GpBuf q).
    { subst ni. destruct (gz_avail_in g =? 0) eqn:A0; [exists 0; reflexivity |].
      apply NIB. apply Z.eqb_neq. exact A0. }
    destruct NIQ as (q & NQ).
    assert (LIVE : gz_in_live g = (q, have)).
    { unfold gz_in_live. rewrite EHV, NQ. cbn [GzWrite_m.ptr_off].
      rewrite ENI in NQ. revert NQ.
      destruct (gz_avail_in g =? 0) eqn:A0; intros NQ.
      - apply Z.eqb_eq in A0. injection NQ as <-. rewrite A0.
        destruct (gz_next_in g); reflexivity.
      - rewrite NQ. reflexivity. }
    assert (Q0 : 0 <= q).
    { destruct (Hbuf BT) as (Hin & _). rewrite IN, LIVE in Hin. cbn [fst snd] in Hin.
      destruct Hin as (_ & (H0 & _) & _). exact H0. }
    destruct (Hbuf BT) as (Hin & Hout).
    rewrite IN, LIVE in Hin. cbn [fst snd] in Hin.
    destruct Hin as ((k0 & Lk0 & Ak0 & Sk0) & (Hlo & Hlh) & Hh & (j1 & j2 & Hic) & HINSH).
    rewrite Lk in Lk0. injection Lk0 as <-. subst ia.
    assert (HBIN : 0 <= ab3_addr k_in /\ ab3_addr k_in + ab3_size k_in <= ceiling)
      by (apply (HBND b k_in); [apply in_cons; exact (in_owned_in g b s IN) | exact Lk]).
    set (ia := ab3_addr k_in) in *.
    set (K := GzWrite_m.zlen bs) in *.
    assert (KL : Z.of_nat (length bs) = K) by reflexivity.
    assert (APIN : ab3_addr k_in + ab3_size k_in <= p \/ p + 248 <= ab3_addr k_in)
      by exact (Hap b k_in (in_owned_in g b s IN) Lk).
    assert (AW : forall b' k' a, In b' (gz_owned g) -> b' <> b -> L b' = Some k' ->
              ab3_addr k' <= a < ab3_addr k' + ab3_size k' -> m' (wa a) = m (wa a)).
    { intros b' k' a Hb' Hne Hk' Ha. pose proof (Hap b' k' Hb' Hk') as P1. pose proof (HD b' k' Hb' Hne Hk') as P2.
      pose proof (HBND b' k' ltac:(apply in_cons; exact Hb') Hk') as P3.
      apply AG; lia. }
    pose proof Hic as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HSL & Hj2 & _).
    assert (NIC : rw_cells psegsS m' ia
              [CB (Z.to_nat q) j1;
               CB (Z.to_nat (have + K - q)) (zbytes (gz_slice (GzWrite_m.splice s have bs) q (have + K)));
               CB (length (GzWrite_m.splice s have bs) - Z.to_nat (have + K)) (skipn (length bs) j2)]).
    { change [CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have)); CB (length s - Z.to_nat have) j2]
        with ([CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have))]
              ++ [CB (length s - Z.to_nat have) j2]) in Hic.
      apply Malloc_ifaceP.rw_cells_app in Hic. destruct Hic as (HA & HB).
      cbn [cells_size csize] in HB.
      replace (ia + Z.of_nat (Z.to_nat q + (Z.to_nat (have - q) + 0))) with (ia + have) in HB by lia.
      assert (HB2 : rw_cells psegsS m (ia + have) ([CB (length bs) (firstn (length bs) j2)]
                                                ++ [CB (length s - Z.to_nat have - length bs) (skipn (length bs) j2)])).
      { apply (InitMem.rw_cells_recast psegsS m _ _ _ HB).
        - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn. repeat split; lia.
        - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
        - cbn [cells_size csize app]. lia. }
      apply Malloc_ifaceP.rw_cells_app in HB2. destruct HB2 as (_ & HT). cbn [cells_size csize] in HT.
      assert (HA' : rw_cells psegsS m' ia [CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have))]).
      { apply (rw_cells_agree psegsS m m' ia _ HA WM). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG; lia. }
      assert (HT' : rw_cells psegsS m' (ia + have + Z.of_nat (length bs + 0))
                      [CB (length s - Z.to_nat have - length bs) (skipn (length bs) j2)]).
      { apply (rw_cells_agree psegsS m m' _ _ HT WM). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG; lia. }
      assert (J : rw_cells psegsS m' ia
                    ([CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have))]
                     ++ [CB (length bs) (zbytes bs)]
                     ++ [CB (length s - Z.to_nat have - length bs) (skipn (length bs) j2)])).
      { apply Malloc_ifaceP.rw_cells_app. split; [exact HA' |].
        cbn [cells_size csize].
        replace (ia + Z.of_nat (Z.to_nat q + (Z.to_nat (have - q) + 0))) with (ia + have) by lia.
        apply Malloc_ifaceP.rw_cells_app. split; [exact CIN |].
        cbn [cells_size csize]. exact HT'. }
      apply (InitMem.rw_cells_recast psegsS m' _ _ _ J).
      - cbn [cells_wf cell_wf]. rewrite splice_length by lia. rewrite slice_splice_app by lia.
        unfold zbytes. rewrite length_map, length_app, length_skipn.
        unfold gz_slice. rewrite length_firstn, length_skipn. repeat split; dlia.
      - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite slice_splice_app by lia. rewrite zbytes_app.
        rewrite <- !app_assoc. reflexivity.
      - cbn [cells_size csize app]. rewrite splice_length by lia. dlia. }
    set (g' := gz_set_pos (SysState.s64 (gz_pos g + K)) (gz_set_avail_in (gz_avail_in g + K)
                 (gz_set_in (GzWrite_m.buf_set (gz_in g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) have bs)) (gz_set_next_in ni g)))).
    assert (G_IN : gz_in g' = Some (b, GzWrite_m.splice s have bs)) by (subst g'; cbn; rewrite IN; reflexivity).
    assert (G_AV : gz_avail_in g' = gz_avail_in g + K) by reflexivity.
    assert (G_NI : gz_next_in g' = ni) by reflexivity.
    assert (AV0 : (gz_avail_in g + K =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (G_LIVE : gz_in_live g' = (q, have + K)).
    { unfold gz_in_live. rewrite G_NI, NQ, G_AV, AV0. cbv beta iota. f_equal.
      rewrite EHV, NQ. cbn [GzWrite_m.ptr_off]. lia. }
    assert (G_OWN : gz_owned g' = gz_owned g).
    { unfold gz_owned, gz_blks. rewrite G_IN, IN. reflexivity. }
    assert (RHV : gz_u32 (gz_have g)) by (unfold gz_ranges in Hr; tauto).
    assert (RPS : gz_s64 (gz_pos g)) by (unfold gz_ranges in Hr; tauto).
    assert (RPB : gz_posbound g) by (unfold gz_ranges in Hr; tauto).
    unfold gz_posbound in RPB. unfold gz_u32 in RHV. unfold gz_s64 in RPS.
    assert (S64E : SysState.s64 (gz_pos g + K) = gz_pos g + K).
    { apply s64_id. pose proof PBI as PBI'. pose proof RPB as RPB'. unfold GZ_OFF_MAX in PBI', RPB'. lia. }
    assert (G_PB : gz_posbound g').
    { unfold gz_posbound.
      change (gz_skip g') with (gz_skip g). change (gz_have g') with (gz_have g).
      change (gz_pos g') with (SysState.s64 (gz_pos g + K)). rewrite S64E. lia. }
    assert (G_BY : gz_bytes_ok g').
    { assert (BY0 : gz_bytes_ok g) by (unfold gz_ranges in Hr; tauto).
      unfold gz_bytes_ok in BY0 |- *.
      change (gz_path g') with (gz_path g). change (gz_msg g') with (gz_msg g). change (gz_out g') with (gz_out g).
      rewrite G_IN. rewrite IN in BY0.
      destruct BY0 as (B1 & B2 & B3 & B4). split; [exact B1 |]. split; [exact B2 |]. split; [| exact B4].
      cbv beta iota. apply splice_bytes; [exact B3 | exact BYB]. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni0, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs |].
    split.
    { rewrite gz_cells_cut. rewrite gz_cells_cut in Hc.
      change (gzc_pre g' oa nx pad1) with (gzc_pre g oa nx pad1).
      change (gzc_mid g' pa ma ia oa st jk hw ef rs fn pad2) with (gzc_mid g pa ma ia oa st jk hw ef rs fn pad2).
      change (gzc_post g' oa no ao zr1 zr2) with (gzc_post g oa no ao zr1 zr2).
      rewrite G_AV, AV0, G_NI.
      apply (rw_cells_upd3 m m' p _ _ _ _ _ _ _ _ _ Hc WM).
      - intros a Ha. cbn [gzc_pre cells_size csize c4 c8] in Ha. apply AG; lia.
      - intros a Ha. cbn [gzc_pre gzc_mid cells_size csize c4 c8] in Ha. apply AG; lia.
      - intros a Ha. cbn [gzc_pre gzc_mid gzc_post cells_size csize c4 c8] in Ha. apply AG; lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - cbn [gzc_pre cells_size csize c4 c8]. exact C16.
      - cbn [gzc_pre gzc_mid cells_size csize c4 c8]. exact C136.
      - cbn [gzc_pre gzc_mid cells_size csize c4 c8]. exact C144. }
    do 4 (split; [assumption |]).
    split.
    { revert Hr G_PB G_BY. unfold gz_ranges. subst g'.
      cbn -[gz_u32 gz_s32 gz_s64 SysState.s64 gz_posbound gz_bytes_ok].
      pose proof (s64_range (gz_pos g + K)) as R64. unfold gz_u32 in *. intros Hr G_PB G_BY.
      first [ clear - Hr G_PB G_BY R64 AVU KP; intuition (first [exact G_PB | exact G_BY | lia])
            | intuition (first [exact G_PB | exact G_BY | lia]) ]. }
    split.
    { split; [exact Hpb |]. split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree psegsS m m' pa _ Hpc WM). intros a Ha.
        apply (AW _ k a (in_owned_path g)); [| exact Hk |].
        - apply (in_ne_others g b s _ ND IN). left. reflexivity.
        - cbn [cells_size csize] in Ha. lia. }
      split.
      { destruct Hpb as (k & Hk & A & N). pose proof (HBND _ _ (in_cons _ _ _ (in_owned_path g)) Hk) as Bounds.
        apply (blk_shA_agree m m' pa _ ltac:(lia) HPS); [apply SH;lia|intros x Hx;apply SH;lia]. }
      split.
      { unfold msg_okA in *. change (gz_msg g') with (gz_msg g). change (gz_err g') with (gz_err g).
        destruct (gz_msg g) as [|bm sm] eqn:Em; [exact Hmsg |].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & HcM & HSM). split; [exact He |]. split; [exists k; auto |]. split.
        2:{ pose proof (HBND _ _ (in_cons _ _ _ (in_owned_msg g bm sm Em)) Hk) as Bounds.
            apply (blk_shA_agree m m' ma _ ltac:(lia) HSM); [apply SH;lia|intros x Hx;apply SH;lia]. }
        apply (rw_cells_agree psegsS m m' ma _ HcM WM). intros a Ha.
        apply (AW bm k a (in_owned_msg g bm sm Em)); [| exact Hk |].
        - apply (in_ne_others g b s _ ND IN). right. right. left. rewrite Em. left. reflexivity.
        - cbn [cells_size csize] in Ha. lia. }
      split.
      { intros _. split.
        - rewrite G_IN, G_LIVE. cbn [fst snd]. split; [exists k_in; split; [exact Lk | split; [reflexivity |]] |].
          { rewrite splice_length by lia. exact Sk0. }
          split; [lia |]. split; [rewrite splice_length by lia; lia |].
          split; [exists j1, (skipn (length bs) j2); exact NIC|].
          rewrite splice_length by lia. apply (blk_shA_agree m m' ia (Z.of_nat (length s)) ltac:(lia) HINSH); [apply SH;lia|intros;apply SH;lia].
        - change (gz_out g') with (gz_out g). change (gz_out_live g') with (gz_out_live g).
          apply (buf_okA_agree m m' L L _ _ _ _ Hout WM); [intros;reflexivity| |].
          2:{ intros bo so k E Hk. pose proof (HBND _ _ (in_cons _ _ _ (in_owned_out g bo so E)) Hk) as Bnd.
              rewrite E in Hout; cbn in Hout. destruct Hout as ((k0 & Eq & _ & Bound) & _). rewrite Hk in Eq; injection Eq as <-; apply SH;lia. }
          intros bo so k a E Hk Ha. split; [|apply SH; pose proof (HBND _ _ (in_cons _ _ _ (in_owned_out g bo so E)) Hk); lia].
          apply (AW bo k a (in_owned_out g bo so E)); [| exact Hk | exact Ha].
          apply (in_ne_others g b s _ ND IN). right. left. rewrite E. left. reflexivity. }
      { unfold gz_strm_okA in *. change (gz_strm g') with (gz_strm g).
        destruct (gz_strm g) as [|z ds|z sti] eqn:Es; [exact I | |].
        - destruct Hst as [Hd Hkb]. split; [| exact Hkb].
          apply (FDH m m' L L (p + 136) z ds Hd); [intros;reflexivity | exact WM | | |].
          3:{ intros b0 k HB HK0. assert (Ho: In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es;exact HB).
               pose proof (HBND _ _ (in_cons _ _ _ (in_owned_strm g b0 Ho)) HK0) as Bnd.
               apply SH. split;[lia|]. destruct (Z_lt_le_dec 0 (ab3_size k)); [lia|].
                
               apply BLKBASE with (b':=b0) (k':=k); [apply in_cons;exact (in_owned_strm g b0 Ho)|exact HK0]. }
          2:{ intros;apply SH;lia. }
          intros a [Hz | (b' & k' & Hb' & Hk2 & Hra)].
          + split; [|apply SH;unfold gz_zs_kept in Hz;lia]. apply AG; unfold gz_zs_kept in Hz;
              [ first [clear - Hz P0 Ptop; lia | lia] | first [clear - Hz; lia | lia] | first [clear - Hz; lia | lia]
              | first [clear - Hz APIN HK Sk0 Hlo Hlh Q0 KP; lia | lia] ].
          + assert (Ho : In b' (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb').
            split; [|apply SH; pose proof (HBND _ _ (in_cons _ _ _ (in_owned_strm g b' Ho)) Hk2);lia].
            apply (AW b' k' a (in_owned_strm g b' Ho)); [| exact Hk2 | exact Hra].
            apply (in_ne_others g b s _ ND IN). right. right. right. exact Ho.
        - apply (FIH m m' L L (p + 136) z sti Hst); [intros;reflexivity | exact WM | | |].
          3:{ intros b0 k HB HK0. assert (Ho: In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es;exact HB).
               pose proof (HBND _ _ (in_cons _ _ _ (in_owned_strm g b0 Ho)) HK0) as Bnd.
               apply SH. split;[lia|]. destruct (Z_lt_le_dec 0 (ab3_size k)); [lia|].
                
               apply BLKBASE with (b':=b0) (k':=k); [apply in_cons;exact (in_owned_strm g b0 Ho)|exact HK0]. }
          2:{ intros;apply SH;lia. }
          intros a [Hz | (b' & k' & Hb' & Hk2 & Hra)].
          + split; [|apply SH;unfold gz_zs_kept in Hz;lia]. apply AG; unfold gz_zs_kept in Hz;
              [ first [clear - Hz P0 Ptop; lia | lia] | first [clear - Hz; lia | lia] | first [clear - Hz; lia | lia]
              | first [clear - Hz APIN HK Sk0 Hlo Hlh Q0 KP; lia | lia] ].
          + assert (Ho : In b' (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb').
            split; [|apply SH; pose proof (HBND _ _ (in_cons _ _ _ (in_owned_strm g b' Ho)) Hk2);lia].
            apply (AW b' k' a (in_owned_strm g b' Ho)); [| exact Hk2 | exact Hra].
            apply (in_ne_others g b s _ ND IN). right. right. right. exact Ho. } }
    split; [intros E; change (gz_bufs g') with (gz_bufs g) in E; rewrite BT in E; discriminate E |].
    split; [exact Hm |].
    split.
    { unfold gz_apartA, gz_ownedA. change (tl (gz_blks g')) with (gz_owned g'). rewrite G_OWN. exact Hap. }
    destruct Hblk as (AL & SZ0 & RV). split; [exact AL|]. split; [|exact RV].
    eapply shz0_agreeA; [exact P0|lia|exact SZ0|intros;apply SH;lia].
  Qed.
End InAppend.
