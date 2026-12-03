(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate G_in_appendU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Common/DrvAgree.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac dlia := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

Lemma zbytes_app : forall l1 l2, zbytes (l1 ++ l2) = zbytes l1 ++ zbytes l2.
Proof. intros l1 l2. unfold zbytes. apply map_app. Qed.

Lemma splice_length : forall (s bs : list Z) hi, 0 <= hi -> hi + GzWrite_m.zlen bs <= Z.of_nat (length s) ->
  length (GzWrite_m.splice s hi bs) = length s.
Proof.
  intros s bs hi H0 H1. unfold GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip, GzWrite_m.zlen in *.
  rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma slice_splice_app : forall (s bs : list Z) lo hi, 0 <= lo -> lo <= hi ->
  hi + GzWrite_m.zlen bs <= Z.of_nat (length s) ->
  gz_slice (GzWrite_m.splice s hi bs) lo (hi + GzWrite_m.zlen bs) = gz_slice s lo hi ++ bs.
Proof.
  intros s bs lo hi H0 H1 H2. unfold gz_slice, GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip, GzWrite_m.zlen in *.
  assert (LF : length (firstn (Z.to_nat hi) s) = Z.to_nat hi) by (rewrite length_firstn; lia).
  rewrite skipn_app, LF. replace (Z.to_nat lo - Z.to_nat hi)%nat with 0%nat by lia. cbn [skipn].
  replace (Z.to_nat (hi + Z.of_nat (length bs) - lo)) with ((Z.to_nat hi - Z.to_nat lo) + length bs)%nat by lia.
  rewrite firstn_app, length_skipn, LF.
  replace (Z.to_nat hi - Z.to_nat lo + length bs - (Z.to_nat hi - Z.to_nat lo))%nat with (length bs) by lia.
  rewrite firstn_all2 by (rewrite length_skipn, LF; lia).
  rewrite firstn_app, Nat.sub_diag. cbn [firstn]. rewrite firstn_all, app_nil_r.
  rewrite skipn_firstn_comm. f_equal. f_equal. lia.
Qed.

Lemma s64_range : forall x, gz_s64 (SysState.s64 x).
Proof.
  intros x. unfold gz_s64, SysState.s64, SysState.m64.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as B.
  destruct (x mod 2^64 <? 2^63) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.

Lemma s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64.
  destruct (Z_lt_le_dec x 0) as [N | P].
  - assert (E : x mod 2^64 = x + 2^64).
    { symmetry. apply (Z.mod_unique x (2^64) (-1)); lia. }
    rewrite E. destruct (x + 2^64 <? 2^63) eqn:F; [apply Z.ltb_lt in F; lia | lia].
  - rewrite Z.mod_small by lia. destruct (x <? 2^63) eqn:F; [reflexivity | apply Z.ltb_ge in F; lia].
Qed.

Lemma splice_bytes : forall (s : list Z) off bs, Forall (fun c => 0 <= c < 256) s -> GzWrite_m.byte_list bs ->
  Forall (fun c => 0 <= c < 256) (GzWrite_m.splice s off bs).
Proof.
  intros s off bs Hs Hb. unfold GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip, GzWrite_m.byte_list in *.
  pose proof Hs as Hs1. pose proof Hs as Hs2.
  rewrite <- (firstn_skipn (Z.to_nat off) s) in Hs1. apply Forall_app in Hs1.
  rewrite <- (firstn_skipn (Z.to_nat (off + GzWrite_m.zlen bs)) s) in Hs2. apply Forall_app in Hs2.
  apply Forall_app. split; [exact (proj1 Hs1) |].
  apply Forall_app. split; [exact Hb | exact (proj2 Hs2)].
Qed.

Lemma in_ne_others : forall g b s b', NoDup (gz_blks g) -> gz_in g = Some (b, s) ->
  (b' = gz_path_blk g \/ In b' (match gz_out g with Some (b0, _) => [b0] | None => [] end)
   \/ In b' (match gz_msg g with GzMsg b0 _ => [b0] | GzNoMsg => [] end) \/ In b' (gz_strm_blks (gz_strm g))) ->
  b' <> b.
Proof.
  intros g b s b' ND E Hb ->.
  apply NoDup_ListNoDup in ND.
  unfold gz_blks in ND. rewrite E in ND.
  pose proof (NoDup_remove_2 [gz_self g; gz_path_blk g]
           ((match gz_out g with Some (b0, _) => [b0] | None => [] end)
            ++ (match gz_msg g with GzMsg b0 _ => [b0] | GzNoMsg => [] end) ++ gz_strm_blks (gz_strm g)) b ND) as ND2.
  apply ND2. apply in_or_app.
  destruct Hb as [E2 | [H | [H | H]]].
  - left. right. left. symmetry. exact E2.
  - right. apply in_or_app. left. exact H.
  - right. apply in_or_app. right. apply in_or_app. left. exact H.
  - right. apply in_or_app. right. apply in_or_app. right. exact H.
Qed.

Lemma rw_cells_upd3 : forall (m m' : mem) A (c0 c1 c2 : list cell) (x1 x2 x3 y1 y2 y3 : cell),
  rw_cells psegsUS m A (c0 ++ x1 :: c1 ++ x2 :: x3 :: c2) -> Frame.wmono psegsUS m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size c0) -> m' (wa a) = m (wa a)) ->
  (forall a, A + Z.of_nat (cells_size c0 + csize x1) <= a < A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1) ->
     m' (wa a) = m (wa a)) ->
  (forall a, A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2 + csize x3) <= a
             < A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2 + csize x3 + cells_size c2) ->
     m' (wa a) = m (wa a)) ->
  csize y1 = csize x1 -> csize y2 = csize x2 -> csize y3 = csize x3 ->
  rw_cells psegsUS m' (A + Z.of_nat (cells_size c0)) [y1] ->
  rw_cells psegsUS m' (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1)) [y2] ->
  rw_cells psegsUS m' (A + Z.of_nat (cells_size c0 + csize x1 + cells_size c1 + csize x2)) [y3] ->
  rw_cells psegsUS m' A (c0 ++ y1 :: c1 ++ y2 :: y3 :: c2).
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
  { apply (rw_cells_agree psegsUS m m' A c0 H0 WM). exact A0. }
  change (y1 :: c1 ++ y2 :: y3 :: c2) with ([y1] ++ (c1 ++ [y2] ++ [y3] ++ c2)).
  apply Malloc_ifaceP.rw_cells_app. split; [exact Y1 |].
  apply Malloc_ifaceP.rw_cells_app. split.
  { cbn [cells_size]. rewrite S1.
    replace (A + Z.of_nat (cells_size c0) + Z.of_nat (csize x1 + 0)) with (A + Z.of_nat (cells_size c0 + csize x1)) in H1 |- *
      by lia.
    apply (rw_cells_agree psegsUS m m' _ c1 H1 WM). intros a Ha. apply A1. lia. }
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
  apply (rw_cells_agree psegsUS m m' _ c2 H2 WM). intros a Ha. apply A2. lia.
Qed.

Definition gzc_pre (g : gzst) (oa nx : Z) (pad1 : list byte) : list cell :=
  [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx)].
Definition gzc_mid (g : gzst) (pa ma ia oa st jk hw ef rs fn : Z) (pad2 : list byte) : list cell :=
  [c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g); c4 (gz_want g); c8 ia; c8 oa; c4 (gz_direct g);
   c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
   c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
   c4 (gz_level g); c4 (gz_strategy g); c4 (pick (negb (gz_rd g)) (gz_reset g) rs);
   c4 (pick (negb (gz_rd g)) (gz_finish g) fn); c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma].
Definition gzc_post (g : gzst) (oa no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [CB 12 zr1; c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no); c4 (pick (gz_has_def g) (gz_avail_out g) ao);
   CB 76 zr2].

Lemma gz_cells_cut : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gzc_pre g oa nx pad1 ++ c8 (gz_pos g) :: gzc_mid g pa ma ia oa st jk hw ef rs fn pad2
    ++ c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) :: c4 (gz_avail_in g)
    :: gzc_post g oa no ao zr1 zr2.
Proof. intros. reflexivity. Qed.

Section InAppend.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  Lemma gzrep_in_append : forall (m m' : mem) L p g b s k_in (bs : list Z) (ni : gzptr) (have : Z),
    gzrep psegsUS gz_defrep gz_infrep m L p g -> NoDup (gz_blks g) -> gz_size g <> 0 ->
    gz_in g = Some (b, s) -> L b = Some k_in ->
    (forall b' k', In b' (gz_owned g) -> b' <> b -> L b' = Some k' ->
       blk_addr k' + blk_size k' <= blk_addr k_in \/ blk_addr k_in + Z.of_nat (length s) <= blk_addr k') ->
    (gz_avail_in g <> 0 -> exists q, gz_next_in g = GpBuf q) ->
    ni = (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g) -> have = GzWrite_m.ptr_off ni + gz_avail_in g ->
    bs <> [] -> have + GzWrite_m.zlen bs <= Z.of_nat (length s) -> gz_avail_in g + GzWrite_m.zlen bs < 2^32 ->
    gz_pos g + gz_skip g + gz_have g + GzWrite_m.zlen bs <= GZ_OFF_MAX ->
    GzWrite_m.byte_list bs ->
    (forall b' k', In b' (gz_blks g) -> L b' = Some k' -> 0 <= blk_addr k' /\ blk_addr k' + blk_size k' <= 2^64) ->
    Frame.wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> ~ (p + 16 <= a < p + 24) -> ~ (p + 136 <= a < p + 148) ->
       ~ (blk_addr k_in + have <= a < blk_addr k_in + have + GzWrite_m.zlen bs) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 16) [c8 (SysState.s64 (gz_pos g + GzWrite_m.zlen bs))] ->
    rw_cells psegsUS m' (p + 136) [c8 (gz_ptr_val (blk_addr k_in) ni)] ->
    rw_cells psegsUS m' (p + 144) [c4 (gz_avail_in g + GzWrite_m.zlen bs)] ->
    rw_cells psegsUS m' (blk_addr k_in + have) [CB (length bs) (zbytes bs)] ->
    gzrep psegsUS gz_defrep gz_infrep m' L p
      (gz_set_pos (SysState.s64 (gz_pos g + GzWrite_m.zlen bs)) (gz_set_avail_in (gz_avail_in g + GzWrite_m.zlen bs)
         (gz_set_in (GzWrite_m.buf_set (gz_in g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_in g)) have bs)) (gz_set_next_in ni g)))).
  Proof.
    intros m m' L p g b s k_in bs ni have Hrep ND SZ IN Lk HD NIB ENI EHV BNE HK AVU PBI BYB HBND WM AG C16 C136 C144 CIN.
    assert (KP : 0 < GzWrite_m.zlen bs) by (unfold GzWrite_m.zlen; destruct bs; [contradiction | cbn [length]; lia]).
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni0 & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as (HP0 & HP1). cbn [gz_cells cells_size csize c4 c8] in HP1.
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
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
    destruct Hin as ((k0 & Lk0 & Ak0 & Sk0) & (Hlo & Hlh) & Hh & j1 & j2 & Hic).
    rewrite Lk in Lk0. injection Lk0 as <-. subst ia.
    assert (HBIN : 0 <= blk_addr k_in /\ blk_addr k_in + blk_size k_in <= 2^64)
      by (apply (HBND b k_in); [apply in_cons; exact (in_owned_in g b s IN) | exact Lk]).
    set (ia := blk_addr k_in) in *.
    set (K := GzWrite_m.zlen bs) in *.
    assert (KL : Z.of_nat (length bs) = K) by reflexivity.
    assert (APIN : blk_addr k_in + blk_size k_in <= p \/ p + 248 <= blk_addr k_in)
      by exact (Hap b k_in (in_owned_in g b s IN) Lk).
    assert (AW : forall b' k' a, In b' (gz_owned g) -> b' <> b -> L b' = Some k' ->
              blk_addr k' <= a < blk_addr k' + blk_size k' -> m' (wa a) = m (wa a)).
    { intros b' k' a Hb' Hne Hk' Ha. pose proof (Hap b' k' Hb' Hk') as P1. pose proof (HD b' k' Hb' Hne Hk') as P2.
      pose proof (HBND b' k' ltac:(apply in_cons; exact Hb') Hk') as P3.
      apply AG; lia. }
    pose proof Hic as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HSL & Hj2 & _).
    assert (NIC : rw_cells psegsUS m' ia
              [CB (Z.to_nat q) j1;
               CB (Z.to_nat (have + K - q)) (zbytes (gz_slice (GzWrite_m.splice s have bs) q (have + K)));
               CB (length (GzWrite_m.splice s have bs) - Z.to_nat (have + K)) (skipn (length bs) j2)]).
    { change [CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have)); CB (length s - Z.to_nat have) j2]
        with ([CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have))]
              ++ [CB (length s - Z.to_nat have) j2]) in Hic.
      apply Malloc_ifaceP.rw_cells_app in Hic. destruct Hic as (HA & HB).
      cbn [cells_size csize] in HB.
      replace (ia + Z.of_nat (Z.to_nat q + (Z.to_nat (have - q) + 0))) with (ia + have) in HB by lia.
      assert (HB2 : rw_cells psegsUS m (ia + have) ([CB (length bs) (firstn (length bs) j2)]
                                                ++ [CB (length s - Z.to_nat have - length bs) (skipn (length bs) j2)])).
      { apply (InitMem.rw_cells_recast psegsUS m _ _ _ HB).
        - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn. repeat split; lia.
        - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. apply firstn_skipn.
        - cbn [cells_size csize app]. lia. }
      apply Malloc_ifaceP.rw_cells_app in HB2. destruct HB2 as (_ & HT). cbn [cells_size csize] in HT.
      assert (HA' : rw_cells psegsUS m' ia [CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have))]).
      { apply (rw_cells_agree psegsUS m m' ia _ HA WM). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG; lia. }
      assert (HT' : rw_cells psegsUS m' (ia + have + Z.of_nat (length bs + 0))
                      [CB (length s - Z.to_nat have - length bs) (skipn (length bs) j2)]).
      { apply (rw_cells_agree psegsUS m m' _ _ HT WM). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG; lia. }
      assert (J : rw_cells psegsUS m' ia
                    ([CB (Z.to_nat q) j1; CB (Z.to_nat (have - q)) (zbytes (gz_slice s q have))]
                     ++ [CB (length bs) (zbytes bs)]
                     ++ [CB (length s - Z.to_nat have - length bs) (skipn (length bs) j2)])).
      { apply Malloc_ifaceP.rw_cells_app. split; [exact HA' |].
        cbn [cells_size csize].
        replace (ia + Z.of_nat (Z.to_nat q + (Z.to_nat (have - q) + 0))) with (ia + have) by lia.
        apply Malloc_ifaceP.rw_cells_app. split; [exact CIN |].
        cbn [cells_size csize]. exact HT'. }
      apply (InitMem.rw_cells_recast psegsUS m' _ _ _ J).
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
      { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree psegsUS m m' pa _ Hpc WM). intros a Ha.
        apply (AW _ k a (in_owned_path g)); [| exact Hk |].
        - apply (in_ne_others g b s _ ND IN). left. reflexivity.
        - cbn [cells_size csize] in Ha. lia. }
      split.
      { unfold msg_ok in *. change (gz_msg g') with (gz_msg g). change (gz_err g') with (gz_err g).
        destruct (gz_msg g) as [|bm sm] eqn:Em; [exact Hmsg |].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & HcM). split; [exact He |]. split; [exists k; auto |].
        apply (rw_cells_agree psegsUS m m' ma _ HcM WM). intros a Ha.
        apply (AW bm k a (in_owned_msg g bm sm Em)); [| exact Hk |].
        - apply (in_ne_others g b s _ ND IN). right. right. left. rewrite Em. left. reflexivity.
        - cbn [cells_size csize] in Ha. lia. }
      split.
      { intros _. split.
        - rewrite G_IN, G_LIVE. cbn [fst snd]. split; [exists k_in; split; [exact Lk | split; [reflexivity |]] |].
          { rewrite splice_length by lia. exact Sk0. }
          split; [lia |]. split; [rewrite splice_length by lia; lia |].
          exists j1, (skipn (length bs) j2). exact NIC.
        - change (gz_out g') with (gz_out g). change (gz_out_live g') with (gz_out_live g).
          apply (buf_ok_agree psegsUS m m' L _ _ _ _ Hout WM). intros bo so k a E Hk Ha.
          apply (AW bo k a (in_owned_out g bo so E)); [| exact Hk | exact Ha].
          apply (in_ne_others g b s _ ND IN). right. left. rewrite E. left. reflexivity. }
      { unfold gz_strm_ok in *. change (gz_strm g') with (gz_strm g).
        destruct (gz_strm g) as [|z ds|z sti] eqn:Es; [exact I | |].
        - destruct Hst as [Hd Hkb]. split; [| exact Hkb].
          apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity | exact WM |].
          intros a [Hz | (b' & k' & Hb' & Hk2 & Hra)].
          + apply AG; unfold gz_zs_kept in Hz;
              [ first [clear - Hz HP0 HP1; lia | lia] | first [clear - Hz; lia | lia] | first [clear - Hz; lia | lia]
              | first [clear - Hz APIN HK Sk0 Hlo Hlh Q0 KP; lia | lia] ].
          + assert (Ho : In b' (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb').
            apply (AW b' k' a (in_owned_strm g b' Ho)); [| exact Hk2 | exact Hra].
            apply (in_ne_others g b s _ ND IN). right. right. right. exact Ho.
        - apply (FIH m m' L L (p + 136) z sti Hst); [intros; reflexivity | exact WM |].
          intros a [Hz | (b' & k' & Hb' & Hk2 & Hra)].
          + apply AG; unfold gz_zs_kept in Hz;
              [ first [clear - Hz HP0 HP1; lia | lia] | first [clear - Hz; lia | lia] | first [clear - Hz; lia | lia]
              | first [clear - Hz APIN HK Sk0 Hlo Hlh Q0 KP; lia | lia] ].
          + assert (Ho : In b' (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb').
            apply (AW b' k' a (in_owned_strm g b' Ho)); [| exact Hk2 | exact Hra].
            apply (in_ne_others g b s _ ND IN). right. right. right. exact Ho. } }
    split; [intros E; change (gz_bufs g') with (gz_bufs g) in E; rewrite BT in E; discriminate E |].
    split; [exact Hm |].
    unfold gz_apart. rewrite G_OWN. exact Hap.
  Qed.
End InAppend.
