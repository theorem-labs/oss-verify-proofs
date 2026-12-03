(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS GzReadM GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepInP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdXPreU GzLdRepU GzLdRep2U GzLdBytesU GzLdXLoopU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma nodup_mid : forall (l1 l2 : list N) (x : N), NoDup (l1 ++ x :: l2) -> ~ In x l1 /\ ~ In x l2.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x H.
  - split; [intros []|]. intros I. apply (list_relations.list.NoDup_cons_1_1 _ _ H). apply list_elem_of_In. exact I.
  - cbn [app] in H. destruct (IH l2 x (list_relations.list.NoDup_cons_1_2 _ _ H)) as [N1 N2].
    split; [|exact N2]. intros [E|I]; [|exact (N1 I)].
    apply (list_relations.list.NoDup_cons_1_1 _ _ H). subst y. apply list_elem_of_In. apply in_or_app. right. left.
    reflexivity.
Qed.

Section RepPostX.
   
  #[local] Abbreviation psegsS := DUSImg.psegsUS.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Notation REP := (gzrep psegsS gz_defrep gz_infrep).
  #[local] Notation REPP := (GzLdRep2U.REPP psegsS gz_defrep gz_infrep).
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.

   
  Definition xend (i : nat) (h : gzst) : gzst :=
    match i with
    | O => gz_set_again 0 h
    | S O => gz_set_again 1 (gz_set_again 0 h)
    | _ => gz_set_eof 1 (gz_set_again 0 h)
    end.

  

  Lemma cells_t_xend : forall (g : gzst) (i : nat) (n : Z) (o : option (N * list Z))
      (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    gz_rd g = true -> gz_have g = 0 -> (0 < n -> Z_to_bv 64 nx = Z_to_bv 64 oa) ->
    GzLdXPreU.gz_cells_t
      (gz_set_have n (gz_set_out o (xend i (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g))))
      pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    = GzLdXPreU.gz_cells_t (xend i g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
  Proof.
    intros g i n o pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 R H0 NX.
    assert (NL : forall h, gz_rd h = true -> gz_have h = 0 -> gz_next_live h = false).
    { intros h Rh Hh. unfold gz_next_live. rewrite Rh, Hh. reflexivity. }
    destruct i as [|[|i]]; unfold xend, GzLdXPreU.gz_cells_t, GzReadM.gz_set_xfer;
      unfold gz_next_live, gz_rd, gz_bufs, gz_has_def in *; cbn - [Z.ltb Z.eqb c8 c4 Z_to_bv]; rewrite ?H0;
      (destruct (0 <? n) eqn:E;
        [apply Z.ltb_lt in E; rewrite ?R; cbn - [c8 c4 Z_to_bv]; rewrite ?Z.add_0_r;
         replace (c8 nx) with (c8 oa) by (unfold c8; rewrite (NX E); reflexivity) |]);
      rewrite ?R; reflexivity.
  Qed.

  Lemma gz_load_xhave_rep_post : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (i : nat) (bo : N)
      (oo bs : list Z) (k : block) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (J : list byte) (efx : Z),
    REPP m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ->
    gz_out g = Some (bo, oo) -> L bo = Some k ->
    gz_rd g = true -> gz_have g = 0 -> (0 < Z.of_nat (length bs) -> Z_to_bv 64 nx = Z_to_bv 64 oa) ->
     
    rw_cells psegsS m' p [c4 (Z.of_nat (length bs))] ->
    rw_cells psegsS m' (p + 4) (GzLdXPreU.gz_cells_t (xend i g) pa ma ia oa nx st jk hw efx rs fn ni no ao pad1 pad2 zr1 zr2) ->
     
    efx = ef ->
    (length bs <= length oo)%nat ->
    Forall (fun c => 0 <= c < 256) bs ->
    gz_pos g + gz_skip g + Z.of_nat (length bs) <= GZ_OFF_MAX ->
    Z.of_nat (length bs) < 2 ^ 32 ->
    NoDup (gz_blks g) ->
    (forall b2 k2, In b2 (gz_blks g) -> b2 <> bo -> L b2 = Some k2 ->
       0 <= blk_addr k2 /\ blk_addr k2 + blk_size k2 <= 2 ^ 64
       /\ (blk_addr k2 + blk_size k2 <= blk_addr k \/ blk_addr k + blk_size k <= blk_addr k2)) ->
    Frame.wmono psegsS m m' ->
    (forall a, 0 <= a < 2 ^ 64 -> gzfp L p g a -> ~ (blk_addr k <= a < blk_addr k + Z.of_nat (length oo)) ->
       ~ (p <= a < p + 4) -> ~ (p + 76 <= a < p + 80) -> ~ (p + 88 <= a < p + 92) -> m' (wa a) = m (wa a)) ->
     
    rw_cells psegsS m' (blk_addr k) [CB (length bs) (zbytes bs); CB (length oo - length bs) J] ->
    REP m' L p (gz_set_have (Z.of_nat (length bs))
                  (gz_set_out (Some (bo, GzReadM.write_at oo 0 bs))
                     (xend i (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)))).
  Proof.
    intros m m' L p g i bo oo bs k pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 J efx
      HP Hout Hk R H0 NX Hc0 Hc1 Eefx HAB HBS HPB HN32 Hnd AP Hmono AGR HE1.
    subst efx.
    destruct HP as (Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    set (n := Z.of_nat (length bs)) in *.
    set (oo1 := GzReadM.write_at oo 0 bs).
    set (g0 := GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) in *.
    set (g2 := gz_set_have n (gz_set_out (Some (bo, oo1)) (xend i g0))).
    assert (Hl1 : length oo1 = length oo) by (apply GzReadFacts.write_at_length).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (BU : gz_bufs g = true).
    { destruct (gz_bufs g) eqn:E; [reflexivity|]. destruct (Hb eq_refl) as [_ Hn]. rewrite Hout in Hn. discriminate Hn. }
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Ho as Ho0. unfold buf_ok in Ho0. rewrite Hout in Ho0.
    destruct Ho0 as ((k' & Hk' & HA & Hn) & _ & _ & _).
    rewrite Hk in Hk'. injection Hk' as <-.
     
    assert (F2 : gz_self g2 = gz_self g /\ gz_mode g2 = gz_mode g /\ gz_size g2 = gz_size g /\ gz_in g2 = gz_in g
                 /\ gz_out g2 = Some (bo, oo1) /\ gz_msg g2 = gz_msg g /\ gz_err g2 = gz_err g /\ gz_strm g2 = gz_strm g
                 /\ gz_path g2 = gz_path g /\ gz_path_blk g2 = gz_path_blk g /\ gz_have g2 = n /\ gz_next g2 = 0
                 /\ gz_pos g2 = gz_pos g /\ gz_skip g2 = gz_skip g /\ gz_in_live g2 = gz_in_live g
                 /\ gz_rd g2 = true /\ gz_bufs g2 = true).
    { unfold g2, g0, GzReadM.gz_set_xfer, gz_in_live, gz_rd, gz_bufs in *.
      destruct i as [|[|i]]; cbn [xend]; cbn; rewrite ?R, ?BU; repeat split; reflexivity. }
    destruct F2 as (Fself & Fmode & Fsize & Fin & Fout & Fmsg & Ferr & Fstrm & Fpath & Fpb & Fhave & Fnext & Fpos & Fskip
                    & Flive & Frd & Fbufs).
    assert (Fblks : gz_blks g2 = gz_blks g).
    { unfold gz_blks. rewrite Fself, Fpb, Fin, Fout, Fmsg, Fstrm, Hout. reflexivity. }
    assert (Fowned : gz_owned g2 = gz_owned g) by (unfold gz_owned; rewrite Fblks; reflexivity).
    pose proof Hnd as Hnd'. unfold gz_blks in Hnd'.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H1. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H1. }
    assert (OUTIN : In bo (gz_blks g)) by (apply EB; exact (in_owned_out g bo oo Hout)).
     
    assert (AWs : forall a, p <= a < p + 248 -> ~ (p <= a < p + 4) -> ~ (p + 76 <= a < p + 80) -> ~ (p + 88 <= a < p + 92) ->
                  m' (wa a) = m (wa a)).
    { intros a Ha H4 H76 H88. apply AGR; [lia | left; exact Ha | | exact H4 | exact H76 | exact H88].
      pose proof (Hap bo k (in_owned_out g bo oo Hout) Hk). rewrite <- HA in *. lia. }
    assert (AWo : forall b0 k0 a, In b0 (gz_owned g) -> b0 <> bo -> L b0 = Some k0 ->
                  blk_addr k0 <= a < blk_addr k0 + blk_size k0 -> m' (wa a) = m (wa a)).
    { intros b0 k0 a H1 H2 H3 H4. pose proof (AP b0 k0 (EB b0 H1) H2 H3) as AP0.
      pose proof (Hap b0 k0 H1 H3) as Hap0.
      apply AGR; [lia | right; exists b0, k0; split; [exact (EB b0 H1)|];
                  split; [exact (owned_not_self L g p b0 Hap Hs H1)|]; split; [exact H3 | exact H4] | lia | lia | lia | lia]. }
     
    assert (SL : gz_slice oo1 0 n = bs).
    { unfold oo1, n. pose proof (GzReadFacts.write_at_slice0 oo 0%nat bs ltac:(lia)) as W0. cbn [Nat.add] in W0.
      rewrite W0. reflexivity. }
    assert (OLIVE : gz_out_live g2 = if 0 <? n then (0, n) else (0, 0)).
    { unfold gz_out_live. rewrite Fmode. unfold gz_rd in R. rewrite R, Fhave, Fnext. reflexivity. }
    assert (OBUF : buf_ok psegsS m' L (gz_out g2) oa (fst (gz_out_live g2)) (snd (gz_out_live g2))).
    { rewrite Fout, OLIVE. unfold buf_ok. split; [exists k; split; [exact Hk | split; [exact HA | rewrite Hl1; exact Hn]]|].
      rewrite <- HA.
      destruct (0 <? n) eqn:En; cbn [fst snd].
      - split; [lia|]. split; [rewrite Hl1; unfold n; lia|].
        exists [], J. rewrite SL. replace (Z.to_nat (n - 0)) with (length bs) by (unfold n; lia).
        replace (length oo1 - Z.to_nat n)%nat with (length oo - length bs)%nat by (rewrite Hl1; unfold n; lia).
        apply (GzLdRep2U.rw_cells_rebytes_L psegsS m' (blk_addr k) _ _ HE1).
        + pose proof HE1 as [[W _] _]. cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & _).
          split; [reflexivity|]. split; [unfold zbytes; rewrite length_map; reflexivity|]. split; [exact W2 | exact I].
        + cbn [cells_bytes cbytes]. reflexivity.
      - apply Z.ltb_ge in En. assert (BS0 : bs = []) by (destruct bs; [reflexivity | unfold n in En; cbn in En; lia]).
        split; [lia|]. split; [lia|].
        exists [], (zbytes bs ++ J). cbn [Z.to_nat Z.sub]. unfold gz_slice. cbn [Z.to_nat firstn].
        replace (length oo1 - Z.to_nat 0)%nat with (length bs + (length oo - length bs))%nat
          by (rewrite Hl1, BS0; cbn [length]; lia).
        apply (GzLdRep2U.rw_cells_rebytes_L psegsS m' (blk_addr k) _ _ HE1).
        + pose proof HE1 as [[W _] _]. cbn [cells_wf cell_wf] in W |- *. destruct W as (W1 & W2 & _).
          split; [reflexivity|]. split; [reflexivity|].
          split; [rewrite length_app, W1, W2; reflexivity | exact I].
        + cbn [cells_bytes cbytes zbytes map]. rewrite !app_nil_r. reflexivity. }
     
    assert (Hr2 : gz_ranges g2).
    { pose proof Hr as Hr0. unfold gz_ranges in Hr0.
      destruct Hr0 as (RH & RPOS & RMODE & RFD & RSZ & RWANT & RDIR & RJUNK & RHOW & RAG & RST & REOF & RPAST & RLV
                       & RSTR & RRS & RFN & RSK & RERR & RAV & RAO & RBY & RPB).
      apply GzBytesS.gz_ranges_of.
      - unfold g2, g0, GzReadM.gz_set_xfer. destruct i as [|[|i]]; cbn [xend].
        + cbn -[gz_u32 gz_s32 gz_s64]. unfold gz_u32, gz_s32, gz_s64 in *. repeat split.
          all: try assumption.
          all: lia.
        + cbn -[gz_u32 gz_s32 gz_s64]. unfold gz_u32, gz_s32, gz_s64 in *. repeat split.
          all: try assumption.
          all: lia.
        + cbn -[gz_u32 gz_s32 gz_s64]. unfold gz_u32, gz_s32, gz_s64 in *. repeat split.
          all: try assumption.
          all: lia.
      - unfold g2. apply GzBytesS.gz_bytes_ok_set_have. apply GzBytesS.gz_bytes_ok_set_out.
        + unfold g0, GzReadM.gz_set_xfer. destruct i as [|[|i]]; cbn [xend]; exact RBY.
        + pose proof (GzBytesS.gz_bytes_ok_out g RBY) as HB0. rewrite Hout in HB0.
          apply GzLdBytesU.write_at_bytes_ok; [exact HB0 | exact HBS | cbn; lia].
      - unfold gz_posbound in *. rewrite Fpos, Fskip, Fhave. unfold n in *. lia. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [rewrite Fself; exact Hs|].
    split.
    { rewrite GzLdXPreU.gz_cells_split. replace (c4 (gz_have g2)) with (c4 n) by (rewrite Fhave; reflexivity).
      unfold g2, g0. rewrite cells_t_xend by assumption.
      change (c4 n :: GzLdXPreU.gz_cells_t (xend i g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
        with ([c4 n] ++ GzLdXPreU.gz_cells_t (xend i g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
      apply (GzLdXLoopU.rw_cells_join2L m' p [c4 n] _ Hc0). cbn [cells_size csize c4]. exact Hc1. }
    do 4 (split; [assumption|]).
    split; [exact Hr2|].
     
    assert (ND : ~ In bo ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b, _) => [b] | None => [] end)
                 /\ ~ In bo (match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end ++ gz_strm_blks (gz_strm g))).
    { unfold gz_blks in Hnd. rewrite Hout in Hnd. rewrite app_assoc in Hnd. exact (nodup_mid _ _ _ Hnd). }
    assert (NPATH : gz_path_blk g <> bo).
    { intros E. apply (proj1 ND). rewrite <- E. apply in_or_app. left. right. left. reflexivity. }
    assert (NIN : forall b0 s0, gz_in g = Some (b0, s0) -> b0 <> bo).
    { intros b0 s0 E0 E. apply (proj1 ND). rewrite <- E. apply in_or_app. right. rewrite E0. left. reflexivity. }
    assert (NREST : forall b0, In b0 (match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end
                                      ++ gz_strm_blks (gz_strm g)) -> b0 <> bo).
    { intros b0 H1 E. apply (proj2 ND). rewrite <- E. exact H1. }
    split.
    { split; [rewrite Fpb, Fpath; exact Hpb|].
      split; [ rewrite Fpath; destruct Hpb as (k0 & Hk0 & HA0 & Hn0);
               apply (rw_cells_agree psegsS m m' pa _ Hpc Hmono); intros a Hr3;
               apply (AWo _ k0 a (in_owned_path g) NPATH Hk0); cbn [cells_size csize] in Hr3; lia |].
      split; [ unfold msg_ok in *; rewrite Fmsg, Ferr;
               destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|];
               destruct Hmsg as (He & (k0 & Hk0 & HA0 & Hn0) & Hc2); split; [exact He|];
               split; [exists k0; auto|];
               apply (rw_cells_agree psegsS m m' ma _ Hc2 Hmono); intros a Hr3;
               apply (AWo b k0 a (in_owned_msg g b s Em)
                        ltac:(apply NREST; rewrite ?Em; apply in_or_app; left; left; reflexivity) Hk0);
               cbn [cells_size csize] in Hr3; lia |].
      split; [ intros _; split;
               [ rewrite Fin, Flive; apply (buf_ok_agree psegsS m m' L _ _ _ _ Hi Hmono);
                 intros b0 s0 k0 a E0 Hk0 Hr3;
                 exact (AWo b0 k0 a (in_owned_in g b0 s0 E0) (NIN b0 s0 E0) Hk0 Hr3)
               | exact OBUF ] |].
      unfold gz_strm_ok in *. rewrite Fstrm.
      destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
      - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hmono|].
        intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr3)].
        + apply AWs; unfold gz_zs_kept in Hz; lia.
        + assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
          apply (AWo b0 k0 a Ho2); [| exact Hk2 | exact Hr3].
          apply NREST. apply in_or_app. right. rewrite ?Es. exact Hb0.
      - apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity| exact Hmono|].
        intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr3)].
        + apply AWs; unfold gz_zs_kept in Hz; lia.
        + assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
          apply (AWo b0 k0 a Ho2); [| exact Hk2 | exact Hr3].
          apply NREST. apply in_or_app. right. rewrite ?Es. exact Hb0. }
    split; [intros E0; rewrite Fbufs in E0; discriminate E0|].
    split; [rewrite Fmode; exact Hm|].
    intros b0 k0 H1 Hk0. rewrite Fowned in H1. exact (Hap b0 k0 H1 Hk0).
  Qed.
End RepPostX.
