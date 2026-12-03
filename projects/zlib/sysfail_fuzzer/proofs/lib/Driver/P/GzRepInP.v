(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBytesS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzRepIn.
  Variable psegsS : list Segment.
  Variable gz_defrep : mem -> (N -> option block) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  #[local] Notation REP := (gzrep psegsS gz_defrep gz_infrep).

  

  Definition gzrep_set_in_moved_stmt : Prop :=
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (bi : N) (ii ii1 : list Z) (k : block),
      REP m L p g -> gz_in g = Some (bi, ii) -> L bi = Some k -> length ii1 = length ii ->
      GzBytesS.buf_bytes_ok (Some (bi, ii1)) ->
      NoDup (gz_blks g) ->
      (forall b2 k2, In b2 (gz_blks g) -> b2 <> bi -> L b2 = Some k2 ->
         0 <= blk_addr k2 /\ blk_addr k2 + blk_size k2 <= 2 ^ 64
         /\ (blk_addr k2 + blk_size k2 <= blk_addr k \/ blk_addr k + blk_size k <= blk_addr k2)) ->
      Frame.wmono psegsS m m' ->
      (forall a, 0 <= a < 2 ^ 64 -> ~ (blk_addr k <= a < blk_addr k + Z.of_nat (length ii)) ->
         m' (Mem.wa a) = m (Mem.wa a)) ->
      (exists j1 j2, rw_cells psegsS m' (blk_addr k)
                       [CB (Z.to_nat (fst (gz_in_live g))) j1;
                        CB (Z.to_nat (snd (gz_in_live g) - fst (gz_in_live g)))
                           (zbytes (gz_slice ii1 (fst (gz_in_live g)) (snd (gz_in_live g))));
                        CB (length ii - Z.to_nat (snd (gz_in_live g))) j2]) ->
      REP m' L p (gz_set_in (Some (bi, ii1)) g).

  

  Definition gzrep_in_refill_stmt : Prop :=
    GZ_DEFREP_FRAME gz_defrep -> GZ_INFREP_FRAME gz_infrep ->
    forall (m : mem) (L : N -> option block) (p : Z) (g : gzst) (bi : N) (ii : list Z) (k : block) (a : Z),
      REP m L p g -> gz_in g = Some (bi, ii) -> L bi = Some k -> 0 <= a <= Z.of_nat (length ii) -> a < 2 ^ 32 ->
      rw_cells psegsS m (blk_addr k) [CB (Z.to_nat a) (zbytes (firstn (Z.to_nat a) ii))] ->
      REP (write_to_mem (write_to_mem m (Mem.wa (p + 136)) (cbytes (c8 (blk_addr k)))) (Mem.wa (p + 144))
                        (cbytes (c4 a)))
          L p (gz_set_next_in (GpBuf 0) (gz_set_avail_in a g)).

  

  Definition gzrep_in_refill_w_stmt : Prop :=
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (bi : N) (ii : list Z) (k : block) (a : Z),
      REP m L p g -> gz_in g = Some (bi, ii) -> L bi = Some k -> 0 <= a <= Z.of_nat (length ii) -> a < 2 ^ 32 ->
      rw_cells psegsS m (blk_addr k) [CB (Z.to_nat a) (zbytes (firstn (Z.to_nat a) ii))] ->
      (forall b2 k2, In b2 (gz_blks g) -> L b2 = Some k2 -> 0 <= blk_addr k2 /\ blk_addr k2 + blk_size k2 <= 2 ^ 64) ->
      Frame.wmono psegsS m m' -> Frame.munch [(p + 136, p + 148)] m m' ->
      rw_cells psegsS m' (p + 136) [C8 (Z_to_bv 64 (blk_addr k)); C4 (Z_to_bv 64 a)] ->
      REP m' L p (gz_set_next_in (GpBuf 0) (gz_set_avail_in a g)).
   
  Lemma gz_blks_set_in : forall g bi ii ii1, gz_in g = Some (bi, ii) ->
    gz_blks (gz_set_in (Some (bi, ii1)) g) = gz_blks g.
  Proof. intros g bi ii ii1 Hin. unfold gz_blks. cbn [gz_set_in gz_in gz_self gz_path_blk gz_out gz_msg gz_strm]. rewrite Hin. reflexivity. Qed.

  Lemma gz_owned_set_in : forall g bi ii ii1, gz_in g = Some (bi, ii) ->
    gz_owned (gz_set_in (Some (bi, ii1)) g) = gz_owned g.
  Proof. intros g bi ii ii1 Hin. unfold gz_owned. rewrite (gz_blks_set_in g bi ii ii1 Hin). reflexivity. Qed.

  Lemma gzrep_set_in_moved : gzrep_set_in_moved_stmt.
  Proof.
    intros FDH FIH m m' L p g bi ii ii1 k Hrep Hin Hk Hl1 HBB Hnd AP Hmono AGR (j1n & j2n & CN).
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                      zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (BU : gz_bufs g = true).
    { destruct (gz_bufs g) eqn:E; [reflexivity|]. destruct (Hb eq_refl) as [Hn _]. rewrite Hin in Hn. discriminate Hn. }
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((k' & Hk' & HA & Hn) & Hlh & Hh & _).
    rewrite Hk in Hk'. injection Hk' as <-.
     
    pose proof Hnd as Hnd'. unfold gz_blks in Hnd'. rewrite Hin in Hnd'. cbn [app] in Hnd'.
     
    pose proof (list_relations.list.NoDup_cons_1_2 _ _ Hnd') as Hnd2.
    pose proof (list_relations.list.NoDup_cons_1_1 _ _ Hnd2) as Npath.
    pose proof (list_relations.list.NoDup_cons_1_2 _ _ Hnd2) as Hnd3.
    pose proof (list_relations.list.NoDup_cons_1_1 _ _ Hnd3) as Nbi.
    assert (Hpath : gz_path_blk g <> bi) by (intros E; apply Npath; rewrite E; apply list_elem_of_here).
     
    assert (AWs : forall a, p <= a < p + 248 -> m' (wa a) = m (wa a)).
    { intros a Ha. apply AGR; [lia|]. pose proof (Hap bi k (in_owned_in g bi ii Hin) Hk). lia. }
    assert (AWo : forall b0 k0 a, In b0 (gz_blks g) -> b0 <> bi -> L b0 = Some k0 ->
                  blk_addr k0 <= a < blk_addr k0 + blk_size k0 -> m' (wa a) = m (wa a)).
    { intros b0 k0 a H0 H1 H2 H3. pose proof (AP b0 k0 H0 H1 H2). apply AGR; lia. }
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
     
    assert (NOTBI : forall b0, In b0 (match gz_out g with Some (b, _) => [b] | None => [] end
                                     ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end
                                     ++ gz_strm_blks (gz_strm g)) -> b0 <> bi).
    { intros b0 H0 E. subst b0. apply Nbi. apply list_elem_of_In. exact H0. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|].
    split.
    { apply (rw_cells_agree psegsS m m' p _ Hc Hmono). intros a Hr2. apply AWs.
      cbn [gz_cells cells_size csize c4 c8] in Hr2. lia. }
    do 4 (split; [assumption|]).
     
    split; [apply GzBytesS.gz_ranges_of;
            [ revert Hr; unfold gz_ranges; cbn [gz_set_in gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk
                gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
                gz_avail_out]; tauto
            | exact (GzBytesS.gz_bytes_ok_set_in _ g (GzBytesS.gz_ranges_bytes g Hr) HBB)
            | exact (GzBytesS.gz_ranges_posbound g Hr) ]|].
    split.
    { split; [exact Hpb|].
      split.
      { destruct Hpb as (k0 & Hk0 & HA0 & Hn0). apply (rw_cells_agree psegsS m m' pa _ Hpc Hmono). intros a Hr2.
        apply (AWo _ k0 a (EB _ (in_owned_path g)) Hpath Hk0). cbn [cells_size csize] in Hr2. lia. }
      split.
      { unfold msg_ok in *. cbn [gz_set_in gz_msg gz_err]. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k0 & Hk0 & HA0 & Hn0) & Hc2). split; [exact He|].
        split; [exists k0; auto|].
        apply (rw_cells_agree psegsS m m' ma _ Hc2 Hmono). intros a Hr2.
        apply (AWo b k0 a (EB _ (in_owned_msg g b s Em)) ltac:(apply NOTBI; rewrite ?Em; apply in_or_app; right;
                 apply in_or_app; left; left; reflexivity) Hk0). cbn [cells_size csize] in Hr2. lia. }
      split.
      { intros _. split.
        - unfold buf_ok. cbn [gz_set_in gz_in]. split; [exists k; split; [exact Hk|]; split; [exact HA| lia]|].
          unfold gz_in_live in *. cbn [gz_set_in gz_next_in gz_avail_in].
          split; [exact Hlh|]. split; [rewrite Hl1; exact Hh|]. exists j1n, j2n. rewrite <- HA, Hl1. exact CN.
        - apply (buf_ok_agree psegsS m m' L _ _ _ _ Ho Hmono).
          intros b0 s0 k0 a E Hk0 Hr2. cbn [gz_set_in gz_out] in E.
          exact (AWo b0 k0 a (EB _ (in_owned_out g b0 s0 E))
                   ltac:(apply NOTBI; rewrite ?E; apply in_or_app; left; left; reflexivity) Hk0 Hr2). }
      { unfold gz_strm_ok in *. cbn [gz_set_in gz_strm]. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hmono|].
          intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
          + apply AWs. unfold gz_zs_kept in Hz. lia.
          + assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
            apply (AWo b0 k0 a (EB _ Ho2)); [|exact Hk2| exact Hr2].
            apply NOTBI. apply in_or_app. right. apply in_or_app. right. rewrite ?Es. exact Hb0.
        - apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity| exact Hmono|].
          intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
          + apply AWs. unfold gz_zs_kept in Hz. lia.
          + assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
            apply (AWo b0 k0 a (EB _ Ho2)); [|exact Hk2| exact Hr2].
            apply NOTBI. apply in_or_app. right. apply in_or_app. right. rewrite ?Es. exact Hb0. } }
    split; [intros E; change (gz_bufs g = false) in E; rewrite BU in E; discriminate E|].
    split; [exact Hm|].
    intros b0 k0 H0 Hk0. rewrite (gz_owned_set_in g bi ii ii1 Hin) in H0. exact (Hap b0 k0 H0 Hk0).
  Qed.

   
  Lemma rw_cells_rebytes_P : forall m A cs cs', rw_cells psegsS m A cs -> cells_wf cs' ->
    cells_bytes cs' = cells_bytes cs -> rw_cells psegsS m A cs'.
  Proof.
    intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
    rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
  Qed.

   
  Lemma bytes_at_prefix : forall m A (W Y : list byte),
    bytes_at psegsS m A W -> bytes_at psegsS m A Y -> (length Y <= length W)%nat -> firstn (length Y) W = Y.
  Proof.
    intros m A W Y (_ & _ & HW) (_ & _ & HY) Hl.
    apply nth_error_ext. intros i.
    destruct (Nat.lt_ge_cases i (length Y)) as [Li|Li].
    - rewrite nth_error_firstn. destruct (Nat.ltb_spec i (length Y)); [|lia].
      rewrite <- (HW i) by lia. rewrite <- (HY i) by lia. reflexivity.
    - rewrite (proj2 (nth_error_None Y i)) by lia. apply nth_error_None. rewrite length_firstn. lia.
  Qed.

   
  Lemma in_cells_refill : forall m A n (cs : list cell) (Y : list byte) a,
    rw_cells psegsS m A cs -> cells_size cs = n -> rw_cells psegsS m A [CB a Y] -> (a <= n)%nat ->
    exists j2, rw_cells psegsS m A [CB 0 []; CB a Y; CB (n - a) j2].
  Proof.
    intros m A n cs Y a C Hn CY Ha.
    pose proof (rw_cells_merge psegsS m A [] cs [] ltac:(rewrite app_nil_r; exact C)) as CW. cbn [app] in CW.
    rewrite Hn in CW.
    pose proof CW as [[WW BW] _]. pose proof CY as [[WY BY] _].
    cbn [cells_wf cell_wf cells_bytes cbytes] in WW, WY, BW, BY. rewrite app_nil_r in BW, BY.
    destruct WW as [LW _]. destruct WY as [LY _].
    assert (EP : firstn a (cells_bytes cs) = Y).
    { rewrite <- LY. apply (bytes_at_prefix m A); [exact BW| exact BY| rewrite LY, LW; exact Ha]. }
    exists (skipn a (cells_bytes cs)).
    eapply rw_cells_rebytes_P; [exact CW| |].
    - cbn [cells_wf cell_wf]. rewrite length_skipn, LW. repeat split; first [exact LY| lia| reflexivity].
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. rewrite <- EP. apply firstn_skipn.
  Qed.

  Lemma gzrep_in_refill : gzrep_in_refill_stmt.
  Proof.
    intros FD FI m L p g bi ii k a Hrep Hin Hk Ha Ha32 Craw.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                      zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (BU : gz_bufs g = true).
    { destruct (gz_bufs g) eqn:E; [reflexivity|]. destruct (Hb eq_refl) as [Hn _]. rewrite Hin in Hn. discriminate Hn. }
     
    pose proof (gzrest_frame psegsS gz_defrep gz_infrep m L p g pa ma ia oa (p + 136) (cbytes (c8 (blk_addr k)))
                  FD FI Hrest Hap) as R1.
    specialize (R1 ltac:(lia) ltac:(lia) ltac:(rewrite ?cbytes_length by exact I; cbn [csize c8]; lia)
                  ltac:(rewrite ?cbytes_length by exact I; cbn [csize c8]; unfold gz_zs_free; lia)
                  ltac:(rewrite ?cbytes_length by exact I; cbn [csize c8]; lia)).
    pose proof (gzrest_frame psegsS gz_defrep gz_infrep _ L p g pa ma ia oa (p + 144) (cbytes (c4 a))
                  FD FI R1 Hap) as R2.
    specialize (R2 ltac:(lia) ltac:(lia) ltac:(rewrite ?cbytes_length by exact I; cbn [csize c4]; lia)
                  ltac:(rewrite ?cbytes_length by exact I; cbn [csize c4]; unfold gz_zs_free; lia)
                  ltac:(rewrite ?cbytes_length by exact I; cbn [csize c4]; lia)).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((k' & Hk' & HA & Hn) & Hlh & Hh & j1 & j2 & Ci).
    rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (Hap bi k (in_owned_in g bi ii Hin) Hk) as APk.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, (blk_addr k), no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|].
    split.
    { pose proof (rw_cells_write psegsS m p _ 136 _ (c8 (blk_addr k)) Hc eq_refl eq_refl I) as Hc1.
      pose proof (rw_cells_write psegsS _ p _ 144 _ (c4 a) Hc1 eq_refl eq_refl I) as Hc2.
      unfold gz_cells. cbn [gz_set_next_in gz_set_avail_in gz_have gz_next_live gz_next gz_pos gz_mode gz_fd gz_size
                            gz_want gz_direct gz_rd gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy
                            gz_reset gz_finish gz_skip gz_err gz_avail_in gz_next_in gz_has_def gz_next_out gz_avail_out
                            gz_strm gz_bufs].
      replace (if a =? 0 then blk_addr k else gz_ptr_val ia (GpBuf 0)) with (blk_addr k)
        by (destruct (a =? 0); [reflexivity| unfold gz_ptr_val; lia]).
      exact Hc2. }
    do 4 (split; [assumption|]).
    split.
    { revert Hr. unfold gz_ranges, gz_u32, gz_posbound. cbn -[gz_s32 gz_s64]. intuition lia. }
    split.
    { destruct R2 as (Hpb2 & Hpc2 & Hmsg2 & Hbuf2 & Hst2).
      refine (conj Hpb2 (conj Hpc2 (conj Hmsg2 (conj _ Hst2)))).
      intros _. destruct (Hbuf2 BU) as [Hi2 Ho2]. split; [|exact Ho2].
      unfold gz_in_live. cbn [gz_set_next_in gz_set_avail_in gz_next_in gz_avail_in gz_in].
      destruct (Z.eqb_spec a 0) as [A0|A0].
      - pose proof (buf_ok_empty psegsS _ _ _ _ _ _ Hi2) as E0. exact E0.
      - rewrite Hin. unfold buf_ok. split; [exists k; split; [exact Hk|]; split; [exact HA| lia]|].
        cbn [fst snd]. split; [lia|]. split; [lia|].
         
        rewrite HA in Craw.
        destruct (in_cells_refill m ia (length ii) _ (zbytes (firstn (Z.to_nat a) ii)) (Z.to_nat a) Ci)
          as (j2' & Cn).
        + cbn [cells_size csize]. lia.
        + exact Craw.
        + lia.
        + exists [], j2'.
          unfold gz_slice. rewrite Z.sub_0_r. replace (Z.to_nat 0) with 0%nat by reflexivity.
          assert (S0 : forall X : list Z, skipn 0 X = X) by (intros; reflexivity). rewrite S0.
          apply rw_cells_frame; [| lia| rewrite ?cbytes_length by exact I; cbn [csize c4]; lia|
                                   rewrite ?cbytes_length by exact I; cbn [csize c4 cells_size]; lia].
          apply rw_cells_frame; [exact Cn| lia| rewrite ?cbytes_length by exact I; cbn [csize c8]; lia|
                                 rewrite ?cbytes_length by exact I; cbn [csize c8 cells_size]; lia]. }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.

   
  Lemma rw_cells_split2_P : forall m A cs1 cs2, rw_cells psegsS m A (cs1 ++ cs2) ->
    rw_cells psegsS m A cs1 /\ rw_cells psegsS m (A + Z.of_nat (cells_size cs1)) cs2.
  Proof.
    intros m A cs1 cs2 [[Hwf Hb] Hw]. apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
    rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [B1 B2].
    rewrite (cells_bytes_length cs1 W1) in B2.
    rewrite cells_size_app, Nat2Z.inj_add in Hw. destruct Hw as (Hw0 & Hw1 & Hw2).
    split; (split; [split; assumption|]); unfold wr_at; (split; [lia|]); (split; [lia|]); intros i Hi.
    - apply Hw2. lia.
    - replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply Hw2. lia.
  Qed.
  Lemma rw_cells_join2_P : forall m A cs1 cs2, rw_cells psegsS m A cs1 ->
    rw_cells psegsS m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegsS m A (cs1 ++ cs2).
  Proof.
    intros m A cs1 cs2 [[W1 B1] (Ha0 & Ha1 & Ha2)] [[W2 B2] (Hb0 & Hb1 & Hb2)].
    split; [split|].
    - apply cells_wf_app. split; assumption.
    - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
    - rewrite cells_size_app, Nat2Z.inj_add. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi.
      destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))) as [Lt|Ge]; [apply Ha2; lia|].
      replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply Hb2. lia.
  Qed.

  Lemma gzrep_in_refill_w : gzrep_in_refill_w_stmt.
  Proof.
    intros FDH FIH m m' L p g bi ii k a Hrep Hin Hk Ha Ha32 Craw BND Hmono MU CN.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                      zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (rw_cells_bound psegsS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
    assert (BU : gz_bufs g = true).
    { destruct (gz_bufs g) eqn:E; [reflexivity|]. destruct (Hb eq_refl) as [Hn _]. rewrite Hin in Hn. discriminate Hn. }
     
    assert (AG : forall a0, 0 <= a0 < 2 ^ 64 -> ~ (p + 136 <= a0 < p + 148) -> m' (wa a0) = m (wa a0)).
    { intros a0 Hr0 Hw0. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [exact Hw0| exact I]. }
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Hi as Hi0. unfold buf_ok in Hi0. rewrite Hin in Hi0.
    destruct Hi0 as ((k' & Hk' & HA & Hn) & Hlh & Hh & j1 & j2 & Ci).
    rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (Hap bi k (in_owned_in g bi ii Hin) Hk) as APk.
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
     
    assert (AWo : forall b0 k0 a0, In b0 (gz_owned g) -> L b0 = Some k0 ->
                  blk_addr k0 <= a0 < blk_addr k0 + blk_size k0 -> m' (wa a0) = m (wa a0)).
    { intros b0 k0 a0 H0 H1 H2. pose proof (Hap b0 k0 H0 H1). pose proof (BND b0 k0 (EB b0 H0) H1). apply AG; lia. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, (blk_addr k), no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|].
    split.
    {  
      unfold gz_cells, c4, c8 in Hc.
      match type of Hc with rw_cells _ _ _ ?CS =>
        pose proof (rw_cells_split2_P m p (firstn 26 CS) (skipn 26 CS) ltac:(rewrite firstn_skipn; exact Hc)) as [PRE REST]
      end.
      cbn [firstn skipn cells_size csize Nat.add] in PRE, REST.
      match type of REST with rw_cells _ _ _ ?CS =>
        pose proof (rw_cells_split2_P m _ (firstn 2 CS) (skipn 2 CS) ltac:(rewrite firstn_skipn; exact REST)) as [_ POST]
      end.
      cbn [firstn skipn cells_size csize Nat.add] in POST.
      assert (PRE' := rw_cells_agree psegsS m m' p _ PRE Hmono
                        ltac:(intros a0 Hr0; cbn [cells_size csize Nat.add] in Hr0; apply AG; lia)).
      assert (POST' := rw_cells_agree psegsS m m' _ _ POST Hmono
                        ltac:(intros a0 Hr0; cbn [cells_size csize Nat.add] in Hr0; apply AG; lia)).
      pose proof (rw_cells_join2_P m' (p + Z.of_nat 136) _ _ ltac:(exact CN) ltac:(cbn [cells_size csize Nat.add]; exact POST'))
        as MID.
      pose proof (rw_cells_join2_P m' p _ _ PRE' ltac:(cbn [cells_size csize Nat.add]; exact MID)) as ALL.
      cbn [app] in ALL.
      unfold gz_cells, c4, c8.
      cbn [gz_set_next_in gz_set_avail_in gz_have gz_next_live gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_rd
           gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_next_in gz_has_def gz_next_out gz_avail_out gz_strm gz_bufs].
      replace (if a =? 0 then blk_addr k else gz_ptr_val ia (GpBuf 0)) with (blk_addr k)
        by (destruct (a =? 0); [reflexivity| unfold gz_ptr_val; lia]).
      exact ALL. }
    do 4 (split; [assumption|]).
    split.
    { revert Hr. unfold gz_ranges, gz_u32, gz_posbound. cbn -[gz_s32 gz_s64]. intuition lia. }
    split.
    { split; [exact Hpb|].
      split.
      { destruct Hpb as (k0 & Hk0 & HA0 & Hn0). apply (rw_cells_agree psegsS m m' pa _ Hpc Hmono). intros a0 Hr2.
        pose proof (rw_cells_bound psegsS _ _ _ Hpc) as [P0 P1].
        apply (AWo _ k0 a0 (in_owned_path g) Hk0); cbn [cells_size csize] in Hr2, P1; lia. }
      split.
      { unfold msg_ok in *. cbn [gz_set_next_in gz_set_avail_in gz_msg gz_err]. destruct (gz_msg g) as [|b s] eqn:Em;
          [exact Hmsg|].
        destruct Hmsg as (He & (k0 & Hk0 & HA0 & Hn0) & Hc2). split; [exact He|]. split; [exists k0; auto|].
        apply (rw_cells_agree psegsS m m' ma _ Hc2 Hmono). intros a0 Hr2.
        pose proof (rw_cells_bound psegsS _ _ _ Hc2) as [P0 P1].
        apply (AWo b k0 a0 (in_owned_msg g b s Em) Hk0); cbn [cells_size csize] in Hr2, P1; lia. }
      split.
      { intros _. split.
        -  
          unfold gz_in_live. cbn [gz_set_next_in gz_set_avail_in gz_next_in gz_avail_in gz_in].
          destruct (Z.eqb_spec a 0) as [A0|A0].
          + assert (Hi' : buf_ok psegsS m' L (gz_in g) ia (fst (gz_in_live g)) (snd (gz_in_live g))).
            { apply (buf_ok_agree psegsS m m' L _ _ _ _ Hi Hmono).
              intros b0 s0 k0 a0 E Hk0 Hr2. rewrite Hin in E. injection E as <- <-. rewrite Hk in Hk0. injection Hk0 as <-.
              pose proof (BND bi k (EB bi (in_owned_in g bi ii Hin)) Hk). apply AG; lia. }
            exact (buf_ok_empty psegsS _ _ _ _ _ _ Hi').
          + rewrite Hin. unfold buf_ok. split; [exists k; split; [exact Hk|]; split; [exact HA| lia]|].
            cbn [fst snd]. split; [lia|]. split; [lia|].
            rewrite HA in Craw.
            destruct (in_cells_refill m ia (length ii) _ (zbytes (firstn (Z.to_nat a) ii)) (Z.to_nat a) Ci) as (j2' & Cn).
            * cbn [cells_size csize]. lia.
            * exact Craw.
            * lia.
            * exists [], j2'.
              unfold gz_slice. rewrite Z.sub_0_r. replace (Z.to_nat 0) with 0%nat by reflexivity.
              assert (S0 : forall X : list Z, skipn 0 X = X) by (intros; reflexivity). rewrite S0.
              apply (rw_cells_agree psegsS m m' ia _ Cn Hmono). intros a0 Hr2. cbn [cells_size csize] in Hr2.
              pose proof (rw_cells_bound psegsS _ _ _ Cn) as [C0 C1]. cbn [cells_size csize] in C1.
              apply AG; lia.
        - apply (buf_ok_agree psegsS m m' L _ _ _ _ Ho Hmono).
          intros b0 s0 k0 a0 E Hk0 Hr2. exact (AWo b0 k0 a0 (in_owned_out g b0 s0 E) Hk0 Hr2). }
      { unfold gz_strm_ok in *. cbn [gz_set_next_in gz_set_avail_in gz_strm].
        destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hmono|].
          intros a0 [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
          + apply AG; unfold gz_zs_kept in Hz; lia.
          + assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
            exact (AWo b0 k0 a0 Ho2 Hk2 Hr2).
        - apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity| exact Hmono|].
          intros a0 [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)].
          + apply AG; unfold gz_zs_kept in Hz; lia.
          + assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
            exact (AWo b0 k0 a0 Ho2 Hk2 Hr2). } }
    split; [exact Hb|]. split; [exact Hm|]. exact Hap.
  Qed.
End GzRepIn.
