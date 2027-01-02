(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition gz_same_blocks (g g' : gzst) : Prop :=
  gz_self g' = gz_self g /\ gz_path_blk g' = gz_path_blk g /\ gz_path g' = gz_path g
  /\ gz_in g' = gz_in g /\ gz_out g' = gz_out g /\ gz_strm g' = gz_strm g
  /\ (gz_msg g' = gz_msg g \/ gz_msg g' = GzNoMsg).

Lemma owned_same_blocks : forall g g', gz_same_blocks g g' -> forall b, In b (gz_owned g') -> In b (gz_owned g).
Proof.
  intros g g' (Es & Ep & Eq & Ei & Eo & Est & Em) b. unfold gz_owned, gz_blks.
  rewrite Es, Ep, Ei, Eo, Est. cbn [tl app].
  destruct Em as [Em|Em]; rewrite Em; [tauto|].
  intros [H|H]; [left; exact H|right].
  rewrite !in_app_iff in *. cbn [In] in *. tauto.
Qed.

Lemma gz_same_blocks_reset : forall g, gz_same_blocks g (gz_reset_m g).
Proof. intros g. unfold gz_same_blocks, gz_reset_m; cbn. repeat split; right; reflexivity. Qed.

Lemma gz_ranges_reset : forall g, gz_ranges g -> gz_ranges (gz_reset_m g).
Proof.
  intros g H. unfold gz_ranges, gz_bytes_ok, gz_posbound, gz_reset_m in *. destruct (gz_mode g =? GZ_READ); cbn;
    unfold gz_u32, gz_s32, gz_s64, LOOK, ZIface.Z_OK, GZ_OFF_MAX in *; intuition lia.      
Qed.

Section Rebuild.
  Variable psegsS : list Segment.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

   
  Lemma gzrest_munch_fp : forall (m m' : mem) L p g pa ma ia oa,
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apart L g p -> Frame.wmono psegsS m m' ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    gzrest psegsS gz_defrep gz_infrep m' L p g pa ma ia oa.
  Proof.
    intros m m' L p g pa ma ia oa FDH FIH (Hpb & Hpc & Hmsg & Hbuf & Hs) Hap Hm Ha.
    assert (AW : forall b k a, In b (gz_owned g) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                 m' (wa a) = m (wa a)).
    { intros b k a Hb Hk Hr. apply Ha.
      - right. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - pose proof (Hap b k Hb Hk). unfold gz_state_w. lia. }
    split; [exact Hpb|]. split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree psegsS m m' pa _ Hpc Hm). intros a Hr.
      apply (AW _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc). split; [exact He|]. split; [exists k; auto|].
      apply (rw_cells_agree psegsS m m' ma _ Hc Hm). intros a Hr.
      apply (AW b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
      - apply (buf_ok_agree psegsS m m' L _ _ _ _ Hi Hm). intros b s k a E Hk Hr.
        exact (AW b k a (in_owned_in g b s E) Hk Hr).
      - apply (buf_ok_agree psegsS m m' L _ _ _ _ Ho Hm). intros b s k a E Hk Hr.
        exact (AW b k a (in_owned_out g b s E) Hk Hr). }
    { unfold gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b & k & Hb & Hk2 & Hr)].
        + apply Ha; [left|]; unfold gz_zs_kept, gz_state_w in *; lia.
        + assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
          exact (AW b k a (in_owned_strm g b Ho) Hk2 Hr).
      - apply (FIH m m' L L (p + 136) z st Hs); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b & k & Hb & Hk2 & Hr)].
        + apply Ha; [left|]; unfold gz_zs_kept, gz_state_w in *; lia.
        + assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
          exact (AW b k a (in_owned_strm g b Ho) Hk2 Hr). }
  Qed.

  Lemma gzrest_reset : forall (m : mem) L p g pa ma ia oa,
    gz_msg g = GzNoMsg ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa ->
    gzrest psegsS gz_defrep gz_infrep m L p (gz_reset_m g) pa ma ia oa.
  Proof.
    intros m L p g pa ma ia oa Em (Hpb & Hpc & Hmsg & Hbuf & Hst).
    split; [exact Hpb|]. split; [exact Hpc|]. split.
    { unfold msg_ok in *. rewrite Em in Hmsg. cbn [gz_reset_m gz_msg]. exact Hmsg. }
    split; [|exact Hst].
    intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
    - replace (gz_in_live (gz_reset_m g)) with (0, 0)
        by (unfold gz_in_live, gz_reset_m; cbn; destruct (gz_next_in g); reflexivity).
      exact (buf_ok_empty psegsS m L _ _ _ _ Hi).
    - unfold gz_out_live in *. unfold gz_reset_m. cbn [gz_mode gz_have gz_next gz_strm gz_next_out].
      destruct (gz_mode g =? GZ_READ); [exact (buf_ok_empty psegsS m L _ _ _ _ Ho)| exact Ho].
  Qed.

  Lemma gzrep_rebuild : forall (m m' : mem) L p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    gzrep psegsS gz_defrep gz_infrep m L p g -> gz_same_blocks g g' ->
    gzrest psegsS gz_defrep gz_infrep m L p g' pa ma ia oa ->
    gz_ranges g' -> (gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
    (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    Frame.wmono psegsS m m' ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    rw_cells psegsS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrep psegsS gz_defrep gz_infrep m' L p g'.
  Proof.
    intros m m' L p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Hsb Hrest
           Hrg Hbf Hmd L1 L2 L3 L4 Hmono Ha0 Hc.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap).
    assert (Hap' : gz_apart L g' p).
    { intros b k Hb Hk. exact (Hap b k (owned_same_blocks g g' Hsb b Hb) Hk). }
    assert (Ha : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a ->
                 m' (wa a) = m (wa a)).
    { intros a [Hp|(b & k & Hb & Hk & Hr)] Hw; apply Ha0; try exact Hw; [left; exact Hp|].
      right. exists b, k. split; [exact (owned_same_blocks g g' Hsb b Hb)|]. split; [exact Hk| exact Hr]. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [destruct Hsb as (Es & _); rewrite Es; exact Hs|].
    split; [exact Hc|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split; [exact (gzrest_munch_fp m m' L p g' pa ma ia oa FDH FIH Hrest Hap' Hmono Ha)|].
    split; [exact Hbf|]. split; [exact Hmd|]. exact Hap'.
  Qed.

   
  Lemma gzrep_reset_rebuild : forall (m m' : mem) L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    gzrep psegsS gz_defrep gz_infrep m L p g -> gz_msg g = GzNoMsg ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    Frame.wmono psegsS m m' ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    rw_cells psegsS m' p (gz_cells (gz_reset_m g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrep psegsS gz_defrep gz_infrep m' L p (gz_reset_m g).
  Proof.
    intros m m' L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest
           L1 L2 L3 L4 Hmono Ha Hc.
    assert (Hrg : gz_ranges g /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                  /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)).
    { destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                        q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _ & Hr & _ & Hb & Hm & _). auto. }
    destruct Hrg as (Hr & Hb & Hm).
    apply (gzrep_rebuild m m' L p g (gz_reset_m g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
             FDH FIH Hrep (gz_same_blocks_reset g) (gzrest_reset m L p g pa ma ia oa Em Hrest)
             (gz_ranges_reset g Hr) Hb Hm L1 L2 L3 L4 Hmono Ha Hc).
  Qed.
   
   
   
  Lemma gzrest_munch_fp_L : forall (m m' : mem) L L' p g pa ma ia oa,
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apart L g p -> Frame.wmono psegsS m m' ->
    (forall b0, In b0 (gz_owned g) -> L' b0 = L b0) ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    gzrest psegsS gz_defrep gz_infrep m' L' p g pa ma ia oa.
  Proof.
    intros m m' L L' p g pa ma ia oa FDH FIH (Hpb & Hpc & Hmsg & Hbuf & Hs) Hap Hm HL Ha.
    assert (AW : forall b k a, In b (gz_owned g) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                 m' (wa a) = m (wa a)).
    { intros b k a Hb Hk Hr. apply Ha.
      - right. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
      - pose proof (Hap b k Hb Hk). unfold gz_state_w. lia. }
    split.
    { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (in_owned_path g)). auto. }
    split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree psegsS m m' pa _ Hpc Hm). intros a Hr.
      apply (AW _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc). split; [exact He|].
      split; [exists k; rewrite (HL _ (in_owned_msg g b s Em)); auto|].
      apply (rw_cells_agree psegsS m m' ma _ Hc Hm). intros a Hr.
      apply (AW b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
      - apply (buf_ok_agree_L psegsS m m' L L' _ _ _ _ Hi Hm).
        + intros b0 s0 E. exact (HL b0 (in_owned_in g b0 s0 E)).
        + intros b s k a E Hk Hr. exact (AW b k a (in_owned_in g b s E) Hk Hr).
      - apply (buf_ok_agree_L psegsS m m' L L' _ _ _ _ Ho Hm).
        + intros b0 s0 E. exact (HL b0 (in_owned_out g b0 s0 E)).
        + intros b s k a E Hk Hr. exact (AW b k a (in_owned_out g b s E) Hk Hr). }
    { unfold gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L' (p + 136) z ds Hd); [| exact Hm|].
        + intros b0 Hb0. apply HL. apply in_owned_strm. rewrite Es. exact Hb0.
        + intros a [Hz|(b & k & Hb & Hk2 & Hr)].
          * apply Ha; [left|]; unfold gz_zs_kept, gz_state_w in *; lia.
          * assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
            exact (AW b k a (in_owned_strm g b Ho) Hk2 Hr).
      - apply (FIH m m' L L' (p + 136) z st Hs); [| exact Hm|].
        + intros b0 Hb0. apply HL. apply in_owned_strm. rewrite Es. exact Hb0.
        + intros a [Hz|(b & k & Hb & Hk2 & Hr)].
          * apply Ha; [left|]; unfold gz_zs_kept, gz_state_w in *; lia.
          * assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
            exact (AW b k a (in_owned_strm g b Ho) Hk2 Hr). }
  Qed.

  Lemma gzrep_rebuild_drop : forall (m m' : mem) L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao
      pad1 pad2 zr1 zr2,
    GZ_DEFREP_HEAP_FRAME psegsS gz_defrep -> GZ_INFREP_HEAP_FRAME psegsS gz_infrep ->
    gzrep psegsS gz_defrep gz_infrep m L p g -> gz_same_blocks g g' ->
    (forall b0, b0 = gz_self g \/ In b0 (gz_owned g') -> L' b0 = L b0) ->
    gzrest psegsS gz_defrep gz_infrep m L p g' pa ma ia oa ->
    gz_ranges g' -> (gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
    (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    Frame.wmono psegsS m m' ->
    (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
    rw_cells psegsS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrep psegsS gz_defrep gz_infrep m' L' p g'.
  Proof.
    intros m m' L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Hsb HL Hrest
           Hrg Hbf Hmd L1 L2 L3 L4 Hmono Ha Hc.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap).
    assert (Hap0 : gz_apart L g' p).
    { intros b k Hb Hk. exact (Hap b k (owned_same_blocks g g' Hsb b Hb) Hk). }
    assert (Hap' : gz_apart L' g' p).
    { intros b k Hb Hk. rewrite (HL b (or_intror Hb)) in Hk. exact (Hap0 b k Hb Hk). }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hsb as (Es & _). rewrite Es. destruct Hs as (k & Hk & HA & Hn). exists k.
      rewrite (HL _ (or_introl eq_refl)). auto. }
    split; [exact Hc|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split; [exact (gzrest_munch_fp_L m m' L L' p g' pa ma ia oa FDH FIH Hrest Hap0 Hmono
                     (fun b0 H => HL b0 (or_intror H)) Ha)|].
    split; [exact Hbf|]. split; [exact Hmd|]. exact Hap'.
  Qed.

  Lemma gzrest_reset_any : forall (m : mem) L p g pa ma ia oa,
    gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa ->
    gzrest psegsS gz_defrep gz_infrep m L p (gz_reset_m g) pa 0 ia oa.
  Proof.
    intros m L p g pa ma ia oa (Hpb & Hpc & Hmsg & Hbuf & Hst).
    split; [exact Hpb|]. split; [exact Hpc|]. split.
    { unfold msg_ok. cbn [gz_reset_m gz_msg]. reflexivity. }
    split; [|exact Hst].
    intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
    - replace (gz_in_live (gz_reset_m g)) with (0, 0)
        by (unfold gz_in_live, gz_reset_m; cbn; destruct (gz_next_in g); reflexivity).
      exact (buf_ok_empty psegsS m L _ _ _ _ Hi).
    - unfold gz_out_live in *. unfold gz_reset_m. cbn [gz_mode gz_have gz_next gz_strm gz_next_out].
      destruct (gz_mode g =? GZ_READ); [exact (buf_ok_empty psegsS m L _ _ _ _ Ho)| exact Ho].
  Qed.
End Rebuild.
