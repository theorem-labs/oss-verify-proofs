(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU GzLeafStateAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation wmono := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono.

Section RebuildA.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  

  Definition gz_stw_keepA (L : N -> option ablk3) (p : Z) (g : gzst) (m m' : mem) : Prop :=
    (forall a, (p <= a < p + 248 \/ gz_blks_fpA L (gz_ownedA g) a) -> ~ GzStateP.gz_state_w p a ->
       m' (wa a) = m (wa a))
    /\ (forall a, (p <= a < p + 248 \/ gz_blks_fpA L (gz_ownedA g) a) ->
          m' (wa (shadow_of a)) = m (wa (shadow_of a)))
    /\ (forall b k, In b (gz_ownedA g) -> L b = Some k ->
          m' (wa (shadow_of (ab3_addr k))) = m (wa (shadow_of (ab3_addr k)))).

   
  Lemma gzrestA_munch_fp_L : forall (m m' : mem) L L' p g pa ma ia oa,
    GZA_DEFREP_HEAP_FRAME gz_defrep -> GZA_INFREP_HEAP_FRAME gz_infrep ->
    gzrestA gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apartA L g p -> wmono psegsAUS m m' ->
    (forall b0, In b0 (gz_ownedA g) -> L' b0 = L b0) ->
    gz_stw_keepA L p g m m' ->
    gzrestA gz_defrep gz_infrep m' L' p g pa ma ia oa.
  Proof.
    intros m m' L L' p g pa ma ia oa FDH FIH (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hs) Hap Hm HL (Ha & Hsh & Hs0).
    assert (AW : forall b k a, In b (gz_ownedA g) -> L b = Some k -> ab3_addr k <= a < ab3_addr k + ab3_size k ->
                 m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b k a Hb Hk Hr. split.
      - apply Ha.
        + right. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
        + pose proof (Hap b k Hb Hk). unfold GzStateP.gz_state_w. lia.
      - apply Hsh. right. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr]. }
    pose proof (rw_cells_bound psegsAUS _ _ _ Hpc) as [PB0 PB1]. cbn [cells_size csize] in PB1.
    split.
    { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (GzStateP.in_owned_path g)). auto. }
    split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (GzStateP.rw_cells_agree psegsAUS m m' pa _ Hpc Hm). intros a Hr.
      apply (AW _ k a (GzStateP.in_owned_path g) Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (blk_shA_agree m m' pa _ PB0 Hpsh).
      - apply (AW _ k pa (GzStateP.in_owned_path g) Hk). lia.
      - intros x Hx. apply (AW _ k x (GzStateP.in_owned_path g) Hk). lia. }
    split.
    { unfold msg_okA in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc & Hsh2).
      pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [MB0 MB1]. cbn [cells_size csize] in MB1.
      split; [exact He|]. split; [exists k; rewrite (HL _ (GzStateP.in_owned_msg g b s Em)); auto|]. split.
      - apply (GzStateP.rw_cells_agree psegsAUS m m' ma _ Hc Hm). intros a Hr.
        apply (AW b k a (GzStateP.in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr. lia.
      - apply (blk_shA_agree m m' ma _ MB0 Hsh2).
        + apply (AW b k ma (GzStateP.in_owned_msg g b s Em) Hk). lia.
        + intros x Hx. apply (AW b k x (GzStateP.in_owned_msg g b s Em) Hk). lia. }
    split.
    { intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
      - apply (buf_okA_agree m m' L L' _ _ _ _ Hi Hm).
        + intros b0 s0 E. exact (HL b0 (GzStateP.in_owned_in g b0 s0 E)).
        + intros b s k a E Hk Hr. exact (AW b k a (GzStateP.in_owned_in g b s E) Hk Hr).
        + intros b s k E Hk. exact (Hs0 b k (GzStateP.in_owned_in g b s E) Hk).
      - apply (buf_okA_agree m m' L L' _ _ _ _ Ho Hm).
        + intros b0 s0 E. exact (HL b0 (GzStateP.in_owned_out g b0 s0 E)).
        + intros b s k a E Hk Hr. exact (AW b k a (GzStateP.in_owned_out g b s E) Hk Hr).
        + intros b s k E Hk. exact (Hs0 b k (GzStateP.in_owned_out g b s E) Hk). }
    { unfold gz_strm_okA in *. destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L' (p + 136) z ds Hd);
          [intros b0 Hb0; apply HL; apply GzStateP.in_owned_strm; rewrite Es; exact Hb0| exact Hm| | |].
        + intros a [Hz|(b & k & Hb & Hk2 & Hr)].
          * split; [apply Ha; [left|]; unfold GzStateP.gz_zs_kept, GzStateP.gz_state_w in *; lia|].
            apply Hsh. left. unfold GzStateP.gz_zs_kept in Hz. lia.
          * assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
            exact (AW b k a (GzStateP.in_owned_strm g b Ho) Hk2 Hr).
        + intros a Ha0. apply Hsh. left. lia.
        + intros b k Hb Hk2. apply (Hs0 b k); [| exact Hk2]. apply GzStateP.in_owned_strm. rewrite Es. exact Hb.
      - apply (FIH m m' L L' (p + 136) z st Hs);
          [intros b0 Hb0; apply HL; apply GzStateP.in_owned_strm; rewrite Es; exact Hb0| exact Hm| | |].
        + intros a [Hz|(b & k & Hb & Hk2 & Hr)].
          * split; [apply Ha; [left|]; unfold GzStateP.gz_zs_kept, GzStateP.gz_state_w in *; lia|].
            apply Hsh. left. unfold GzStateP.gz_zs_kept in Hz. lia.
          * assert (Ho : In b (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb).
            exact (AW b k a (GzStateP.in_owned_strm g b Ho) Hk2 Hr).
        + intros a Ha0. apply Hsh. left. lia.
        + intros b k Hb Hk2. apply (Hs0 b k); [| exact Hk2]. apply GzStateP.in_owned_strm. rewrite Es. exact Hb. }
  Qed.

  Lemma gzrestA_munch_fp : forall (m m' : mem) L p g pa ma ia oa,
    GZA_DEFREP_HEAP_FRAME gz_defrep -> GZA_INFREP_HEAP_FRAME gz_infrep ->
    gzrestA gz_defrep gz_infrep m L p g pa ma ia oa -> gz_apartA L g p -> wmono psegsAUS m m' ->
    gz_stw_keepA L p g m m' ->
    gzrestA gz_defrep gz_infrep m' L p g pa ma ia oa.
  Proof.
    intros m m' L p g pa ma ia oa FDH FIH Hrest Hap Hm KP.
    exact (gzrestA_munch_fp_L m m' L L p g pa ma ia oa FDH FIH Hrest Hap Hm (fun b0 _ => eq_refl) KP).
  Qed.

  

  Lemma gzrepA_rebuild : forall (m m' : mem) L p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    GZA_DEFREP_HEAP_FRAME gz_defrep -> GZA_INFREP_HEAP_FRAME gz_infrep ->
    gzrepA gz_defrep gz_infrep m L p g -> GzStateRebuildP.gz_same_blocks g g' ->
    gzrestA gz_defrep gz_infrep m L p g' pa ma ia oa ->
    gz_ranges g' -> (GzStateP.gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
    (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' ->
    gz_stw_keepA L p g m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrepA gz_defrep gz_infrep m' L p g'.
  Proof.
    intros m m' L p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Hsb Hrest
           Hrg Hbf Hmd L1 L2 L3 L4 Hmono (Ha0 & Hsh0 & Hs00) Hc.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & Hs & Hc0 & _ & _ & _ & _ & _ & _ & _ & _ & Hap & (AL & SZ & RV)).
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc0) as [B0 B1].
    assert (OS : forall b, In b (gz_ownedA g') -> In b (gz_ownedA g))
      by exact (GzStateRebuildP.owned_same_blocks g g' Hsb).
    assert (Hap' : gz_apartA L g' p).
    { intros b k Hb Hk. exact (Hap b k (OS b Hb) Hk). }
    assert (KP : gz_stw_keepA L p g' m m').
    { split; [| split].
      - intros a [Hp|(b & k & Hb & Hk & Hr)] Hw; apply Ha0; try exact Hw; [left; exact Hp|].
        right. exists b, k. split; [exact (OS b Hb)|]. split; [exact Hk| exact Hr].
      - intros a [Hp|(b & k & Hb & Hk & Hr)]; apply Hsh0; [left; exact Hp|].
        right. exists b, k. split; [exact (OS b Hb)|]. split; [exact Hk| exact Hr].
      - intros b k Hb Hk. exact (Hs00 b k (OS b Hb) Hk). }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [destruct Hsb as (Es & _); rewrite Es; exact Hs|].
    split; [exact Hc|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split; [exact (gzrestA_munch_fp m m' L p g' pa ma ia oa FDH FIH Hrest Hap' Hmono KP)|].
    split; [exact Hbf|]. split; [exact Hmd|]. split; [exact Hap'|].
    split; [exact AL|]. split; [| exact RV].
    apply (shz0_agreeA psegsAUS m m' p 248 B0 ltac:(lia) SZ). intros x Hx. apply Hsh0. left. exact Hx.
  Qed.

  

  Lemma gzrepA_rebuild_drop : forall (m m' : mem) L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao
      pad1 pad2 zr1 zr2,
    GZA_DEFREP_HEAP_FRAME gz_defrep -> GZA_INFREP_HEAP_FRAME gz_infrep ->
    gzrepA gz_defrep gz_infrep m L p g -> GzStateRebuildP.gz_same_blocks g g' ->
    (forall b0, b0 = gz_self g \/ In b0 (gz_ownedA g') -> L' b0 = L b0) ->
    gzrestA gz_defrep gz_infrep m L p g' pa ma ia oa ->
    gz_ranges g' -> (GzStateP.gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
    (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    wmono psegsAUS m m' ->
    gz_stw_keepA L p g' m m' ->
    rw_cells psegsAUS m' p (GzStateP.gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    gzrepA gz_defrep gz_infrep m' L' p g'.
  Proof.
    intros m m' L L' p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Hsb HL Hrest
           Hrg Hbf Hmd L1 L2 L3 L4 Hmono KP Hc.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & Hs & Hc0 & _ & _ & _ & _ & _ & _ & _ & _ & Hap & (AL & SZ & RV)).
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc0) as [B0 B1].
    assert (OS : forall b, In b (gz_ownedA g') -> In b (gz_ownedA g))
      by exact (GzStateRebuildP.owned_same_blocks g g' Hsb).
    assert (Hap0 : gz_apartA L g' p).
    { intros b k Hb Hk. exact (Hap b k (OS b Hb) Hk). }
    assert (Hap' : gz_apartA L' g' p).
    { intros b k Hb Hk. rewrite (HL b (or_intror Hb)) in Hk. exact (Hap0 b k Hb Hk). }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hsb as (Es & _). rewrite Es. destruct Hs as (k & Hk & HA & Hn). exists k.
      rewrite (HL _ (or_introl eq_refl)). auto. }
    split; [exact Hc|].
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split; [exact Hrg|].
    split; [exact (gzrestA_munch_fp_L m m' L L' p g' pa ma ia oa FDH FIH Hrest Hap0 Hmono
                     (fun b0 H => HL b0 (or_intror H)) KP)|].
    split; [exact Hbf|]. split; [exact Hmd|]. split; [exact Hap'|].
    split; [exact AL|]. split; [| exact RV].
    destruct KP as (_ & Hsh0 & _).
    apply (shz0_agreeA psegsAUS m m' p 248 B0 ltac:(lia) SZ). intros x Hx. apply Hsh0. left. exact Hx.
  Qed.
End RebuildA.
