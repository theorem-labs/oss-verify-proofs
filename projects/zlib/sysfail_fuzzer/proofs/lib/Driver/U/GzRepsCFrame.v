(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzReadFrameU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GHI := (GzStateP.gz_handle_inv DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                                GzRepsC.gz_rhinvC GzRepsC.gz_whinvC).

 
 
 
Lemma rw_cells_agree_pw : forall (m m' : mem) A cs,
  rw_cells DUSImg.psegsUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a)) ->
  rw_cells DUSImg.psegsUS m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & Hb)] Hw] Ha. split; [split; [exact Hwf|]|].
  - rewrite cells_bytes_length in H1 by exact Hwf.
    split; [exact H0|]. split; [rewrite cells_bytes_length by exact Hwf; exact H1|].
    intros i Hi. rewrite <- (Hb i Hi). rewrite cells_bytes_length in Hi by exact Hwf.
    unfold mrd. rewrite (Ha (A + Z.of_nat i)) by lia. reflexivity.
  - destruct Hw as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
    intros i Hi. specialize (W2 i Hi). unfold wview in *. rewrite (Ha (A + i)) by lia. exact W2.
Qed.

Lemma buf_ok_agree_pw : forall (m m' : mem) L L' o ba lo hi,
  buf_ok DUSImg.psegsUS m L o ba lo hi ->
  (forall b s, o = Some (b, s) -> L' b = L b) ->
  (forall b s k a, o = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
     m' (wa a) = m (wa a)) ->
  buf_ok DUSImg.psegsUS m' L' o ba lo hi.
Proof.
  intros m m' L L' o ba lo hi H HL Ha. destruct o as [[b s]|]; [|exact I].
  destruct H as ((k & Hk & HA & Hn) & Hlh & Hh & j1 & j2 & Hc).
  split; [exists k; rewrite (HL b s eq_refl); auto|]. split; [exact Hlh|]. split; [exact Hh|]. exists j1, j2.
  apply (rw_cells_agree_pw m m' ba _ Hc). intros a Hr. apply (Ha b s k a eq_refl Hk).
  cbn [cells_size csize] in Hr. lia.
Qed.

 
 
 
Lemma gz_rhinvC_agree : forall (m m' : mem) L L' p g,
  GzRepsC.gz_rhinvC m L p g -> GzRepsC.gz_rhinvC m' L' p g.
Proof. intros m m' L L' p g H. exact H. Qed.

Lemma gz_whinvC_agree : forall (m m' : mem) L L' p g,
  GzRepsC.gz_whinvC m L p g ->
  (forall b, In b (gz_blks g) -> L' b = L b) ->
  (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
  GzRepsC.gz_whinvC m' L' p g.
Proof.
  intros m m' L L' p g H HL Ha. unfold GzRepsC.gz_whinvC, GzCallP.gz_whinv in *.
  destruct H as [Hw Hs]. split; [exact Hw|]. intros Hz.
  destruct (Hs Hz) as (b & s & k & E & Hk & Hc). exists b, s, k. split; [exact E|].
  assert (Hb : In b (gz_blks g))
    by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_in g b s E)).
  split; [rewrite (HL b Hb); exact Hk|].
  apply (rw_cells_agree_pw m m' (p + 136) _ Hc). intros a Hr. apply Ha. left.
  cbn [cells_size csize c8] in Hr. lia.
Qed.

 
 
 
Lemma gzrepC_agree : forall (m m' : mem) L L' p g,
  gzrep DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g ->
  (forall b, In b (gz_blks g) -> L' b = L b) ->
  (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
  gzrep DUSImg.psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' L' p g.
Proof.
  intros m m' L L' p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                                zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap) HL Ha.
  pose proof (rw_cells_bound DUSImg.psegsUS _ _ _ Hc) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
  assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
  { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
  assert (AW : forall b0 k a, In b0 (gz_owned g) -> L b0 = Some k ->
               blk_addr k <= a < blk_addr k + blk_size k -> m' (wa a) = m (wa a)).
  { intros b0 k a H0 Hk Hr2. apply Ha. right. exists b0, k.
    split; [exact (EB b0 H0)|]. split; [exact (owned_not_self L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
  exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split.
  { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
  split.
  { apply (rw_cells_agree_pw m m' p _ Hc). intros a Hr2. apply Ha. left.
    cbn [gz_cells cells_size csize c4 c8] in Hr2. lia. }
  do 4 (split; [assumption|]). split; [exact Hr|].
  split.
  { destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    split.
    { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (EB _ (in_owned_path g))). auto. }
    split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree_pw m m' pa _ Hpc). intros a Hr2.
      apply (AW _ k a (in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
    split.
    { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2). split; [exact He|].
      split; [exists k; rewrite (HL _ (EB _ (in_owned_msg g b s Em))); auto|].
      apply (rw_cells_agree_pw m m' ma _ Hc2). intros a Hr2.
      apply (AW b k a (in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia. }
    split.
    { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
      - apply (buf_ok_agree_pw m m' L L' _ _ _ _ Hi).
        + intros b0 s0 E. exact (HL b0 (EB _ (in_owned_in g b0 s0 E))).
        + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_in g b0 s0 E) Hk Hr2).
      - apply (buf_ok_agree_pw m m' L L' _ _ _ _ Ho).
        + intros b0 s0 E. exact (HL b0 (EB _ (in_owned_out g b0 s0 E))).
        + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (in_owned_out g b0 s0 E) Hk Hr2). }
    { unfold gz_strm_ok in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
      - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
        apply (gz_defrepC_agree m m' L L' (p + 136) z ds Hd).
        + intros b0 Hb0. apply HL. apply EB. apply in_owned_strm. rewrite Es. exact Hb0.
        + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
          * apply Ha. left. lia.
          * assert (Ho : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
            exact (AW b0 k a Ho Hk2 Hr2).
      - apply (gz_infrepC_agree m m' L L' (p + 136) z st0 Hst).
        + intros b0 Hb0. apply HL. apply EB. apply in_owned_strm. rewrite Es. exact Hb0.
        + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
          * apply Ha. left. lia.
          * assert (Ho : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
            exact (AW b0 k a Ho Hk2 Hr2). } }
  split; [exact Hb|]. split; [exact Hm|].
  intros b0 k H0 Hk. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk).
Qed.

Lemma gz_handle_invC_agree : forall (m m' : mem) L L' p g, GHI m L p g ->
  (forall b, In b (gz_blks g) -> L' b = L b) ->
  (forall a, gzfp L p g a -> m' (wa a) = m (wa a)) ->
  GHI m' L' p g.
Proof.
  intros m m' L L' p g (H & Hrd & Hwr) HL Ha.
  split; [exact (gzrepC_agree m m' L L' p g H HL Ha)|]. split.
  - intros E. exact (gz_rhinvC_agree m m' L L' p g (Hrd E)).
  - intros E. destruct (Hwr E) as [H0 Hw]. split; [exact H0|]. exact (gz_whinvC_agree m m' L L' p g Hw HL Ha).
Qed.

 
 
 
Lemma gz_handle_invC_frame : forall (m m' : mem) L p g, GHI m L p g ->
  (forall a, gz_blks_fp L (gz_blks g) a -> m' (wa a) = m (wa a)) ->
  GHI m' L p g.
Proof.
  intros m m' L p g H Ha.
  assert (Hself : blk_is L (gz_self g) p 248).
  { destruct H as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                    zr1 & zr2 & Hs & _) & _). exact Hs. }
  apply (gz_handle_invC_agree m m' L L p g H); [intros b _; reflexivity|].
  intros a [Hp|(b & k & Hb & _ & Hk & Hr)].
  - destruct Hself as (k & Hk & HA & Hn). apply Ha. exists (gz_self g), k.
    split; [change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity|].
    split; [exact Hk|]. lia.
  - apply Ha. exists b, k. split; [exact Hb|]. split; [exact Hk| exact Hr].
Qed.

Lemma gz_handle_invC_map : forall (m : mem) L L' p g, GHI m L p g ->
  (forall b, In b (gz_blks g) -> L' b = L b) ->
  GHI m L' p g.
Proof.
  intros m L L' p g H HL. exact (gz_handle_invC_agree m m L L' p g H HL (fun _ _ => eq_refl)).
Qed.
