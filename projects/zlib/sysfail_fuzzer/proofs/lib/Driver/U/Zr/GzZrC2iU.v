(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrRng2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzReadFrameHU RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC2U GzZrC2bU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Notation PS := GzCallConcU.gzc_psegsU.
#[local] Notation DR := U.GzRepsC.gz_defrepC.
#[local] Notation IR := U.GzRepsC.gz_infrepC.

Section GzZrC2cU.
  Context {rc : runConstT}.

  Lemma gzrep_in_overwrite2 : forall (st : PState) (LB : list block) (m m' : mem) (L : N -> option block) (p : Z)
      (g : gzst) (b : N) (bs s1 : list Z) (k0 : block) (J : list byte),
    U.RMalloc_iface.RHEAP st LB m -> gz_in_heap L g LB ->
    gzrep PS DR IR m L p g -> gz_in_live g = (0, 0) -> gz_in g = Some (b, bs) -> length s1 = length bs ->
    Forall (fun c => 0 <= c < 256) s1 ->
    L b = Some k0 ->
    Frame.wmono PS m m' ->
    (forall a, 0 <= a < 2^64 -> ~ (blk_addr k0 <= a < blk_addr k0 + blk_size k0) -> m' (wa a) = m (wa a)) ->
    rw_cells PS m' (blk_addr k0) [CB (length bs) J] ->
    gzrep PS DR IR m' L p (gz_set_in (Some (b, s1)) g).
  Proof.
    intros st LB m m' L p g b bs s1 k0 J RH HIH Hrep Hlive Ein Hlen HB1 Ek0 WM HA HJ.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    pose proof HIH as (ND & HIN & _).
    pose proof (@ATOP_hi rc) as AH.
    assert (BR : forall b' k', In b' (gz_blks g) -> L b' = Some k' ->
                 0 <= blk_addr k' /\ blk_addr k' + blk_size k' <= ATOP).
    { intros b' k' Ib' Ek'. destruct (HIN b' Ib') as (k'' & Ek'' & Ik''). rewrite Ek' in Ek''. injection Ek'' as <-.
      destruct (GzCallConcU.gzc_rheap_belowU st LB m k' RH Ik'') as (H0 & _ & H2). lia. }
    assert (PR : 0 <= p /\ p + 248 <= ATOP).
    { destruct Hs as (ks & Eks & Eksa & Eksn).
      destruct (BR (gz_self g) ks ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity) Eks).
      lia. }
    destruct (GzZrC2bU.in_not_other g b bs ND Ein) as (Nself & Npath & Nout & Nmsg & Nstrm).
    assert (Ib : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right;
                                        exact (in_owned_in g b bs Ein)).
     
    assert (DJ : forall b' k', In b' (gz_blks g) -> b' <> b -> L b' = Some k' ->
                 forall a, blk_addr k' <= a < blk_addr k' + blk_size k' -> m' (wa a) = m (wa a)).
    { intros b' k' Ib' Nb' Ek' a Ha. apply HA; [pose proof (BR b' k' Ib' Ek'); lia|].
      destruct (GzZrC2bU.owned_disj st LB m L g b' b k' k0 RH HIH Ib' Ib Nb' Ek' Ek0); lia. }
    assert (Bf : gz_bufs g = true)
      by (destruct (gz_bufs g) eqn:E; [reflexivity| destruct (Hb eq_refl) as [Hi _]; congruence]).
    destruct (Hbuf Bf) as [Hbi Hbo].
    rewrite Ein, Hlive in Hbi. destruct Hbi as ((k1 & Ek1 & Ea1 & Hn1) & _ & _ & _).
    rewrite Ek0 in Ek1. injection Ek1 as <-.
    exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact Hs|].
    split.
    { apply (rw_cells_agree PS m m' p _ Hc WM). intros a Har.
      cbn [gz_cells cells_size csize c4 c8] in Har. apply HA; [lia|].
      pose proof (Hap b k0 (in_owned_in g b bs Ein) Ek0). lia. }
    do 4 (split; [assumption|]).
    split; [exact (GzZrRng2U.ranges_set_in g b bs s1 Hr Ein HB1)|].   
    split.
    { split; [exact Hpb|]. split.
      { destruct Hpb as (kp & Ekp & Hpa & Hpn).
        apply (rw_cells_agree PS m m' pa _ Hpc WM). intros a Har.
        apply (DJ (gz_path_blk g) kp); [| intros E; exact (Npath (eq_sym E)) | exact Ekp |].
        - change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_path g).
        - cbn [cells_size csize] in Har. lia. }
      split.
      { change (msg_ok PS m' L (gz_set_in (Some (b, s1)) g) ma) with (msg_ok PS m' L g ma).
        unfold msg_ok in *. destruct (gz_msg g) as [|bm sm] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (km & Ekm & Hma & Hmn) & Hmc). split; [exact He|]. split; [exists km; auto|].
        apply (rw_cells_agree PS m m' ma _ Hmc WM). intros a Har.
        apply (DJ bm km); [| exact (Nmsg bm sm eq_refl) | exact Ekm |].
        - change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_msg g bm sm Em).
        - cbn [cells_size csize] in Har. lia. }
      split.
      { intros _. split.
        - cbn [gz_set_in gz_in]. change (gz_in_live (gz_set_in (Some (b, s1)) g)) with (gz_in_live g). rewrite Hlive.
          cbn [fst snd].
          split; [exists k0; split; [exact Ek0| split; [exact Ea1| lia]]|].
          split; [lia|]. split; [lia|]. exists [], J.
          apply GzZrC2U.rw_cells_cb3. apply GzZrC2U.rw_cells_cb1 in HJ. destruct HJ as (HJl & HJb & HJw).
          rewrite Ea1 in HJb, HJw.
          split; [split; [reflexivity| split; [reflexivity| rewrite HJl, Hlen; lia]]|].
          split; [exact HJb|]. rewrite Hlen. replace (Z.to_nat 0 + (Z.to_nat (0 - 0) + (length bs - Z.to_nat 0)))%nat
            with (length bs) by lia. exact HJw.
        - change (gz_out (gz_set_in (Some (b, s1)) g)) with (gz_out g).
          change (gz_out_live (gz_set_in (Some (b, s1)) g)) with (gz_out_live g).
          apply (buf_ok_agree PS m m' L _ _ _ _ Hbo WM). intros bo so ko a Eo Eko Har.
          apply (DJ bo ko); [| exact (Nout bo so Eo) | exact Eko | exact Har].
          change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_out g bo so Eo). }
      { unfold gz_strm_ok in *. change (gz_strm (gz_set_in (Some (b, s1)) g)) with (gz_strm g).
        destruct (gz_strm g) as [|z ds|z sti] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk]. split; [|exact Hk].
          apply (GzReadFrameHU.grfh_def_heap_frame_ok m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact WM|].
          intros a [Hz|(bd & kd & Hbd & Hkd & Hra)].
          + unfold gz_zs_kept in Hz. apply HA; [lia|]. pose proof (Hap b k0 (in_owned_in g b bs Ein) Ek0). lia.
          + assert (Ho : In bd (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hbd).
            apply (DJ bd kd); [| exact (Nstrm bd Hbd) | exact Hkd | exact Hra].
            change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_strm g bd Ho).
        - apply (GzReadFrameHU.grfh_inf_heap_frame_ok m m' L L (p + 136) z sti Hst); [intros; reflexivity| exact WM|].
          intros a [Hz|(bd & kd & Hbd & Hkd & Hra)].
          + unfold gz_zs_kept in Hz. apply HA; [lia|]. pose proof (Hap b k0 (in_owned_in g b bs Ein) Ek0). lia.
          + assert (Ho : In bd (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hbd).
            apply (DJ bd kd); [| exact (Nstrm bd Hbd) | exact Hkd | exact Hra].
            change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_strm g bd Ho). } }
    split; [intros E; exfalso; change (gz_bufs (gz_set_in (Some (b, s1)) g)) with (gz_bufs g) in E; congruence|].
    assert (Eow : gz_owned (gz_set_in (Some (b, s1)) g) = gz_owned g)
      by (unfold gz_owned, gz_blks; rewrite Ein; reflexivity).
    split; [exact Hm| unfold gz_apart; rewrite Eow; exact Hap].
  Qed.
End GzZrC2cU.
