(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.

 
Definition blk_shA (m : mem) (a n : Z) : Prop := shz psegsAUS m a n /\ amem_rng a n.

Section GzRepA.
   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

   
  Definition msg_okA (m : mem) (L : N -> option ablk3) (g : gzst) (ma : Z) : Prop :=
    match gz_msg g with
    | GzNoMsg => ma = 0
    | GzMsg b s => gz_err g <> Z_MEM_ERROR
                   /\ blk_isA L b ma (Z.of_nat (length s) + 1)
                   /\ rw_cells psegsAUS m ma [CB (length s + 1) (GzStateP.zbytes (s ++ [0]))]
                   /\ blk_shA m ma (Z.of_nat (length s) + 1)
    end.
  

  Definition buf_okA (m : mem) (L : N -> option ablk3) (o : option (N * list Z)) (a lo hi : Z) : Prop :=
    match o with
    | None => True
    | Some (b, s) =>
        blk_isA L b a (Z.of_nat (length s)) /\ 0 <= lo <= hi /\ hi <= Z.of_nat (length s)
        /\ (exists j1 j2, rw_cells psegsAUS m a [CB (Z.to_nat lo) j1;
                                               CB (Z.to_nat (hi - lo)) (GzStateP.zbytes (gz_slice s lo hi));
                                               CB (length s - Z.to_nat hi) j2])
        /\ blk_shA m a (Z.of_nat (length s))
    end.

   
  Definition gz_strm_okA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    match gz_strm g with
    | GzNoStrm => True
    | GzDef z ds => gz_defrep m L (p + 136) z ds /\ ZdRdiBlkDefU.dsk_blk ds
    | GzInf z st => gz_infrep m L (p + 136) z st
    end.
   
  Definition gzrestA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) (pa ma ia oa : Z) : Prop :=
    blk_isA L (gz_path_blk g) pa (Z.of_nat (length (gz_path g)) + 1)
    /\ rw_cells psegsAUS m pa [CB (length (gz_path g) + 1) (GzStateP.zbytes (gz_path g ++ [0]))]
    /\ blk_shA m pa (Z.of_nat (length (gz_path g)) + 1)
    /\ msg_okA m L g ma
    /\ (GzStateP.gz_bufs g = true -> buf_okA m L (gz_in g) ia (fst (gz_in_live g)) (snd (gz_in_live g))
                                     /\ buf_okA m L (gz_out g) oa (fst (gz_out_live g)) (snd (gz_out_live g)))
    /\ gz_strm_okA m L p g.

   
  Definition gzrepA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    exists (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
      blk_isA L (gz_self g) p 248
      /\ rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
      /\ gz_ranges g
      /\ gzrestA m L p g pa ma ia oa
      /\ (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
      /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
      /\ gz_apartA L g p
      /\ gz_blkA m p.

   
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Definition gz_handle_invA (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst) : Prop :=
    gzrepA m L p g
    /\ (gz_mode g = GZ_READ -> gz_rhinv m L p g)
    /\ (gz_mode g = GZ_WRITE -> gz_have g = 0 /\ gz_whinv m L p g).
End GzRepA.

 
 
 
 
Lemma bytes_at_agreeA : forall segs (m m' : mem) A bs, bytes_at segs m A bs ->
  (forall i, (i < length bs)%nat -> m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) ->
  bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (H0 & H1 & HB) HE. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (HB i Hi). unfold mrd. rewrite (HE i Hi). reflexivity.
Qed.

 
Lemma nshz_coverA : forall P len (i : nat), 0 <= P -> (0 < i)%nat -> (i < nshz P len)%nat ->
  exists x, P <= x < P + len /\ shadow_of x = shadow_of P + Z.of_nat i.
Proof.
  intros P len i HP Hi Hn. exists (8 * (Z.shiftr P 3 + Z.of_nat i)).
  unfold nshz in Hn. unfold shadow_of. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  split; [| rewrite Z.mul_comm, Z.div_mul by lia; lia].
  assert (H1 : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shz0_agreeA : forall segs (m m' : mem) P len, 0 <= P -> 0 < len -> shz0 segs m P len ->
  (forall x, P <= x < P + len -> m' (wa (shadow_of x)) = m (wa (shadow_of x))) -> shz0 segs m' P len.
Proof.
  intros segs m m' P len HP Hl H HE. unfold shz0, u8ro in *. apply (bytes_at_agreeA segs m m' _ _ H).
  intros i Hi. rewrite repeat_length in Hi. destruct i as [|j].
  - change (Z.of_nat 0) with 0. rewrite Z.add_0_r. apply HE. lia.
  - destruct (nshz_coverA P len (S j) HP ltac:(lia) Hi) as (x & Hx & Ex). rewrite <- Ex. apply HE. exact Hx.
Qed.

Lemma shz_agreeA : forall segs (m m' : mem) P len, 0 <= P -> shz segs m P len ->
  m' (wa (shadow_of P)) = m (wa (shadow_of P)) ->
  (forall x, P <= x < P + len -> m' (wa (shadow_of x)) = m (wa (shadow_of x))) -> shz segs m' P len.
Proof.
  intros segs m m' P len HP (r & Hr & H) H0 HE. exists r. split; [exact Hr|].
  unfold u8ro in *. apply (bytes_at_agreeA segs m m' _ _ H).
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  destruct i as [|j].
  - change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact H0.
  - destruct (nshz_coverA P len (S j) HP ltac:(lia) ltac:(lia)) as (x & Hx & Ex). rewrite <- Ex. apply HE. exact Hx.
Qed.

Lemma blk_shA_agree : forall (m m' : mem) a n, 0 <= a -> blk_shA m a n ->
  m' (wa (shadow_of a)) = m (wa (shadow_of a)) ->
  (forall x, a <= x < a + n -> m' (wa (shadow_of x)) = m (wa (shadow_of x))) -> blk_shA m' a n.
Proof. intros m m' a n Ha [H1 H2] H0 HE. split; [exact (shz_agreeA _ m m' a n Ha H1 H0 HE) | exact H2]. Qed.

Section GzRepAgreeA.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

  

  Definition gz_keepA (L : N -> option ablk3) (p : Z) (g : gzst) (m m' : mem) : Prop :=
    (forall a, gzfpA L p g a -> m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a)))
    /\ (forall b k, In b (gz_blks g) -> L b = Some k ->
          m' (wa (shadow_of (ab3_addr k))) = m (wa (shadow_of (ab3_addr k)))).

  

  Definition GZA_DEFREP_HEAP_FRAME : Prop :=
    forall (m m' : mem) L L' pv z ds, gz_defrep m L pv z ds ->
      (forall b, In b (gz_def_blks ds) -> L' b = L b) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
      (forall a, GzStateP.gz_zs_kept pv a \/ gz_blks_fpA L (gz_def_blks ds) a ->
         m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall a, pv <= a < pv + 112 -> m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_def_blks ds) -> L b = Some k ->
         m' (wa (shadow_of (ab3_addr k))) = m (wa (shadow_of (ab3_addr k)))) ->
      gz_defrep m' L' pv z ds.
  Definition GZA_INFREP_HEAP_FRAME : Prop :=
    forall (m m' : mem) L L' pv z st, gz_infrep m L pv z st ->
      (forall b, In b (gz_inf_blks st) -> L' b = L b) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
      (forall a, GzStateP.gz_zs_kept pv a \/ gz_blks_fpA L (gz_inf_blks st) a ->
         m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall a, pv <= a < pv + 112 -> m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
      (forall b k, In b (gz_inf_blks st) -> L b = Some k ->
         m' (wa (shadow_of (ab3_addr k))) = m (wa (shadow_of (ab3_addr k)))) ->
      gz_infrep m' L' pv z st.

   
  Lemma owned_not_selfA : forall (L : N -> option ablk3) g p b, gz_apartA L g p -> blk_isA L (gz_self g) p 248 ->
    In b (gz_ownedA g) -> b <> gz_self g.
  Proof.
    intros L g p b Hap (k & Hk & HA & Hn) Hb E. subst b. specialize (Hap _ k Hb Hk). lia.
  Qed.

  Lemma buf_okA_agree : forall (m m' : mem) L L' o a lo hi,
    buf_okA m L o a lo hi -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    (forall b s, o = Some (b, s) -> L' b = L b) ->
    (forall b s k x, o = Some (b, s) -> L b = Some k -> ab3_addr k <= x < ab3_addr k + ab3_size k ->
       m' (wa x) = m (wa x) /\ m' (wa (shadow_of x)) = m (wa (shadow_of x))) ->
    (forall b s k, o = Some (b, s) -> L b = Some k ->
       m' (wa (shadow_of (ab3_addr k))) = m (wa (shadow_of (ab3_addr k)))) ->
    buf_okA m' L' o a lo hi.
  Proof.
    intros m m' L L' o a lo hi H Hmono HL HA HS. unfold buf_okA in *. destruct o as [[b s]|]; [| exact I].
    destruct H as ((k & Hk & Ek & Hn) & Hr1 & Hr2 & (j1 & j2 & Hc) & Hsh).
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
    split; [exists k; rewrite (HL b s eq_refl); auto|]. split; [exact Hr1|]. split; [exact Hr2|].
    assert (SZ : Z.of_nat (cells_size [CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (GzStateP.zbytes (gz_slice s lo hi));
                                       CB (length s - Z.to_nat hi) j2]) = Z.of_nat (length s))
      by (cbn [cells_size csize]; lia).
    split.
    - exists j1, j2. apply (GzStateP.rw_cells_agree psegsAUS m m' a _ Hc Hmono). intros x Hx. rewrite SZ in Hx.
      apply (HA b s k x eq_refl Hk). lia.
    - apply (blk_shA_agree m m' a _ B0 Hsh).
      + rewrite <- Ek. exact (HS b s k eq_refl Hk).
      + intros x Hx. apply (HA b s k x eq_refl Hk). lia.
  Qed.

   
  Lemma gzrepA_agree : forall (m m' : mem) L L' p g,
    GZA_DEFREP_HEAP_FRAME -> GZA_INFREP_HEAP_FRAME ->
    gzrepA gz_defrep gz_infrep m L p g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    (forall b, In b (gz_blks g) -> L' b = L b) ->
    gz_keepA L p g m m' ->
    gzrepA gz_defrep gz_infrep m' L' p g.
  Proof.
    intros m m' L L' p g FDH FIH (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 &
                                 zr1 & zr2 & Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap & Hblk)
      Hmono HL [Ha HS].
    pose proof (rw_cells_bound psegsAUS _ _ _ Hc) as [B0 B1].
    cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    assert (EB : forall b0, In b0 (gz_ownedA g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_ownedA g). right. exact H0. }
    assert (AW : forall b0 k a, In b0 (gz_ownedA g) -> L b0 = Some k ->
                 ab3_addr k <= a < ab3_addr k + ab3_size k ->
                 m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b0 k a H0 Hk Hr2. apply Ha. right. exists b0, k.
      split; [exact (EB b0 H0)|]. split; [exact (owned_not_selfA L g p b0 Hap Hs H0)|]. split; [exact Hk| exact Hr2]. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct Hs as (k & Hk & HA & Hn). exists k. rewrite (HL _ (or_introl eq_refl)). auto. }
    split.
    { apply (GzStateP.rw_cells_agree psegsAUS m m' p _ Hc Hmono). intros a Hr2. apply Ha. left.
      cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in Hr2. lia. }
    do 4 (split; [assumption|]). split; [exact Hr|].
    split.
    { destruct Hrest as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hst).
      pose proof (rw_cells_bound psegsAUS _ _ _ Hpc) as [PB0 PB1]. cbn [cells_size csize] in PB1.
      split.
      { destruct Hpb as (k & Hk & HA & Hn). exists k. rewrite (HL _ (EB _ (GzStateP.in_owned_path g))). auto. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (GzStateP.rw_cells_agree psegsAUS m m' pa _ Hpc Hmono). intros a Hr2.
        apply (AW _ k a (GzStateP.in_owned_path g) Hk). cbn [cells_size csize] in Hr2. lia. }
      split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (blk_shA_agree m m' pa _ PB0 Hpsh).
        - apply (AW _ k pa (GzStateP.in_owned_path g) Hk). lia.
        - intros x Hx. apply (AW _ k x (GzStateP.in_owned_path g) Hk). lia. }
      split.
      { unfold msg_okA in *. destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|].
        destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc2 & Hsh2).
        pose proof (rw_cells_bound psegsAUS _ _ _ Hc2) as [MB0 MB1]. cbn [cells_size csize] in MB1.
        split; [exact He|].
        split; [exists k; rewrite (HL _ (EB _ (GzStateP.in_owned_msg g b s Em))); auto|].
        split.
        - apply (GzStateP.rw_cells_agree psegsAUS m m' ma _ Hc2 Hmono). intros a Hr2.
          apply (AW b k a (GzStateP.in_owned_msg g b s Em) Hk). cbn [cells_size csize] in Hr2. lia.
        - apply (blk_shA_agree m m' ma _ MB0 Hsh2).
          + apply (AW b k ma (GzStateP.in_owned_msg g b s Em) Hk). lia.
          + intros x Hx. apply (AW b k x (GzStateP.in_owned_msg g b s Em) Hk). lia. }
      split.
      { intros Hb2. destruct (Hbuf Hb2) as [Hi Ho]. split.
        - apply (buf_okA_agree m m' L L' _ _ _ _ Hi Hmono).
          + intros b0 s0 E. exact (HL b0 (EB _ (GzStateP.in_owned_in g b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (GzStateP.in_owned_in g b0 s0 E) Hk Hr2).
          + intros b0 s0 k E Hk. exact (HS b0 k (EB _ (GzStateP.in_owned_in g b0 s0 E)) Hk).
        - apply (buf_okA_agree m m' L L' _ _ _ _ Ho Hmono).
          + intros b0 s0 E. exact (HL b0 (EB _ (GzStateP.in_owned_out g b0 s0 E))).
          + intros b0 s0 k a E Hk Hr2. exact (AW b0 k a (GzStateP.in_owned_out g b0 s0 E) Hk Hr2).
          + intros b0 s0 k E Hk. exact (HS b0 k (EB _ (GzStateP.in_owned_out g b0 s0 E)) Hk). }
      { unfold gz_strm_okA in *. destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |].
        - destruct Hst as [Hd Hk0]. split; [|exact Hk0].
          apply (FDH m m' L L' (p + 136) z ds Hd); [| exact Hmono| | |].
          + intros b0 Hb0. apply HL. apply EB. apply GzStateP.in_owned_strm. rewrite Es. exact Hb0.
          + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * apply Ha. left. unfold GzStateP.gz_zs_kept in Hz. lia.
            * assert (Ho : In b0 (gz_ownedA g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
              exact (AW b0 k a Ho Hk2 Hr2).
          + intros a Ha0. assert (Hf : gzfpA L p g a) by (left; lia). exact (proj2 (Ha a Hf)).
          + intros b0 k Hb0 Hk2. apply (HS b0 k); [| exact Hk2]. apply EB. apply GzStateP.in_owned_strm.
            rewrite Es. exact Hb0.
        - apply (FIH m m' L L' (p + 136) z st0 Hst); [| exact Hmono| | |].
          + intros b0 Hb0. apply HL. apply EB. apply GzStateP.in_owned_strm. rewrite Es. exact Hb0.
          + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
            * apply Ha. left. unfold GzStateP.gz_zs_kept in Hz. lia.
            * assert (Ho : In b0 (gz_ownedA g)) by (apply GzStateP.in_owned_strm; rewrite Es; exact Hb0).
              exact (AW b0 k a Ho Hk2 Hr2).
          + intros a Ha0. assert (Hf : gzfpA L p g a) by (left; lia). exact (proj2 (Ha a Hf)).
          + intros b0 k Hb0 Hk2. apply (HS b0 k); [| exact Hk2]. apply EB. apply GzStateP.in_owned_strm.
            rewrite Es. exact Hb0. } }
    split; [exact Hb|]. split; [exact Hm|].
    split.
    { intros b0 k H0 Hk. rewrite (HL b0 (EB _ H0)) in Hk. exact (Hap b0 k H0 Hk). }
    destruct Hblk as (AL & SZ & RV). split; [exact AL|]. split; [| exact RV].
    apply (shz0_agreeA psegsAUS m m' p 248 B0 ltac:(lia) SZ). intros x Hx. apply Ha. left. exact Hx.
  Qed.
End GzRepAgreeA.

 
 
 
Section GzRepStkA.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

   
  Lemma below_floor_keptA : forall (m m' : mem) (lo sp a : Z),
    ATOP <= lo -> 0 <= a <= ATOP ->
    (forall x : word, ~ (lo <= bv_unsigned x < sp) -> m' x = m x) ->
    (a < ATOP -> m' (wa a) = m (wa a)) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a)).
  Proof.
    intros m m' lo sp a LO Ha HX. pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    split.
    - intros Hlt. apply HX. unfold wa. rewrite unsigned_lit by lia. lia.
    - apply HX. unfold wa, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite unsigned_lit by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

   
  Lemma gz_in_heapA_blk : forall (L : N -> option ablk3) g (LB : list ablk3) b k,
    gz_in_heapA L g LB -> In b (gz_blks g) -> L b = Some k -> In k LB.
  Proof.
    intros L g LB b k (_ & HI & _) Hb Hk. destruct (HI b Hb) as (k' & Hk' & Hin). congruence.
  Qed.

  

  Lemma gzrepA_stk_chg : forall (m m' : mem) (L : N -> option ablk3) p g (LB : list ablk3) (lo sp : Z),
    GZA_DEFREP_HEAP_FRAME gz_defrep -> GZA_INFREP_HEAP_FRAME gz_infrep ->
    gzrepA gz_defrep gz_infrep m L p g -> gz_in_heapA L g LB ->
    (forall k, In k LB -> 0 <= ab3_addr k /\ 0 <= ab3_size k /\ ab3_addr k + ab3_size k <= ATOP) ->
    ATOP <= lo ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    (forall x : word, ~ (lo <= bv_unsigned x < sp) -> m' x = m x) ->
    gzrepA gz_defrep gz_infrep m' L p g.
  Proof.
    intros m m' L p g LB lo sp FDH FIH REP IH BL LO Hmono HX.
    apply (gzrepA_agree gz_defrep gz_infrep m m' L L p g FDH FIH REP Hmono); [intros b _; reflexivity|].
    assert (SELF : exists k, L (gz_self g) = Some k /\ ab3_addr k = p /\ 248 <= ab3_size k).
    { destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & _). exact Hs. }
    split.
    - intros a Hfp.
      assert (RA : 0 <= a < ATOP).
      { destruct Hfp as [Hp|(b & k & Hb & _ & Hk & Hr)].
        - destruct SELF as (k & Hk & HA & Hn).
          destruct (BL k (gz_in_heapA_blk L g LB (gz_self g) k IH (or_introl eq_refl) Hk)) as (? & ? & ?). lia.
        - destruct (BL k (gz_in_heapA_blk L g LB b k IH Hb Hk)) as (? & ? & ?). lia. }
      destruct (below_floor_keptA m m' lo sp a LO ltac:(lia) HX) as [K1 K2]. split; [apply K1; lia | exact K2].
    - intros b k Hb Hk. destruct (BL k (gz_in_heapA_blk L g LB b k IH Hb Hk)) as (? & ? & ?).
      destruct (below_floor_keptA m m' lo sp (ab3_addr k) LO ltac:(lia) HX) as [_ K2]. exact K2.
  Qed.
End GzRepStkA.
