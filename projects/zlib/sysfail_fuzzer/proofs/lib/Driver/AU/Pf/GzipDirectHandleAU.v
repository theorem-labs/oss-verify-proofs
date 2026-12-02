(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Cells Mem Step ZBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzWrite_m GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gz_comp_proofP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzStateAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation ab3_addr := LibBlkMapA.ab3_addr.
#[local] Abbreviation ab3_size := LibBlkMapA.ab3_size.

Lemma gzcm_buf_subA : forall (m : mem) (L : N -> option ablk3) (o : option (N * list Z)) (a lo hi lo' hi' : Z),
  GzStateAU.buf_okA m L o a lo hi -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> GzStateAU.buf_okA m L o a lo' hi'.
Proof.
  intros m L o a lo hi lo' hi' H H1 H2 H3. destruct o as [[b s]|]; [|exact I].
  destruct H as (Hblk & [H0 H01] & Hh & (j1 & j2 & Hc) & Hsh).
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HS & Hj2 & _).
  split; [exact Hblk|]. split; [lia|]. split; [lia|]. split; [| exact Hsh].
  assert (LW : length (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2) = length s) by (rewrite !length_app; lia).
  pose proof (GzStateP.slice_window s lo hi lo' hi' j1 j2 H0 H1 H2 H3 Hh Hj1) as SW.
  exists (firstn (Z.to_nat lo') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2)),
         (skipn (Z.to_nat hi') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2)).
  apply (InitMem.rw_cells_recast psegsAUS m a _ _ Hc).
  - cbn [cells_wf cell_wf]. rewrite <- SW. rewrite !length_firstn, !length_skipn, LW. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite <- SW.
    replace (skipn (Z.to_nat hi') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2))
      with (skipn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2)))
      by (rewrite skipn_skipn; f_equal; lia).
    rewrite firstn_skipn. rewrite firstn_skipn. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma gzcm_buf_emptyA : forall (m : mem) (L : N -> option ablk3) (o : option (N * list Z)) (a lo hi : Z),
  GzStateAU.buf_okA m L o a lo hi -> GzStateAU.buf_okA m L o a 0 0.
Proof.
  intros m L o a lo hi H. destruct o as [[b s]|]; [|exact I].
  destruct H as (Hblk & [H0 H01] & Hh & (j1 & j2 & Hc) & Hsh).
  pose proof Hc as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (Hj1 & HS & Hj2 & _).
  split; [exact Hblk|]. split; [lia|]. split; [lia|]. split; [| exact Hsh].
  exists [], (j1 ++ GzStateP.zbytes (gz_slice s lo hi) ++ j2).
  apply (InitMem.rw_cells_recast psegsAUS m a _ _ Hc).
  - cbn [cells_wf cell_wf]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact I].
    rewrite !length_app. lia.
  - cbn [cells_bytes cbytes]. change (GzStateP.zbytes (gz_slice s 0 0)) with (@nil byte). cbn [app].
    rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.
Section Representation.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Notation repA := (GzStateAU.gzrepA gz_defrep gz_infrep).
Lemma advance : forall (m m' : mem) (L : N -> option ablk3) (p k v X136 : Z) (g : gzst)
      (bi : N) (bsi : list Z) (kb : ablk3),
    repA m L p g -> Frame.wmono psegsAUS m m' ->
    gz_strm g = GzNoStrm -> gz_out g = None ->
    gz_in g = Some (bi, bsi) -> L bi = Some kb ->
    0 <= k <= gz_avail_in g -> gz_s32 v ->
    (gz_avail_in g - k <> 0 -> X136 = GzStateP.gz_ptr_val (ab3_addr kb) (GzWrite_m.ptr_add (gz_next_in g) k)) ->
    (forall a, GzStateBlkA.gzfpA L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
       m' (wa a) = m (wa a)) ->
    (forall a, GzStateBlkA.gzfpA L p g a -> m' (wa (shadow_of a)) = m (wa (shadow_of a))) ->
    (forall b kx, In b (gz_blks g) -> L b = Some kx ->
       m' (wa (shadow_of (ab3_addr kx))) = m (wa (shadow_of (ab3_addr kx)))) ->
    rw_cells psegsAUS m' (p + 76) [C4 (Z_to_bv 64 v)] -> rw_cells psegsAUS m' (p + 136) [C8 (Z_to_bv 64 X136)] ->
    rw_cells psegsAUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g - k))] ->
    repA m' L p (gz_set_avail_in (gz_avail_in g - k) (gz_set_next_in (GzWrite_m.ptr_add (gz_next_in g) k) (gz_set_again v g))).
  Proof.
    intros m m' L p k v X136 g bi bsi kb REP WM SN ON GIN LB KR HV HX AG AGH AGH0 C76 C136 C144.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT & BLK).
    pose proof (rw_cells_bound psegsAUS _ _ _ CL) as [B0 _].
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (EB : forall b0, In b0 (GzStateBlkA.gz_ownedA g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g). right. exact H0. }
    assert (AW : forall b0 k0 a, In b0 (GzStateBlkA.gz_ownedA g) -> L b0 = Some k0 ->
                   ab3_addr k0 <= a < ab3_addr k0 + ab3_size k0 ->
                   m' (wa a) = m (wa a) /\ m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros b0 k0 a H0 Hk Hr2. pose proof (APT b0 k0 H0 Hk) as Hap.
      assert (FP : GzStateBlkA.gzfpA L p g a).
      { right. exists b0, k0. split; [exact (EB b0 H0)|].
        split; [exact (GzStateAU.owned_not_selfA L g p b0 APT BS H0)|]. split; [exact Hk| exact Hr2]. }
      split; [apply AG; [exact FP | clear - Hr2 Hap; lia | clear - Hr2 Hap; lia] | exact (AGH a FP)]. }
    destruct RS as (Hpb & Hpc & Hpsh & Hmsg & Hbuf & Hs).
    assert (BU : GzStateP.gz_bufs g = true).
    { destruct (GzStateP.gz_bufs g) eqn:EB2; [reflexivity|].
      destruct (BF eq_refl) as (I0 & _). rewrite GIN in I0. discriminate I0. }
    destruct (Hbuf BU) as (BI & _). rewrite GIN in BI.
    pose proof BI as ((k' & Lk' & HA' & Hn') & _). rewrite LB in Lk'. injection Lk' as <-.
    set (g' := gz_set_avail_in (gz_avail_in g - k) (gz_set_next_in (GzWrite_m.ptr_add (gz_next_in g) k) (gz_set_again v g))).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, X136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: firstn 11 (skipn 15 cs0) ++ nth 26 cs0 (CB 0 [])
                         :: nth 27 cs0 (CB 0 []) :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GzStateP.c8 (if gz_avail_in g' =? 0 then X136 else GzStateP.gz_ptr_val ia (gz_next_in g'))
                   = C8 (Z_to_bv 64 X136)).
      { unfold g'. cbn [gz_avail_in gz_next_in gz_set_avail_in gz_set_next_in gz_set_again GzStateP.c8].
        destruct (Z.eqb_spec (gz_avail_in g - k) 0) as [Z0|Z0]; [reflexivity|].
        cbn [GzStateP.gz_ptr_val]. rewrite (HX Z0), HA'. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ C4 (Z_to_bv 64 v) :: firstn 11 (skipn 15 cs0)
                         ++ GzStateP.c8 (if gz_avail_in g' =? 0 then X136 else GzStateP.gz_ptr_val ia (gz_next_in g'))
                         :: C4 (Z_to_bv 64 (gz_avail_in g - k)) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (gz_comp_proofP.cells_upd3 psegsAUS m m' p 76 136 148 _ _ _ _ _ _ (C4 (Z_to_bv 64 v)) (C8 (Z_to_bv 64 X136))
               (C4 (Z_to_bv 64 (gz_avail_in g - k))) CL WM eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C76.
      - exact C136.
      - change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8. replace (p + 136 + 8) with (p + 144) by lia.
        exact C144. }
    subst g'.
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (GzCompModelL.ranges_dir g (GzWrite_m.ptr_add (gz_next_in g) k) v
                     (gz_avail_in g - k) HV ltac:(clear - KR; lia) RG)|].
    split.
    { split; [exact Hpb|]. split.
      { destruct Hpb as (k0 & Hk & HA & Hn). apply (GzStateP.rw_cells_agree psegsAUS m m' pa _ Hpc WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AW _ k0 a (GzStateP.in_owned_path g) Hk). lia. }
      split.
      { destruct Hpb as (k0 & Hk & HA & Hn).
        pose proof (rw_cells_bound psegsAUS _ _ _ Hpc) as [PB0 _].
        apply (GzStateAU.blk_shA_agree m m' pa _ PB0 Hpsh).
        - apply (AW _ k0 pa (GzStateP.in_owned_path g) Hk). lia.
        - intros x Hx. apply (AW _ k0 x (GzStateP.in_owned_path g) Hk). lia. }
      split.
      { unfold GzStateAU.msg_okA in *. cbn [gz_msg gz_err gz_set_avail_in gz_set_next_in gz_set_again].
        destruct (gz_msg g) as [|mb ms] eqn:EM; [exact Hmsg|].
        destruct Hmsg as (HE & HB & HC & HSH). split; [exact HE|]. split; [exact HB|].
        destruct HB as (k0 & Hk & HA & Hn).
        pose proof (rw_cells_bound psegsAUS _ _ _ HC) as [MB0 _].
        split.
        - apply (GzStateP.rw_cells_agree psegsAUS m m' ma _ HC WM).
          intros a Ha. cbn [cells_size csize] in Ha. apply (AW mb k0 a (GzStateP.in_owned_msg g mb ms EM) Hk). lia.
        - apply (GzStateAU.blk_shA_agree m m' ma _ MB0 HSH).
          + apply (AW mb k0 ma (GzStateP.in_owned_msg g mb ms EM) Hk). lia.
          + intros x Hx. apply (AW mb k0 x (GzStateP.in_owned_msg g mb ms EM) Hk). lia. }
      split.
      { intros HB. split.
        - cbn [gz_in gz_set_avail_in gz_set_next_in gz_set_again]. rewrite GIN.
          refine (GzStateAU.buf_okA_agree m m' L L _ ia _ _ _ WM _ _ _).
          + unfold gz_in_live. cbn [gz_next_in gz_avail_in gz_set_avail_in gz_set_next_in gz_set_again].
            destruct (gz_next_in g) as [q|a] eqn:NEXT; cbn [GzWrite_m.ptr_add].
            * destruct (Z.eqb_spec (gz_avail_in g - k) 0) as [Z0|Z0]; cbn [fst snd].
              { exact (gzcm_buf_emptyA m L _ ia _ _ BI). }
              unfold gz_in_live in BI. rewrite NEXT in BI.
              rewrite (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(clear - KR Z0; lia)) in BI.
              cbn [fst snd] in BI. eapply gzcm_buf_subA; [exact BI| | |]; clear - KR; lia.
            * exact (gzcm_buf_emptyA m L _ ia _ _ BI).
          + intros b s E. reflexivity.
          + intros b s k0 a Eo Hk Ha. injection Eo as <- <-.
            exact (AW bi k0 a (GzStateP.in_owned_in g bi bsi GIN) Hk Ha).
          + intros b s k0 Eo Hk. injection Eo as <- <-.
            exact (AGH0 bi k0 (EB bi (GzStateP.in_owned_in g bi bsi GIN)) Hk).
        - cbn [gz_out gz_set_avail_in gz_set_next_in gz_set_again]. rewrite ON. exact I. }
      unfold GzStateAU.gz_strm_okA. cbn [gz_strm gz_set_avail_in gz_set_next_in gz_set_again]. rewrite SN.
      exact I. }
    split; [exact BF|]. split; [exact MD|]. split; [exact APT|].
    destruct BLK as (AL & SZ & RV). split; [exact AL|]. split; [| exact RV].
    apply (GzStateAU.shz0_agreeA psegsAUS m m' p 248 B0 ltac:(lia) SZ). intros x Hx. apply AGH. left. exact Hx.
  Qed.
End Representation.
