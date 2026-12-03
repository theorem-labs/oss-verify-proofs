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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdRepU GzLdBytesU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section RepPost.
  Variable psegsS : list Segment.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Notation REP := (gzrep psegsS gz_defrep gz_infrep).
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.

   
  Definition REPP (m : mem) (L : N -> option block) (p : Z) (g : gzst) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) : Prop :=
    blk_is L (gz_self g) p 248
    /\ rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    /\ length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat
    /\ gz_ranges g
    /\ gzrest psegsS gz_defrep gz_infrep m L p g pa ma ia oa
    /\ (gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
    /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
    /\ gz_apart L g p.

  Lemma REPP_REP : forall m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    REPP m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 -> REP m L p g.
  Proof.
    intros m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H.
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2. exact H.
  Qed.

  Lemma rw_cells_rebytes_L : forall m A cs cs', rw_cells psegsS m A cs -> cells_wf cs' ->
    cells_bytes cs' = cells_bytes cs -> rw_cells psegsS m A cs'.
  Proof. exact (GzRepInP.rw_cells_rebytes_P psegsS). Qed.

  Lemma firstn_mid_skipn : forall (A : Type) (W : list A) (lo n : nat),
    firstn lo W ++ firstn n (skipn lo W) ++ skipn (lo + n) W = W.
  Proof.
    intros A W lo n. rewrite (Nat.add_comm lo n), <- skipn_skipn, firstn_skipn. apply firstn_skipn.
  Qed.

  Lemma gz_load_rep_post : forall (m m' : mem) (L : N -> option block) (p : Z) (g g1 : gzst) (bi : N)
      (ii bs : list Z) (k : block) (pa ma ia oa nx st jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (j1 j2 : list byte) (efx : Z),
    REPP m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ->
    gz_in g = Some (bi, ii) -> L bi = Some k ->
    (g1 = gz_set_again 0 g \/ g1 = gz_set_again 1 (gz_set_again 0 g) \/ g1 = gz_set_eof 1 (gz_set_again 0 g)) ->
    rw_cells psegsS m' p (gz_cells g1 pa ma ia oa nx st jk hw efx rs fn ni no ao pad1 pad2 zr1 zr2) ->
    (Z.to_nat (gz_avail_in g) + length bs <= length ii)%nat ->
    Forall (fun c => 0 <= c < 256) bs ->
    NoDup (gz_blks g) ->
    (forall b2 k2, In b2 (gz_blks g) -> b2 <> bi -> L b2 = Some k2 ->
       0 <= blk_addr k2 /\ blk_addr k2 + blk_size k2 <= 2 ^ 64
       /\ (blk_addr k2 + blk_size k2 <= blk_addr k \/ blk_addr k + blk_size k <= blk_addr k2)) ->
    Frame.wmono psegsS m m' ->
    (forall a, 0 <= a < 2 ^ 64 -> gzfp L p g a -> ~ (blk_addr k <= a < blk_addr k + Z.of_nat (length ii)) ->
       ~ (p + 76 <= a < p + 80) -> ~ (p + 88 <= a < p + 92) -> m' (wa a) = m (wa a)) ->
     
    length j1 = Z.to_nat (fst (gz_in_live g)) ->
    length (j1 ++ zbytes (gz_slice ii (fst (gz_in_live g)) (snd (gz_in_live g))) ++ j2) = length ii ->
    rw_cells psegsS m' (blk_addr k)
      [CB (Z.to_nat (gz_avail_in g)) (zbytes (firstn (Z.to_nat (gz_avail_in g)) ii));
       CB (length bs) (zbytes bs);
       CB (length ii - Z.to_nat (gz_avail_in g) - length bs)
          (skipn (length bs) (skipn (Z.to_nat (gz_avail_in g))
             (j1 ++ zbytes (gz_slice ii (fst (gz_in_live g)) (snd (gz_in_live g))) ++ j2)))] ->
    REP m' L p (gz_set_in (Some (bi, GzReadM.write_at ii (Z.to_nat (gz_avail_in g)) bs)) g1).
  Proof.
    intros m m' L p g g1 bi ii bs k pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 j1 j2 efx
      HP Hin Hk HG1 Hc1 HAB HBS Hnd AP Hmono AGR HJ1 HEL HE1.
    destruct HP as (Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    set (ai := Z.to_nat (gz_avail_in g)) in *.
    set (ii1 := GzReadM.write_at ii ai bs).
    assert (Hl1 : length ii1 = length ii) by (apply GzReadFacts.write_at_length).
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
    assert (EB : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
     
    assert (AWs : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 88 <= a < p + 92) ->
                  m' (wa a) = m (wa a)).
    { intros a Ha H76 H88. apply AGR; [lia | left; exact Ha | | exact H76 | exact H88].
      pose proof (Hap bi k (in_owned_in g bi ii Hin) Hk). lia. }
    assert (AWo : forall b0 k0 a, In b0 (gz_owned g) -> b0 <> bi -> L b0 = Some k0 ->
                  blk_addr k0 <= a < blk_addr k0 + blk_size k0 -> m' (wa a) = m (wa a)).
    { intros b0 k0 a H0 H1 H2 H3. pose proof (AP b0 k0 (EB b0 H0) H1 H2) as AP0.
      pose proof (Hap b0 k0 H0 H2) as Hap0.
      apply AGR; [lia | right; exists b0, k0; split; [exact (EB b0 H0)|];
                  split; [exact (owned_not_self L g p b0 Hap Hs H0)|]; split; [exact H2 | exact H3] | lia | lia | lia]. }
    assert (NOTBI : forall b0, In b0 (match gz_out g with Some (b, _) => [b] | None => [] end
                                     ++ match gz_msg g with GzMsg b _ => [b] | GzNoMsg => [] end
                                     ++ gz_strm_blks (gz_strm g)) -> b0 <> bi).
    { intros b0 H0 E. subst b0. apply Nbi. apply list_elem_of_In. exact H0. }
     
    assert (S0 : gz_s32 0) by (unfold gz_s32; lia).
    assert (S1 : gz_s32 1) by (unfold gz_s32; lia).
    assert (Hr1 : gz_ranges g1).
    { destruct HG1 as [-> | [-> | ->]]; revert Hr S0 S1; unfold gz_ranges; cbn -[gz_u32 gz_s32 gz_s64]; tauto. }
    assert (HBB : GzBytesS.buf_bytes_ok (Some (bi, ii1))).
    { pose proof (GzBytesS.gz_bytes_ok_in g (GzBytesS.gz_ranges_bytes g Hr)) as HB0. rewrite Hin in HB0.
      apply GzLdBytesU.write_at_bytes_ok; [exact HB0 | exact HBS | exact HAB]. }
    assert (G1in : gz_in g1 = gz_in g) by (destruct HG1 as [-> | [-> | ->]]; reflexivity).
    assert (G1live : gz_in_live g1 = gz_in_live g) by (destruct HG1 as [-> | [-> | ->]]; reflexivity).
    assert (G1blks : gz_blks g1 = gz_blks g) by (destruct HG1 as [-> | [-> | ->]]; reflexivity).
     
    set (E := j1 ++ zbytes (gz_slice ii (fst (gz_in_live g)) (snd (gz_in_live g))) ++ j2) in *.
    set (W := zbytes (firstn ai ii) ++ zbytes bs ++ skipn (length bs) (skipn ai E)).
    assert (LW : length W = length ii).
    { unfold W, zbytes. rewrite !length_app, !length_map, !length_skipn, length_firstn, HEL. lia. }
    set (lo := fst (gz_in_live g)) in *. set (hi := snd (gz_in_live g)) in *.
    assert (MID : firstn (Z.to_nat (hi - lo)) (skipn (Z.to_nat lo) W) = zbytes (gz_slice ii1 lo hi)).
    { assert (LIVE : (lo = 0 /\ hi = 0)
                     \/ exists q, gz_next_in g = GpBuf q /\ gz_avail_in g <> 0 /\ lo = q /\ hi = q + gz_avail_in g).
      { unfold lo, hi, gz_in_live. destruct (gz_next_in g) as [q|] eqn:Enx; [| left; split; reflexivity].
        destruct (gz_avail_in g =? 0) eqn:Ez; [left; split; reflexivity|].
        right. exists q. apply Z.eqb_neq in Ez. split; [reflexivity|]. split; [exact Ez|]. split; reflexivity. }
      destruct LIVE as [[-> ->] | (q & Enx & Ez & -> & ->)].
      { unfold gz_slice. reflexivity. }
      unfold gz_slice. replace (Z.to_nat (q + gz_avail_in g - q)) with ai by (unfold ai; lia).
      assert (EE : E = j1 ++ zbytes (firstn ai (skipn (Z.to_nat q) ii)) ++ j2).
      { unfold E, gz_slice. replace (Z.to_nat (q + gz_avail_in g - q)) with ai by (unfold ai; lia). reflexivity. }
      assert (HJq : length j1 = Z.to_nat q) by (rewrite HJ1; reflexivity).
      unfold W. apply (GzLdRepU.live_after_load ii bs E j1 j2 (Z.to_nat q) ai HAB); [lia | exact HEL | exact HJq | exact EE]. }
    assert (CNEW : rw_cells psegsS m' ia
                     [CB (Z.to_nat lo) (firstn (Z.to_nat lo) W);
                      CB (Z.to_nat (hi - lo)) (zbytes (gz_slice ii1 lo hi));
                      CB (length ii1 - Z.to_nat hi) (skipn (Z.to_nat hi) W)]).
    { rewrite <- HA. eapply rw_cells_rebytes_L; [exact HE1 | |].
      - cbn [cells_wf cell_wf]. unfold zbytes, gz_slice. rewrite length_firstn, length_map, length_firstn, length_skipn,
          length_skipn, Hl1. split; [lia|]. split; [lia|]. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite <- MID.
        replace (Z.to_nat hi) with (Z.to_nat lo + Z.to_nat (hi - lo))%nat by lia.
        rewrite firstn_mid_skipn. reflexivity. }
    exists pa, ma, ia, oa, nx, st, jk, hw, efx, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [destruct HG1 as [-> | [-> | ->]]; exact Hs|].
    split; [exact Hc1|].
    do 4 (split; [assumption|]).
    split; [apply GzBytesS.gz_ranges_of;
            [ revert Hr1; unfold gz_ranges; cbn [gz_set_in gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk
                gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
                gz_avail_out]; tauto
            | exact (GzBytesS.gz_bytes_ok_set_in _ g1 (GzBytesS.gz_ranges_bytes g1 Hr1) HBB)
            | exact (GzBytesS.gz_ranges_posbound g1 Hr1) ]|].
    split.
    { destruct HG1 as [EG1 | [EG1 | EG1]]; subst g1;
      (split; [exact Hpb|]);
      (split; [ destruct Hpb as (k0 & Hk0 & HA0 & Hn0); apply (rw_cells_agree psegsS m m' pa _ Hpc Hmono); intros a Hr2;
                apply (AWo _ k0 a (in_owned_path g) Hpath Hk0); cbn [cells_size csize] in Hr2; lia |]);
      (split; [ unfold msg_ok in *; cbn [gz_set_in gz_set_again gz_set_eof gz_msg gz_err];
                destruct (gz_msg g) as [|b s] eqn:Em; [exact Hmsg|];
                destruct Hmsg as (He & (k0 & Hk0 & HA0 & Hn0) & Hc2); split; [exact He|];
                split; [exists k0; auto|];
                apply (rw_cells_agree psegsS m m' ma _ Hc2 Hmono); intros a Hr2;
                apply (AWo b k0 a (in_owned_msg g b s Em) ltac:(apply NOTBI; rewrite ?Em; apply in_or_app; right;
                         apply in_or_app; left; left; reflexivity) Hk0); cbn [cells_size csize] in Hr2; lia |]);
      (split; [ intros _; split;
                [ unfold buf_ok; cbn [gz_set_in gz_set_again gz_set_eof gz_in];
                  split; [exists k; split; [exact Hk|]; split; [exact HA | lia]|];
                  unfold gz_in_live in *; cbn [gz_set_in gz_set_again gz_set_eof gz_next_in gz_avail_in];
                  split; [exact Hlh|]; split; [rewrite Hl1; exact Hh|];
                  eexists _, _; exact CNEW
                | apply (buf_ok_agree psegsS m m' L _ _ _ _ Ho Hmono);
                  intros b0 s0 k0 a E0 Hk0 Hr2; cbn [gz_set_in gz_set_again gz_set_eof gz_out] in E0;
                  exact (AWo b0 k0 a (in_owned_out g b0 s0 E0)
                           ltac:(apply NOTBI; rewrite ?E0; apply in_or_app; left; left; reflexivity) Hk0 Hr2) ] |]);
      ( unfold gz_strm_ok in *; cbn [gz_set_in gz_set_again gz_set_eof gz_strm];
        destruct (gz_strm g) as [|z ds|z st0] eqn:Es; [exact I| |];
        [ destruct Hst as [Hd Hk0]; split; [|exact Hk0];
          apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hmono|];
          intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)];
          [ apply AWs; unfold gz_zs_kept in Hz; lia
          | assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0);
            apply (AWo b0 k0 a Ho2); [|exact Hk2| exact Hr2];
            apply NOTBI; apply in_or_app; right; apply in_or_app; right; rewrite ?Es; exact Hb0 ]
        | apply (FIH m m' L L (p + 136) z st0 Hst); [intros; reflexivity| exact Hmono|];
          intros a [Hz|(b0 & k0 & Hb0 & Hk2 & Hr2)];
          [ apply AWs; unfold gz_zs_kept in Hz; lia
          | assert (Ho2 : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0);
            apply (AWo b0 k0 a Ho2); [|exact Hk2| exact Hr2];
            apply NOTBI; apply in_or_app; right; apply in_or_app; right; rewrite ?Es; exact Hb0 ] ] ). }
    split; [intros E0; destruct HG1 as [-> | [-> | ->]]; change (gz_bufs g = false) in E0; rewrite BU in E0;
            discriminate E0|].
    split; [destruct HG1 as [-> | [-> | ->]]; exact Hm|].
    intros b0 k0 H0 Hk0.
    rewrite (GzRepInP.gz_owned_set_in g1 bi ii ii1 ltac:(rewrite G1in; exact Hin)) in H0.
    unfold gz_owned in H0. rewrite G1blks in H0. exact (Hap b0 k0 H0 Hk0).
  Qed.
End RepPost.
