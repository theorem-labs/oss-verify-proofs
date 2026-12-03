(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateState InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzRunS GzRunFacts GzReadM GzErrorS GzWriteRun GzCloseM GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseRunNoWf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation G0 := ZHooksD.G0.






Lemma gzc_tail_run_q : forall g fd (f : Z -> Z) (Q : Z -> Prop) own, (forall r, Q (f r)) ->
  Permutation own (gzc_msgl g ++ [gz_path_blk g; gz_self g]) ->
  GzRunNoWf.gz_runL_nowf 0 0 G0
    (fun hk => ZIface.sbind (GzErrorS.gz_msg_free_h hk g) (fun _ =>
               ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g)) (fun _ =>
               ZIface.sbind (ZHooksS.gh_close hk fd) (fun r =>
               ZIface.sbind (ZHooksS.gh_free hk (gz_self g)) (fun _ => ZIface.sret (f r))))))
    own (fun a kept => kept = [] /\ Q a).
Proof.
  intros g fd f Q own HQ P.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k [gz_path_blk g; gz_self g]) _ (gzc_msg_free_perm g _ own P) _).
  intros _ k1 P1.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k [gz_self g]) _ (gzc_free_perm (gz_path_blk g) _ k1 P1) _).
  intros _ k2 P2.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k [gz_self g]) _ (gzc_close_perm fd _ k2 P2) _).
  intros r k3 P3.
  refine (gzc_bind00 _ _ _ (fun _ k => Permutation k []) _ (gzc_free_perm (gz_self g) [] k3 P3) _).
  intros _ k4 P4.
  apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia|]. cbv beta.
  split; [exact (Permutation_nil (Permutation_sym P4))| exact (HQ r)].
Qed.


Lemma gzclose_r_runL_q : inf_end_free_nowf_stmt -> forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_READ ->
  GzRunNoWf.gz_runL_nowf 0 0 G0 (fun hk => GzCloseM.gzclose_r_m hk g) (gz_blks g)
    (fun a kept => kept = [] /\ -2^31 <= a < 2^31).
Proof.
  intros IE g (ND & MW & S0 & EM) MR.
  assert (RH : GzReadM.gz_rhinv g).
  { destruct MW as [[_ R]|[MWw _]]; [exact R|]. rewrite MR in MWw. unfold GZ_READ, GZ_WRITE in MWw. discriminate. }
  pose proof (gzc_msg_part g EM) as EMsg.
  assert (HQ : forall r, -2^31 <= (if r =? 0 then (if gz_err g =? -5 then -5 else 0) else -1) < 2^31).
  { intros r. destruct (r =? 0); [destruct (gz_err g =? -5)|]; lia. }
  unfold GzCloseM.gzclose_r_m.
  destruct (Z.eqb_spec (gz_size g) 0) as [Z0|Z0].
  - destruct (S0 Z0) as [Hin Hout]. pose proof (GzReadM.gz_rhinv_nostrm g RH Z0) as Hs.
    replace (gz_size g =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0).
    refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g ++ [gz_path_blk g; gz_self g])) _ _ _).
    + apply gzc_ret_perm. unfold gz_blks. rewrite Hin, Hout, Hs, EMsg.
      exact (gzc_perm_order (gz_self g) (gz_path_blk g) [] [] (gzc_msgl g) []).
    + intros _ kept P. exact (gzc_tail_run_q g (gz_fd g) _ (fun a => -2^31 <= a < 2^31) kept HQ P).
  - destruct (GzReadM.gz_rhinv_bufs g RH Z0) as ((bi & ii & Hin) & (bo & oo & Hout) & (z & st & Hs)).
    replace (gz_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Z0).
    set (extra := [bo] ++ [bi] ++ gzc_msgl g ++ [gz_path_blk g; gz_self g]).
    assert (PO : Permutation (gz_strm_blks (gz_strm g) ++ extra) (gz_blks g)).
    { unfold gz_blks, extra. rewrite Hin, Hout, EMsg. apply Permutation_sym.
      exact (gzc_perm_order (gz_self g) (gz_path_blk g) [bi] [bo] (gzc_msgl g) (gz_strm_blks (gz_strm g))). }
    refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g ++ [gz_path_blk g; gz_self g])) _ _ _).
    + refine (gzc_bind00 _ _ _ (fun _ k => Permutation k extra) _ _ _).
      * apply (GzRunNoWf.gz_runL_perm_nowf 0 0 G0 _ (gz_strm_blks (gz_strm g) ++ extra) (gz_blks g)); [exact PO| |].
        { intros _ k k' Pk H. eapply perm_trans; [apply Permutation_sym; exact Pk | exact H]. }
        exact (IE g extra RH Z0).
      * intros _ k1 P1.
        refine (gzc_bind00 _ _ _ (fun _ k => Permutation k ([bi] ++ gzc_msgl g ++ [gz_path_blk g; gz_self g])) _ _ _).
        -- apply gzc_free_buf_perm. rewrite Hout. exact P1.
        -- intros _ k2 P2. apply gzc_free_buf_perm. rewrite Hin. exact P2.
    + intros _ kept P. exact (gzc_tail_run_q g (gz_fd g) _ (fun a => -2^31 <= a < 2^31) kept HQ P).
Qed.


Lemma gzc_wfrees_run_q : def_end_free_nowf_stmt -> forall g2 (f : Z -> Z) (Q : Z -> Prop) own, (forall r, Q (f r)) ->
  GzWriteRun.gz_wokw g2 -> Permutation (gz_blks g2) own ->
  GzRunNoWf.gz_runL_nowf 0 0 G0
    (fun hk => ZIface.sbind
       (if gz_size g2 =? 0 then ZIface.sret tt
        else ZIface.sbind
               (if gz_direct g2 =? 0
                then ZIface.sbind (GzCloseM.gzc_strm_end hk (gz_strm g2)) (fun _ => GzCloseM.gzc_free_buf hk (gz_out g2))
                else ZIface.sret tt)
               (fun _ => GzCloseM.gzc_free_buf hk (gz_in g2)))
       (fun _ =>
          ZIface.sbind (GzErrorS.gz_msg_free_h hk g2) (fun _ =>
          ZIface.sbind (ZHooksS.gh_free hk (gz_path_blk g2)) (fun _ =>
          ZIface.sbind (ZHooksS.gh_close hk (gz_fd g2)) (fun r =>
          ZIface.sbind (ZHooksS.gh_free hk (gz_self g2)) (fun _ => ZIface.sret (f r)))))))
    own (fun a kept => kept = [] /\ Q a).
Proof.
  intros DE g2 f Q own HQ Hw P0.
  destruct Hw as [Hwok Hwx]. pose proof Hwok as Hwok'.
  destruct Hwok' as (_ & _ & _ & Hd & _ & _ & _ & _ & H0 & H1).
  pose proof Hwx as [EM _]. pose proof (gzc_msg_part g2 EM) as EMsg.
  destruct (Z.eqb_spec (gz_size g2) 0) as [Z0|Z0].
  - destruct (H0 Z0) as (Hin & Hout & Hs & _).
    refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
    + apply gzc_ret_perm. eapply perm_trans; [apply Permutation_sym; exact P0|].
      unfold gz_blks. rewrite Hin, Hout, Hs, EMsg.
      exact (gzc_perm_order (gz_self g2) (gz_path_blk g2) [] [] (gzc_msgl g2) []).
    + intros _ kept P. exact (gzc_tail_run_q g2 (gz_fd g2) f Q kept HQ P).
  - destruct (H1 Z0) as (_ & (bi & ii & Hin & _) & _ & Hd1 & Hd0).
    destruct Hd as [D0|D1].
    + destruct (Hd0 D0) as (bo & oo & z & ds & q & Hout & _ & _ & Hs & _).
      replace (gz_direct g2 =? 0) with true by (symmetry; apply Z.eqb_eq; exact D0).
      set (extra := [bo] ++ [bi] ++ gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2]).
      assert (PO : Permutation (gz_strm_blks (gz_strm g2) ++ extra) own).
      { eapply perm_trans; [|exact P0]. unfold gz_blks, extra. rewrite Hin, Hout, EMsg. apply Permutation_sym.
        exact (gzc_perm_order (gz_self g2) (gz_path_blk g2) [bi] [bo] (gzc_msgl g2) (gz_strm_blks (gz_strm g2))). }
      refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
      * refine (gzc_bind00 _ _ _ (fun _ k => Permutation k ([bi] ++ gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
        -- refine (gzc_bind00 _ _ _ (fun _ k => Permutation k extra) _ _ _).
           ++ apply (GzRunNoWf.gz_runL_perm_nowf 0 0 G0 _ (gz_strm_blks (gz_strm g2) ++ extra) own); [exact PO| |].
              { intros _ k k' Pk H. eapply perm_trans; [apply Permutation_sym; exact Pk | exact H]. }
              exact (DE g2 extra (conj Hwok Hwx) Z0 D0).
           ++ intros _ k1 P1. apply gzc_free_buf_perm. rewrite Hout. exact P1.
        -- intros _ k2 P2. apply gzc_free_buf_perm. rewrite Hin. exact P2.
      * intros _ kept P. exact (gzc_tail_run_q g2 (gz_fd g2) f Q kept HQ P).
    + destruct (Hd1 D1) as (Hout & Hs).
      replace (gz_direct g2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      refine (gzc_bind00 _ _ _ (fun _ k => Permutation k (gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
      * refine (gzc_bind00 _ _ _ (fun _ k => Permutation k ([bi] ++ gzc_msgl g2 ++ [gz_path_blk g2; gz_self g2])) _ _ _).
        -- apply gzc_ret_perm. eapply perm_trans; [apply Permutation_sym; exact P0|].
           unfold gz_blks. rewrite Hin, Hout, Hs, EMsg.
           exact (gzc_perm_order (gz_self g2) (gz_path_blk g2) [bi] [] (gzc_msgl g2) []).
        -- intros _ k2 P2. apply gzc_free_buf_perm. rewrite Hin. exact P2.
      * intros _ kept P. exact (gzc_tail_run_q g2 (gz_fd g2) f Q kept HQ P).
Qed.


Lemma gzclose_w_runL_q :
  def_end_free_nowf_stmt -> GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf ->
  GzRunNoWf.gz_zero_run_fine_stmt_nowf ->
  forall g, GzCloseRunS.gzclose_ok g -> gz_mode g = GZ_WRITE ->
  GzRunNoWf.gz_runL_nowf GzCloseM.GZCLOSE_TICKS_S 16 G0 (fun hk => GzCloseM.gzclose_w_m hk g) (gz_blks g)
    (fun a kept => kept = [] /\ (gz_s32 (gz_err g) -> gz_s32 a)).
Proof.
  intros DE CL CB ZF g (ND & MW & S0 & EM) MWr.
  assert (Hw : GzWriteRun.gz_wokw g).
  { destruct MW as [[MR _]|[_ W]]; [|exact W]. rewrite MWr in MR. unfold GZ_READ, GZ_WRITE in MR. discriminate. }
  pose proof Hw as [Hwok _]. pose proof Hwok as (_ & _ & _ & _ & Hsk & _).
  unfold GzCloseM.gzclose_w_m, GzCloseM.GZCLOSE_TICKS_S.
  destruct (Z.eqb_spec (gz_skip g) 0) as [K0|K0].
  -
    refine (GzRunNoWf.gz_runL_weaken_nowf (0 + (8 + 0)) (0 + (8 + 0)) 15 16 G0 _ _ _ _ ltac:(lia) ltac:(lia)
              (fun _ _ H => H) _).
    refine (GzRunNoWf.gz_runL_bind_nowf 0 0 (8 + 0) (8 + 0) G0 _ _ _ (fun a k => a = (0, g) /\ k = gz_blks g) _
              ltac:(lia) _ _).
    + apply GzRunNoWf.gz_runL_ret_nowf; [lia | lia | split; reflexivity].
    + intros a kept [Ea Ek]. subst a kept. cbn beta iota.
      refine (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0 G0 _ _ _ (GzWriteRun.wrel g) _ ltac:(lia) (CL g 4 Hw ltac:(lia)) _).
      intros [c g2] kept (W2 & P2 & _ & S2). cbn [snd] in S2.
      refine (gzc_wfrees_run_q DE g2 _ (fun a => gz_s32 (gz_err g) -> gz_s32 a) kept _ W2 P2).
      intros r S. cbv beta zeta. specialize (S2 S).
      destruct (r =? -1); [unfold gz_s32; lia|]. destruct (c =? -1); [exact S2| unfold gz_s32; lia].
  -
    assert (SK : 0 < gz_skip g) by lia.
    refine (GzRunNoWf.gz_runL_weaken_nowf 15 (8 + 8) 15 16 G0 _ _ _ _ ltac:(lia) ltac:(lia) (fun _ _ H => H) _).
    refine (GzRunNoWf.gz_runLd_bind_nowf (fun a : Z * gzst => if gz_size (snd a) =? 0 then 7 else 8)
              (fun a : Z * gzst => if gz_size (snd a) =? 0 then 8 else 1) 8 8 15 G0 _ _ _
              (fun a k => GzWriteRun.wrel g a k /\ (gz_s32 (gz_err g) -> gz_s32 (fst a))) _
              ltac:(lia) _ _ _).
    + intros a. destruct (gz_size (snd a) =? 0); lia.
    + refine (gzc_runLd_map (fun r : Z * gzst => if gz_size (snd r) =? 0 then 7 else 8) _ 8 _ _ _ (GzWriteRun.wrel g) _
                _ _ (ZF g Hw SK)).
      * intros [x g1]. cbn [snd]. lia.
      * intros [x g1] k (W & P & Sf & S1). cbn [fst snd] in S1 |- *.
        split; [split; [exact W|]; split; [exact P | split; [exact Sf| exact S1]]|].
        intros S. destruct (x =? -1); [exact (S1 S)| unfold gz_s32; lia].
    + intros [ret0 g1] kept ((W1 & P1 & _ & S1) & R0). cbn [fst snd] in W1, P1, S1, R0 |- *. cbn beta iota.
      assert (HQ : forall c g2, (gz_s32 (gz_err g1) -> gz_s32 (gz_err g2)) ->
                   forall r, gz_s32 (gz_err g) -> gz_s32 (if r =? -1 then -1 else if c =? -1 then gz_err g2 else ret0)).
      { intros c g2 S2 r S. destruct (r =? -1); [unfold gz_s32; lia|].
        destruct (c =? -1); [exact (S2 (S1 S))| exact (R0 S)]. }
      destruct (Z.eqb_spec (gz_size g1) 0) as [Z1|Z1].
      * refine (GzRunNoWf.gz_runL_bind_nowf 8 8 0 0 G0 _ _ _ (GzWriteRun.wrel g1) _ ltac:(lia) _ _).
        -- apply (GzRunNoWf.gz_runL_perm_nowf 8 8 G0 _ (gz_blks g1) kept);
             [exact P1 | intros a k k' Pk H; exact (gzc_wrel_perm g1 a k k' Pk H) | exact (CL g1 4 W1 ltac:(lia))].
        -- intros [c g2] k2 (W2 & P2 & _ & S2). cbn [snd] in S2.
           exact (gzc_wfrees_run_q DE g2 _ (fun a => gz_s32 (gz_err g) -> gz_s32 a) k2 (HQ c g2 S2) W2 P2).
      * refine (GzRunNoWf.gz_runL_weaken_nowf (1 + 0) (1 + 0) 1 8 G0 _ _ _ _ ltac:(lia) ltac:(lia) (fun _ _ H => H) _).
        refine (GzRunNoWf.gz_runL_bind_nowf 1 1 0 0 G0 _ _ _ (GzWriteRun.wrel g1) _ ltac:(lia) _ _).
        -- apply (GzRunNoWf.gz_runL_perm_nowf 1 1 G0 _ (gz_blks g1) kept);
             [exact P1 | intros a k k' Pk H; exact (gzc_wrel_perm g1 a k k' Pk H) | exact (CB g1 4 W1 ltac:(lia) Z1)].
        -- intros [c g2] k2 (W2 & P2 & _ & S2). cbn [snd] in S2.
           exact (gzc_wfrees_run_q DE g2 _ (fun a => gz_s32 (gz_err g) -> gz_s32 a) k2 (HQ c g2 S2) W2 P2).
Qed.


Definition gzclose_run_nowf_s32_stmt : Prop :=
  forall g, GzCloseRunS.gzclose_ok g ->
    GzRunNoWf.gz_runS_nowf GzCloseM.GZCLOSE_TICKS_S 16 ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g) (gz_blks g)
      (fun a kept => kept = [] /\ (gz_s32 (gz_err g) -> -2^31 <= a < 2^31)).

Lemma gzclose_run_nowf_s32 : GzRunNoWf.gz_comp_run_L_stmt_nowf -> GzRunNoWf.gz_comp_run_bufs_stmt_nowf ->
  GzRunNoWf.gz_zero_run_fine_stmt_nowf -> gzclose_run_nowf_s32_stmt.
Proof.
  intros CL CB ZF g OK. pose proof OK as (ND & MW & S0 & EM).
  apply GzRunNoWf.gz_runS_of_runL_nowf. unfold GzCloseM.gzclose_m.
  destruct MW as [[MR RH]|[MWr Hw]].
  - rewrite MR, Z.eqb_refl.
    refine (GzRunNoWf.gz_runL_weaken_nowf 0 0 GzCloseM.GZCLOSE_TICKS_S 16 G0 _ _ _ _
              ltac:(unfold GzCloseM.GZCLOSE_TICKS_S; lia) ltac:(lia) _ (gzclose_r_runL_q inf_end_free g OK MR)).
    intros a k [Hk Ha]. split; [exact Hk| intros _; exact Ha].
  - rewrite MWr. replace (GZ_WRITE =? GZ_READ) with false by reflexivity. rewrite Z.eqb_refl.
    refine (GzRunNoWf.gz_runL_weaken_nowf GzCloseM.GZCLOSE_TICKS_S 16 GzCloseM.GZCLOSE_TICKS_S 16 G0 _ _ _ _
              ltac:(lia) ltac:(lia) _ (gzclose_w_runL_q def_end_free CL CB ZF g OK MWr)).
    intros a k [Hk Ha]. split; [exact Hk| intros S; exact (Ha S)].
Qed.
