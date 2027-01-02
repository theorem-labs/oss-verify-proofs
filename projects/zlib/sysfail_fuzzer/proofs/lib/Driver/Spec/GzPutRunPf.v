(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzPut_m GzPutRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

 
Lemma msg_req_ok : forall g s b, GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 ->
  ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
Proof.
  intros g s b HP HS. unfold ZLiftFacts.req_okT, gz_msg_size, ArmSpec.LIBREQ_MAX.
  unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP. lia.
Qed.

 
Lemma gz_error_totL : forall garb g err msg,
  (forall s, msg = Some s -> forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
  GzRunFacts.gz_totL garb (fun hk => GzErrorS.gz_error_h hk g err msg)
    (fun g1 => exists alloc, g1 = gz_error_m g err msg alloc).
Proof.
  intros garb g err msg RQ. unfold GzErrorS.gz_error_h.
  apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed.
    destruct (gz_msg g) as [|b s]; cbv beta iota; [apply GzRunFacts.gz_totL_ret; exact I |].
    destruct (gz_err g =? Z_MEM_ERROR); [apply GzRunFacts.gz_totL_ret; exact I |].
    apply GzRunFacts.gz_totL_free. exact I.
  - intros [] _. destruct msg as [s|].
    + destruct (err =? Z_MEM_ERROR) eqn:EE.
      * apply GzRunFacts.gz_totL_ret. exists None. cbn [gz_error_m]. rewrite EE. reflexivity.
      * apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
        -- apply GzRunFacts.gz_totL_malloc; [exact (RQ s eq_refl) | exact I | intros t; exact I].
        -- intros r _. apply GzRunFacts.gz_totL_ret. cbn [option_map].
           destruct r as [[b f]|]; [exists (Some b); reflexivity | exists None; reflexivity].
    + apply GzRunFacts.gz_totL_ret. exists None. reflexivity.
Qed.

Lemma errm_path : forall g err msg alloc, gz_path (gz_error_m g err msg alloc) = gz_path g.
Proof.
  intros g err msg alloc. destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & -> & _ & _). reflexivity.
Qed.

   
  Lemma err0_err : forall g, gz_err (gz_error_m g Z_OK None None) = Z_OK.
  Proof. intros g. reflexivity. Qed.

  Lemma err0_path : forall g, gz_path (gz_error_m g Z_OK None None) = gz_path g.
  Proof. intros g. reflexivity. Qed.

  Lemma err0_self : forall g, gz_self (gz_error_m g Z_OK None None) = gz_self g.
  Proof. intros g. reflexivity. Qed.

  Lemma errm_self : forall g err msg alloc, gz_self (gz_error_m g err msg alloc) = gz_self g.
  Proof.
    intros g err msg alloc. destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & m & -> & _ & _). reflexivity.
  Qed.

   
  Lemma err0_s32 : forall g, gz_s32 (gz_err (gz_error_m g Z_OK None None)).
  Proof. intros g. rewrite err0_err. unfold gz_s32. try unfold Z_OK. lia. Qed.

   
  Lemma errm_s32 : forall g err msg alloc, gz_s32 err -> gz_s32 (gz_err (gz_error_m g err msg alloc)).
  Proof.
    intros g err msg alloc H. unfold gz_error_m.
    destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR); [| destruct alloc]|]; cbn; try exact H.
    unfold gz_s32. try unfold Z_MEM_ERROR. lia.
  Qed.

 
Lemma errm_pos : forall g err msg alloc,
  gz_pos (gz_error_m g err msg alloc) = gz_pos g /\ gz_skip (gz_error_m g err msg alloc) = gz_skip g
  /\ gz_have (gz_error_m g err msg alloc) = gz_have g.
Proof.
  intros g err msg alloc. unfold gz_error_m.
  destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR); [| destruct alloc] |];
    (split; [reflexivity | split; reflexivity]).
Qed.

Lemma errm_pb : forall g err msg alloc, gz_posbound g -> gz_posbound (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc H. destruct (errm_pos g err msg alloc) as (E1 & E2 & E3).
  unfold gz_posbound in *. rewrite E1, E2, E3. exact H.
Qed.

Lemma errm_sum : forall g err msg alloc, GzBoundS.gz_sum (gz_error_m g err msg alloc) = GzBoundS.gz_sum g.
Proof.
  intros g err msg alloc. destruct (errm_pos g err msg alloc) as (E1 & E2 & E3).
  unfold GzBoundS.gz_sum. rewrite E1, E2, E3. reflexivity.
Qed.

 
Definition wpb (g : gzst) (len : Z) (r : Z * gzst) : Prop :=
  (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX -> gz_posbound (snd r))
  /\ (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g + len).

Definition zpb (g : gzst) (r : Z * gzst) : Prop :=
  (gz_posbound g -> gz_u32 (gz_have g) -> gz_posbound (snd r))
  /\ (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g)
  /\ gz_have (snd r) = gz_have g.

Section PutRunPf.
  Hypothesis HZERO : GzWriteRun.gz_zero_run_fine_pb_stmt.
  Hypothesis HWRITE : GzWriteRun.gz_write_run_pb_stmt.
  Hypothesis HLFR : GzWriteRun.gz_write_lfr_stmt.
  Hypothesis HZTOT : GzWriteRun.gz_zero_tot_stmt.
  Hypothesis HWTOT : GzWriteRun.gz_write_tot_stmt.

   
  Lemma zero_runL : forall g, GzWriteRun.gz_wokw g -> 0 < gz_skip g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
      (gz_blks g) (fun r kept => GzWriteRun.wrel g r kept /\ zpb g r).
  Proof using HZERO.
    intros g W S.
    apply (GzRunFacts.gz_runL_of_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8)).
    - intros r. destruct (gz_size (snd r) =? 0); lia.
    - exact (HZERO g W S).
  Qed.

   
  Lemma write_runL : forall g a src len, GzWriteRun.gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => GzWriteRun.wrel g r kept /\ 0 <= fst r <= len /\ wpb g len r).
  Proof using HWRITE HLFR.
    intros g a src len W L Z B. apply GzRunFacts.gz_runL_of_runS_lfr.
    - exact (HWRITE g a src len W L Z B).
    - destruct (HLFR ZHooksD.G0 g 0 a src len) as (_ & _ & _ & H & _). exact H.
  Qed.

   
  Lemma wrel_perm : forall g r k k', Permutation k k' -> GzWriteRun.wrel g r k -> GzWriteRun.wrel g r k'.
  Proof using.
    intros g r k k' P (W & Q & S & E). split; [exact W|]. split; [eapply perm_trans; [exact Q | exact P] | exact (conj S E)].
  Qed.

   
  Lemma refuse_runL : forall g kept1 r msg,
    GzWriteRun.gz_wokw g -> Permutation (gz_blks (gz_error_m g Z_OK None None)) kept1 -> Z.of_nat (length msg) <= 40 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk (gz_error_m g Z_OK None None) ZW_STREAM_ERROR (Some msg))
                   (fun g2 => ZIface.sret (r, g2))) kept1
      (fun rr kept => GzWriteRun.wrel g rr kept /\ fst rr = r /\ (gz_posbound g -> gz_posbound (snd rr))).
  Proof using.
    intros g kept1 r msg W P1 ML.
    pose proof W as (_ & _ & _ & HC).
    eapply (GzRunFacts.gz_runL_weaken (1 + 0) (1 + 0) 8 8); [lia | lia | intros rr k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 1 1 0 0); [lia | |].
    { apply GzErrorRun.gz_error_runL.
      - intros E. rewrite err0_err in E. discriminate E.
      - exact P1.
      - intros s Hs b. injection Hs as <-. apply msg_req_ok; [| exact ML].
        unfold GzPathS.gz_path_ok in *. rewrite err0_path. exact HC. }
    intros g2 kept2 (P2 & (alloc & E2)). subst g2.
    apply GzRunFacts.gz_runL_ret; [lia | lia |].
    split; [| split; [reflexivity | cbn [snd]; intros PB; apply errm_pb, errm_pb; exact PB]].
    unfold GzWriteRun.wrel. cbn [fst snd].
    split; [apply GzErrorRun.gz_error_m_wokw, GzErrorRun.gz_error_m_wokw; exact W |].
    split; [exact P2 |]. split; [rewrite errm_self; apply err0_self |].
    intros _. apply errm_s32. unfold gz_s32. try unfold ZW_STREAM_ERROR. lia.
  Qed.

   
  Lemma err0_totL : forall g, GzWriteRun.gz_wokw g ->
    GzRunFacts.gz_totL ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g Z_OK None)
      (fun g1 => GzWriteRun.gz_wokw g1 /\ gz_path g1 = gz_path g /\ gz_skip g1 = gz_skip g).
  Proof using.
    intros g W. eapply GzRunFacts.gz_totL_weaken; [| apply gz_error_totL; intros s E; discriminate E].
    intros g1 (alloc & ->). split; [apply GzErrorRun.gz_error_m_wokw; exact W |].
    split; [apply errm_path |].
    destruct (GzErrorRun.gz_error_m_errmsg g Z_OK None alloc) as (e & m & -> & _ & _). reflexivity.
  Qed.

   
  Lemma refuse_totL : forall g r msg, GzWriteRun.gz_wokw g -> Z.of_nat (length msg) <= 40 ->
    GzRunFacts.gz_totL ZHooksD.G0
      (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZW_STREAM_ERROR (Some msg))
                   (fun g2 : gzst => ZIface.sret ((r, g2) : Z * gzst)))
      (fun _ : Z * gzst => True).
  Proof using.
    intros g r msg W ML. pose proof W as (_ & _ & _ & HC).
    apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    - eapply GzRunFacts.gz_totL_weaken; [intros a _; exact I |].
      apply gz_error_totL. intros s E b. injection E as <-. apply msg_req_ok; [exact HC | exact ML].
    - intros g2 _. apply GzRunFacts.gz_totL_ret. exact I.
  Qed.

  Theorem gzfwrite_run : GzPutRun.gzfwrite_run_stmt.
  Proof using HWRITE HLFR.
    intros g a src size nitems Hw SR NR LC LS. apply GzRunFacts.gz_runS_of_runL.
    unfold GzPut_m.gzfwrite_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
    2:{ apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros HM; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj (Hw HM) (conj (Permutation_refl _) (conj eq_refl (fun E => E)))) |].
        split; [intros _; exact (conj eq_refl (Permutation_refl _)) |].
        split; [cbn [fst]; lia | cbn [snd]; intros PB _ _; exact PB]. }
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    pose proof W as (_ & HA & _).
    eapply (GzRunFacts.gz_runL_weaken (0 + 8) (0 + 8) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 0 0 8 8); [lia | |].
    { apply GzErrorRun.gz_error_none_runL; [exact HA | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (errm_pos g Z_OK None None) as (Q1 & Q2 & Q3).
    destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)) eqn:OV.
    -  
      eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia | lia | | exact (refuse_runL g kept1 0 GzPut_m.MSG_SIZET W P1 ltac:(unfold GzPut_m.MSG_SIZET; cbn; lia))].
      intros rr k (WR & FR & PBR). split; [intros _; exact WR |]. split; [intros HN; contradiction |].
      split; [rewrite FR; lia | intros PB _ _; exact (PBR PB)].
    - cbv beta iota zeta.
      destruct (size * nitems =? 0) eqn:LZ.
      + apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W1 (conj P1 (conj (err0_self g) (fun _ => err0_s32 g)))) |].
        split; [intros HN; contradiction |].
        split; [cbn [fst]; lia | cbn [snd]; intros PB _ _; exact (errm_pb g Z_OK None None PB)].
      + apply Z.eqb_neq in LZ.
        assert (SZ : size <> 0) by (intros E; apply LZ; rewrite E; reflexivity).
        assert (LN : 0 < size * nitems < 2^31).
        { apply andb_false_iff in OV. unfold GzPut_m.SIZE_T_MOD in OV.
          destruct OV as [OV | OV]; [rewrite negb_false_iff, Z.eqb_eq in OV; contradiction |].
          apply Z.leb_gt in OV. nia. }
        destruct (LS LN) as (LZS & BS).
        pose proof (GzRunFacts.gz_runL_perm 8 8 ZHooksD.G0 _ _ kept1
                      (fun r kept => GzWriteRun.wrel (gz_error_m g Z_OK None None) r kept /\ 0 <= fst r <= size * nitems
                                     /\ wpb (gz_error_m g Z_OK None None) (size * nitems) r) P1
                      (fun r k k' PK H => conj (wrel_perm _ r k k' PK (proj1 H)) (proj2 H))
                      (write_runL _ a src (size * nitems) W1 LN LZS BS)) as HW3.
        eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia | exact HW3 |].
        intros [put g3] kept3 ((W3 & P3 & S3 & E3) & PR & PB3). cbv beta iota.
        apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj W3 (conj P3 (conj (eq_trans S3 (err0_self g)) (fun _ => E3 (err0_s32 g))))) |].
        split; [intros HN; contradiction |].
        split; [cbn [fst] in PR |- *; split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia] |].
        cbn [snd]. intros PB U SB. apply (proj1 PB3).
        * exact (errm_pb g Z_OK None None PB).
        * rewrite Q3. exact U.
        * rewrite Q1, Q2, Q3. unfold GzPutRun.gzfwrite_inc in SB. rewrite OV in SB. exact SB.
  Qed.

  Theorem gzputc_run : GzPutRun.gzputc_run_stmt.
  Proof using HZERO HWRITE HLFR.
    intros g a c Hw. apply GzRunFacts.gz_runS_of_runL.
    unfold GzPut_m.gzputc_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
    2:{  
      apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [intros HM; unfold GzWriteRun.wrel; cbn [fst snd];
              exact (conj (Hw HM) (conj (Permutation_refl _) (conj eq_refl (fun E => E)))) |].
      split; [intros _; exact (conj eq_refl (Permutation_refl _)) |].
      split; [left; reflexivity | cbn [snd]; intros PB _ _; exact PB]. }
     
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    pose proof W as (W0 & HA & _).
    pose proof W0 as (_ & _ & _ & _ & SK0 & _).
    eapply (GzRunFacts.gz_runL_weaken (0 + (8 + (8 + 0))) (0 + (8 + (8 + 0))) 16 16); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 0 0 (8 + (8 + 0)) (8 + (8 + 0))); [lia | |].
    { apply GzErrorRun.gz_error_none_runL; [exact HA | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (errm_pos g Z_OK None None) as (Q1 & Q2 & Q3).
    change (gz_skip (gz_error_m g Z_OK None None)) with (gz_skip g).
     
    eapply (GzRunFacts.gz_runL_bind 8 8 (8 + 0) (8 + 0)) with
      (R1 := fun (rg : Z * gzst) (k : list N) =>
               Permutation (gz_blks (snd rg)) k /\ GzWriteRun.gz_wokw (snd rg) /\ gz_self (snd rg) = gz_self g
               /\ gz_s32 (gz_err (snd rg))
               /\ (gz_posbound g -> gz_u32 (gz_have g) ->
                     gz_posbound (snd rg) /\ GzBoundS.gz_sum (snd rg) <= GzBoundS.gz_sum g
                     /\ gz_have (snd rg) = gz_have g));
      [lia | |].
    { destruct (gz_skip g =? 0) eqn:SK.
      - apply GzRunFacts.gz_runL_ret; [lia | lia |]. cbn [fst snd].
        refine (conj P1 (conj W1 (conj eq_refl (conj (err0_s32 g) _)))).
        intros PB _. split; [exact (errm_pb g Z_OK None None PB) |].
        split; [rewrite errm_sum; lia | exact Q3].
      - apply Z.eqb_neq in SK.
        assert (S1 : 0 < gz_skip (gz_error_m g Z_OK None None)) by (change (gz_skip (gz_error_m g Z_OK None None)) with (gz_skip g); lia).
        pose proof (GzRunFacts.gz_runL_perm 8 8 ZHooksD.G0 _ _ kept1
                      (fun r kept => GzWriteRun.wrel (gz_error_m g Z_OK None None) r kept
                                     /\ zpb (gz_error_m g Z_OK None None) r) P1
                      (fun r k k' PK H => conj (wrel_perm _ r k k' PK (proj1 H)) (proj2 H)) (zero_runL _ W1 S1)) as HZ1.
        refine (GzRunFacts.gz_runL_weaken 8 8 8 8 _ _ _ _ _ ltac:(lia) ltac:(lia) _ HZ1).
        intros r k ((Wr & Pr & Sr & Er) & PBr & SMr & HVr).
        refine (conj Pr (conj Wr (conj Sr (conj (Er (err0_s32 g)) _)))).
        intros PB U.
        assert (PB1 : gz_posbound (gz_error_m g Z_OK None None)) by exact (errm_pb g Z_OK None None PB).
        assert (U1 : gz_u32 (gz_have (gz_error_m g Z_OK None None))) by (rewrite Q3; exact U).
        split; [exact (PBr PB1 U1) |].
        split; [rewrite <- (errm_sum g Z_OK None None); exact (SMr PB1 U1) |].
        rewrite HVr. exact Q3. }
    intros [z g2] kept2 (P2 & W2 & S2 & E2 & PZ2). cbv beta iota.
    destruct (z =? -1).
    { apply GzRunFacts.gz_runL_ret; [lia | lia |].
      split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W2 (conj P2 (conj S2 (fun _ => E2)))) |].
      split; [intros HN; contradiction |].
      split; [left; reflexivity | cbn [snd]; intros PB U _; exact (proj1 (PZ2 PB U))]. }
    assert (ZL : 1 <= zlen [c mod 256]) by (change (zlen [c mod 256]) with 1; lia).
    assert (BL : byte_list [c mod 256]).
    { unfold byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
    pose proof (GzRunFacts.gz_runL_perm 8 8 ZHooksD.G0 _ _ kept2
                  (fun r kept => GzWriteRun.wrel g2 r kept /\ 0 <= fst r <= 1 /\ wpb g2 1 r) P2
                  (fun r k k' PK H => conj (wrel_perm _ r k k' PK (proj1 H)) (proj2 H))
                  (write_runL g2 a [c mod 256] 1 W2 ltac:(lia) ZL BL)) as HW3.
    eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia | exact HW3 |].
    intros [put g3] kept3 ((W3 & P3 & S3 & E3) & PR & PB3). cbv beta iota.
    apply GzRunFacts.gz_runL_ret; [lia | lia |].
    split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W3 (conj P3 (conj (eq_trans S3 S2) (fun _ => E3 E2)))) |].
    split; [intros HN; contradiction |].
    split; [cbn [fst]; destruct (put =? 1); [right; apply Z.mod_pos_bound; lia | left; reflexivity] |].
    cbn [snd]. intros PB U SB.
    destruct (PZ2 PB U) as (PBg2 & SMg2 & HVg2). cbn [snd] in PBg2, SMg2, HVg2.
    apply (proj1 PB3).
    - exact PBg2.
    - rewrite HVg2. exact U.
    - unfold GzBoundS.gz_sum in SMg2. lia.
  Qed.

  Theorem gzputs_run : GzPutRun.gzputs_run_stmt.
  Proof using HWRITE HLFR.
    intros g a str Hw BL. apply GzRunFacts.gz_runS_of_runL.
    unfold GzPut_m.gzputs_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb].
    2:{ apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros HM; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj (Hw HM) (conj (Permutation_refl _) (conj eq_refl (fun E => E)))) |].
        split; [intros _; exact (conj eq_refl (Permutation_refl _)) |].
        split; [left; reflexivity | cbn [snd]; intros PB _ _; exact PB]. }
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    pose proof W as (_ & HA & _).
    eapply (GzRunFacts.gz_runL_weaken (0 + 8) (0 + 8) 8 8); [lia | lia | intros r k H; exact H |].
    eapply (GzRunFacts.gz_runL_bind 0 0 8 8); [lia | |].
    { apply GzErrorRun.gz_error_none_runL; [exact HA | apply Permutation_refl]. }
    intros g1 kept1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    destruct (errm_pos g Z_OK None None) as (Q1 & Q2 & Q3).
    cbv beta zeta.
    destruct (2147483648 <=? zlen str) eqn:LB.
    -  
      eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia | lia | | exact (refuse_runL g kept1 (-1) GzPut_m.MSG_STRINT W P1 ltac:(unfold GzPut_m.MSG_STRINT; cbn; lia))].
      intros rr k (WR & FR & PBR). split; [intros _; exact WR |]. split; [intros HN; contradiction |].
      split; [left; exact FR | intros PB _ _; exact (PBR PB)].
    - apply Z.leb_gt in LB.
      assert (L0 : 0 <= zlen str) by (unfold zlen; lia).
      destruct (Z.eq_dec (zlen str) 0) as [LZ | LZ].
      +  
        rewrite LZ. unfold gz_write_m. cbn [Z.eqb].
        eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunFacts.gz_runL_bind 0 0 0 0)
          with (R1 := fun (rg : Z * gzst) (k : list N) => rg = (0, gz_error_m g Z_OK None None) /\ k = kept1);
          [lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
        intros rg k (-> & ->). cbv beta iota.
        apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd]; exact (conj W1 (conj P1 (conj (err0_self g) (fun _ => err0_s32 g)))) |].
        split; [intros HN; contradiction |].
        split; [right; cbn [fst snd negb andb Z.eqb]; lia | cbn [snd]; intros PB _ _; exact (errm_pb g Z_OK None None PB)].
      + assert (LN : 0 < zlen str < 2^31) by lia.
        pose proof (GzRunFacts.gz_runL_perm 8 8 ZHooksD.G0 _ _ kept1
                      (fun r kept => GzWriteRun.wrel (gz_error_m g Z_OK None None) r kept /\ 0 <= fst r <= zlen str
                                     /\ wpb (gz_error_m g Z_OK None None) (zlen str) r) P1
                      (fun r k k' PK H => conj (wrel_perm _ r k k' PK (proj1 H)) (proj2 H))
                      (write_runL _ a str (zlen str) W1 LN (Z.le_refl _) BL)) as HW3.
        eapply (GzRunFacts.gz_runL_weaken (8 + 0) (8 + 0) 8 8); [lia | lia | intros r k H; exact H |].
        eapply (GzRunFacts.gz_runL_bind 8 8 0 0); [lia | exact HW3 |].
        intros [put g3] kept3 ((W3 & P3 & S3 & E3) & PR & PB3). cbv beta iota.
        apply GzRunFacts.gz_runL_ret; [lia | lia |].
        split; [intros _; unfold GzWriteRun.wrel; cbn [fst snd];
                exact (conj W3 (conj P3 (conj (eq_trans S3 (err0_self g)) (fun _ => E3 (err0_s32 g))))) |].
        split; [intros HN; contradiction |].
        split; [cbn [fst] in PR |- *; destruct (negb (zlen str =? 0) && (put =? 0)); [left; reflexivity | right; lia] |].
        cbn [snd]. intros PB U SB. apply (proj1 PB3).
        * exact (errm_pb g Z_OK None None PB).
        * rewrite Q3. exact U.
        * rewrite Q1, Q2, Q3. exact SB.
  Qed.

  Theorem gzfwrite_total : GzPutRun.gzfwrite_total_stmt.
  Proof using HWTOT.
    intros g a src size nitems Hw SR NR LC LS. apply GzRunFacts.gz_totalS_of_totL with (R := fun _ => True).
    unfold GzPut_m.gzfwrite_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb]; [| apply GzRunFacts.gz_totL_ret; exact I].
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    apply GzRunFacts.gz_totL_bind with (R1 := fun g1 => GzWriteRun.gz_wokw g1 /\ gz_path g1 = gz_path g /\ gz_skip g1 = gz_skip g);
      [exact (err0_totL g W) |].
    intros g1 (W1 & _ & _).
    destruct (negb (size =? 0) && (GzPut_m.SIZE_T_MOD <=? size * nitems)) eqn:OV.
    - exact (refuse_totL g1 0 GzPut_m.MSG_SIZET W1 ltac:(unfold GzPut_m.MSG_SIZET; cbn; lia)).
    - cbv beta iota zeta.
      destruct (size * nitems =? 0) eqn:LZ; [apply GzRunFacts.gz_totL_ret; exact I |].
      apply Z.eqb_neq in LZ.
      assert (SZ : size <> 0) by (intros E; apply LZ; rewrite E; reflexivity).
      assert (LN : 0 < size * nitems < 2^31).
      { apply andb_false_iff in OV. unfold GzPut_m.SIZE_T_MOD in OV.
        destruct OV as [OV | OV]; [rewrite negb_false_iff, Z.eqb_eq in OV; contradiction |].
        apply Z.leb_gt in OV. nia. }
      destruct (LS LN) as (LZS & BS).
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
      + eapply GzRunFacts.gz_totL_weaken; [intros r _; exact I |].
        exact (HWTOT g1 a src (size * nitems) W1 ltac:(lia) LZS BS).
      + intros [put g3] _. cbv beta iota. apply GzRunFacts.gz_totL_ret. exact I.
  Qed.

  Theorem gzputc_total : GzPutRun.gzputc_total_stmt.
  Proof using HZTOT HWTOT.
    intros g a c Hw. apply GzRunFacts.gz_totalS_of_totL with (R := fun _ => True).
    unfold GzPut_m.gzputc_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb]; [| apply GzRunFacts.gz_totL_ret; exact I].
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    apply GzRunFacts.gz_totL_bind with (R1 := fun g1 => GzWriteRun.gz_wokw g1 /\ gz_path g1 = gz_path g /\ gz_skip g1 = gz_skip g);
      [exact (err0_totL g W) |].
    intros g1 (W1 & _ & SK1).
    apply GzRunFacts.gz_totL_bind with (R1 := fun rg : Z * gzst => GzWriteRun.gz_wokw (snd rg)).
    { destruct (gz_skip g1 =? 0) eqn:SK; [apply GzRunFacts.gz_totL_ret; exact W1 |].
      apply Z.eqb_neq in SK.
      pose proof W1 as ((_ & _ & _ & _ & SKN & _) & _).
      eapply GzRunFacts.gz_totL_weaken; [| exact (HZTOT g1 W1 ltac:(lia))].
      intros r (Wr & _). exact Wr. }
    intros [z g2] W2. cbv beta iota. cbn [snd] in W2.
    destruct (z =? -1); [apply GzRunFacts.gz_totL_ret; exact I |].
    assert (BL : byte_list [c mod 256]).
    { unfold byte_list. constructor; [pose proof (Z.mod_pos_bound c 256 ltac:(lia)); lia | constructor]. }
    apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
    - eapply GzRunFacts.gz_totL_weaken; [intros r _; exact I |].
      exact (HWTOT g2 a [c mod 256] 1 W2 ltac:(lia) ltac:(change (zlen [c mod 256]) with 1; lia) BL).
    - intros [put g3] _. cbv beta iota. apply GzRunFacts.gz_totL_ret. exact I.
  Qed.

  Theorem gzputs_total : GzPutRun.gzputs_total_stmt.
  Proof using HWTOT.
    intros g a str Hw BL. apply GzRunFacts.gz_totalS_of_totL with (R := fun _ => True).
    unfold GzPut_m.gzputs_m.
    destruct (GzPut_m.gz_guard_w g) eqn:GW; cbn [negb]; [| apply GzRunFacts.gz_totL_ret; exact I].
    assert (HM : gz_mode g = GZ_WRITE).
    { unfold GzPut_m.gz_guard_w in GW. apply andb_prop in GW. destruct GW as [GW _]. apply Z.eqb_eq in GW. exact GW. }
    pose proof (Hw HM) as W.
    apply GzRunFacts.gz_totL_bind with (R1 := fun g1 => GzWriteRun.gz_wokw g1 /\ gz_path g1 = gz_path g /\ gz_skip g1 = gz_skip g);
      [exact (err0_totL g W) |].
    intros g1 (W1 & _ & _). cbv beta zeta.
    destruct (2147483648 <=? zlen str) eqn:LB.
    - exact (refuse_totL g1 (-1) GzPut_m.MSG_STRINT W1 ltac:(unfold GzPut_m.MSG_STRINT; cbn; lia)).
    - apply Z.leb_gt in LB. assert (L0 : 0 <= zlen str) by (unfold zlen; lia).
      apply GzRunFacts.gz_totL_bind with (R1 := fun _ => True).
      + eapply GzRunFacts.gz_totL_weaken; [intros r _; exact I |].
        exact (HWTOT g1 a str (zlen str) W1 ltac:(lia) (Z.le_refl _) BL).
      + intros [put g3] _. cbv beta iota. apply GzRunFacts.gz_totL_ret. exact I.
  Qed.

End PutRunPf.
