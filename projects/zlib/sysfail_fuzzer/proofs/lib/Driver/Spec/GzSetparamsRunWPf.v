(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader Deflate DeflateGz DeflateState DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZDefKeepG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunFacts GzWriteRun GzWriteRunPf GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzSetparamsM GzSetparamsRun GzDinvFacts GzDinvDef GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsRunW GzSizeInv.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Lemma gz_runL_conj_w : forall {A} n j garb (m : GH -> SMG A) own R1 R2,
  GzRunFacts.gz_runL n j garb m own R1 -> GzRunFacts.gz_runL n j garb m own R2 ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R1 a k /\ R2 a k).
Proof.
  intros A n j garb m own R1 R2 H1 H2 gh SW.
  destruct (H1 gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & Pk & SW' & HR1).
  destruct (H2 gh SW) as (a2 & gh2 & es2 & E2 & L2 & _ & _ & _ & _ & _ & _ & _ & _ & HR2).
  rewrite E in E2. injection E2 as EA EG. subst a2 gh2.
  rewrite L in L2. apply app_inv_tail in L2. apply (f_equal (@rev _)) in L2. rewrite !rev_involutive in L2. subst es2.
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact Pk|]. split; [exact SW'|].
  split; [exact HR1 | exact HR2].
Qed.

 
Lemma params_step_fields_w : forall g z ds lv st ds' zr, gz_strm g = GzDef z ds ->
  DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) lv st
    = (ds', zr) ->
  let g2 := GzSetparamsM.params_step g lv st in
  gz_mode g2 = gz_mode g /\ gz_want g2 = gz_want g /\ gz_direct g2 = gz_direct g /\ gz_skip g2 = gz_skip g
  /\ gz_again g2 = gz_again g /\ gz_reset g2 = gz_reset g /\ gz_finish g2 = gz_finish g /\ gz_size g2 = gz_size g
  /\ gz_in g2 = gz_in g /\ gz_avail_in g2 = gz_avail_in g - zr_consumed zr
  /\ gz_next_in g2 = GzWrite_m.ptr_add (gz_next_in g) (zr_consumed zr)
  /\ gz_out g2 = GzWrite_m.buf_set (gz_out g)
                   (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_out g)) (GzWrite_m.ptr_off (gz_next_out g)) (zr_output zr))
  /\ gz_strm g2 = GzDef (zr_strm zr) ds'
  /\ gz_next_out g2 = GpBuf (GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen (zr_output zr))
  /\ gz_next g2 = gz_next g /\ gz_avail_out g2 = gz_avail_out g - GzWrite_m.zlen (zr_output zr)
  /\ gz_err g2 = gz_err g /\ gz_msg g2 = gz_msg g /\ gz_path g2 = gz_path g.
Proof.
  intros g z ds lv st ds' zr ES EP g2. unfold g2, GzSetparamsM.params_step. rewrite ES. cbv beta iota. rewrite EP.
  unfold GzWrite_m.in_adv. cbv beta iota zeta.
  repeat split; reflexivity.
Qed.

Lemma splice_length_w : forall (l o : list Z) q, 0 <= q -> q + GzWrite_m.zlen o <= GzWrite_m.zlen l ->
  length (GzWrite_m.splice l q o) = length l.
Proof.
  intros l o q Q0 QL. unfold GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip, GzWrite_m.zlen in *.
  rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma Forall_firstn_w : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof.
  intros P n l H. revert n. induction H as [|x l Px Hl IH]; intros [|n]; cbn [firstn]; constructor; auto.
Qed.

Lemma Forall_skipn_w : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof.
  intros P n l H. revert n. induction H as [|x l Px Hl IH]; intros [|n]; cbn [skipn];
    [constructor | constructor | constructor; [exact Px | exact Hl] | exact (IH n)].
Qed.

Lemma in_src_len_w : forall g, 0 <= gz_avail_in g -> GzWrite_m.zlen (GzWrite_m.in_src g []) <= gz_avail_in g.
Proof.
  intros g A. unfold GzWrite_m.in_src, GzWrite_m.zfirst, GzWrite_m.zlen.
  destruct (gz_next_in g); rewrite length_firstn; lia.
Qed.

Lemma ptr_add0_w : forall x, GzWrite_m.ptr_add x 0 = x.
Proof. intros [q|a]; cbn [GzWrite_m.ptr_add]; f_equal; lia. Qed.



Lemma params_wokw_any : forall g lv st, GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (GzSetparamsM.params_step g lv st).
Proof.
  intros g lv st (WOK & WX).
  destruct (gz_strm g) as [|z ds|z st0] eqn:ES.
  1,3: unfold GzSetparamsM.params_step; rewrite ES; exact (conj WOK WX).
  pose proof WX as (WX1 & WX2 & WX3).
  destruct (WX2 z ds ES) as (CK & DV).
  destruct (DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds (mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) lv st)
    as [ds' zr] eqn:EP.
  pose proof (GzDinvFacts.gz_dinv_call g [] z ds WOK ES DV (Forall_nil _) ltac:(unfold GzWrite_m.zlen; cbn; lia)) as ZC.
  destruct (GzDinvFacts.deflateParams_pm_keep z ds _ _ lv st ds' zr DV (GzDinvFacts.wok_gzhead g z ds WOK ES) CK ZC EP)
    as (DV' & GH' & CK' & HD & _ & OL & (C0 & C1) & OB).
   
  pose proof (ZDefKeepG.deflateParams_pm_facts _ _ _ _ _ _ _ EP CK) as (BK & _).
  pose proof (GzSizeInv.bk_wcfg _ _ BK) as WC. unfold GzSizeInv.gz_wcfg in WC. injection WC as EWS ELB.
  destruct (params_step_fields_w g z ds lv st ds' zr ES EP)
    as (FMo & FWa & FDi & FSk & FAg & FRs & FFi & FSz & FIn & FAi & FNi & FOu & FSt & FNo & FNx & FAo & FEr & FMs & FPa).
  set (g2 := GzSetparamsM.params_step g lv st) in *.
  pose proof WOK as (Mo & W2 & WB & Di & Sk & Ag & Rs & Fi & S0 & SN).
  assert (SZ : gz_size g <> 0) by (intros E; destruct (S0 E) as (_ & _ & E2 & _); rewrite ES in E2; discriminate E2).
  destruct (SN SZ) as (Esz & (bi & bs & Ein & Lbs & Bbs) & AV & D1 & D0).
  assert (DZ : gz_direct g = 0)
    by (destruct Di as [Di|Di]; [exact Di | destruct (D1 Di) as (_ & E2); rewrite ES in E2; discriminate E2]).
  destruct (D0 DZ) as (bo & os & z0 & ds0 & q & Eo & Los & Bos & ES0 & GH & WS0 & LB0 & HP & Enx & N0 & Nq & Qs & Eao).
  rewrite ES in ES0. injection ES0 as <- <-.
  assert (AI0 : 0 <= gz_avail_in g) by (destruct AV as [(A & _)|(q0 & _ & _ & A & _)]; lia).
  pose proof (in_src_len_w g AI0) as LIN.
  set (c := zr_consumed zr) in *. set (o := zr_output zr) in *.
  split.
  - unfold GzWrite_m.gz_wok. rewrite FMo, FWa, FDi, FSk, FAg, FRs, FFi, FSz, FIn, FAi, FNi, FOu, FSt, FNo, FNx, FAo.
    rewrite Eo, Enx. cbn [GzWrite_m.buf_set GzWrite_m.buf_bytes GzWrite_m.ptr_off].
    split; [exact Mo|]. split; [exact W2|]. split; [exact WB|]. split; [exact Di|]. split; [exact Sk|].
    split; [exact Ag|]. split; [exact Rs|]. split; [exact Fi|].
    split; [intros E; exfalso; exact (SZ E)|].
    intros _. split; [exact Esz|]. split; [exists bi, bs; split; [exact Ein|]; split; [exact Lbs | exact Bbs]|].
    split.
    { destruct AV as [(A0 & NA)|(q0 & NB & Q0 & AP & QS)].
      - assert (CZ : c = 0) by (clear - C0 C1 LIN A0; lia).
        rewrite CZ, ptr_add0_w. left. split; [clear - A0; lia | exact NA].
      - rewrite NB. cbn [GzWrite_m.ptr_add].
        destruct (Z.eq_dec (gz_avail_in g - c) 0) as [E0|E0].
        + left. split; [exact E0|]. right. exists (q0 + c). split; [reflexivity|].
          clear - C0 C1 LIN QS Esz W2 Q0. lia.
        + right. exists (q0 + c). split; [reflexivity|]. clear - C0 C1 LIN QS Q0 E0. lia. }
    split; [intros E; exfalso; rewrite DZ in E; discriminate E|].
    intros _. exists bo, (GzWrite_m.splice os q o), (zr_strm zr), ds', (q + GzWrite_m.zlen o).
    assert (LS : length (GzWrite_m.splice os q o) = length os)
      by (apply splice_length_w; [lia | unfold GzWrite_m.zlen in *; lia]).
    split; [reflexivity|].
    split; [unfold GzWrite_m.zlen in *; rewrite LS; exact Los|].
    split.
    { unfold GzWrite_m.byte_list, GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip in *.
      apply Forall_app; split; [apply Forall_firstn_w; exact Bos|].
      apply Forall_app; split; [exact OB | apply Forall_skipn_w; exact Bos]. }
    split; [reflexivity|]. split; [exact GH'|].
    split; [rewrite EWS; exact WS0|]. split; [rewrite ELB; exact LB0|]. split; [exact HD|]. split; [reflexivity|].
    assert (ZO : 0 <= GzWrite_m.zlen o) by (unfold GzWrite_m.zlen; lia).
    split; [exact N0|]. split; [lia|]. split; [lia|]. lia.
  - split; [rewrite FEr, FMs; exact WX1|].
    split.
    { intros z1 ds1 E. rewrite FSt in E. injection E as <- <-. split; [exact CK' | exact DV']. }
    unfold GzPathS.gz_path_ok. rewrite FPa. exact WX3.
Qed.

 
Lemma setlv_wokw : forall g lv st, GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw (gz_set_strategy st (gz_set_level lv g)).
Proof. intros g lv st W. exact W. Qed.

 
Definition wkr (r : Z * gzst) (kept : list N) : Prop := gz_mode (snd r) = GZ_WRITE -> GzWriteRun.gz_wokw (snd r).

Section WokRun.
  Hypothesis ZRF : GzWriteRun.gz_zero_run_fine_stmt.
  Hypothesis CRB : GzWriteRun.gz_comp_run_bufs_stmt.

   
  #[local] Ltac wk_tail g2 kk lv st W2 P2 :=
    destruct (gz_size g2 =? 0) eqn:SZ;
    [ eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0) with (R1 := fun a k' => a = (0, g2) /\ k' = kk);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
      intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
      apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; exact (setlv_wokw g2 lv st W2)]
    | destruct (gz_avail_in g2 =? 0) eqn:AV;
      [ eapply (GzWriteRunPf.gz_runL_bindN 0 0 0 0)
          with (R1 := fun a k' => a = (0, GzSetparamsM.params_step g2 lv st) /\ k' = kk);
          [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
        intros ? ? (-> & ->); cbv beta iota; replace (0 =? -1) with false by reflexivity;
        apply GzRunFacts.gz_runL_ret;
          [lia | lia | intros _; exact (setlv_wokw _ lv st (params_wokw_any g2 lv st W2))]
      | eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0) with (R1 := fun a (_ : list N) => GzWriteRun.gz_wokw (snd a));
          [lia | lia | lia | |];
        [ eapply (GzWriteRunPf.gz_runL_bindN 1 1 0 0) with (R1 := fun a (_ : list N) => GzWriteRun.gz_wokw (snd a));
            [lia | lia | lia | |];
          [ apply (GzRunFacts.gz_runL_perm 1 1 ZHooksD.G0 _ (gz_blks g2) kk
                     (fun a (_ : list N) => GzWriteRun.gz_wokw (snd a)));
              [exact P2 | intros ? ? ? _ HH; exact HH |];
            apply (GzRunFacts.gz_runL_weaken 1 1 1 1 _ _ _ (GzWriteRun.wrel g2));
              [lia | lia | intros ? ? (HW & _); exact HW |
               apply CRB; [exact W2 | exact GzSetparamsRunPf.ZB5 | apply Z.eqb_neq; exact SZ]]
          | let r2 := fresh "r2" in let g3 := fresh "g3" in let k3 := fresh "k3" in let W3 := fresh "W3" in
            intros [r2 g3] k3 W3; cbn [snd] in W3; cbv beta iota;
            apply GzRunFacts.gz_runL_ret; [lia | lia |];
            destruct (r2 =? -1); cbn [snd]; [exact W3 | exact (params_wokw_any g3 lv st W3)] ]
        | let r2 := fresh "r2" in let g4 := fresh "g4" in let k4 := fresh "k4" in let W4 := fresh "W4" in
          intros [r2 g4] k4 W4; cbn [snd] in W4; cbv beta iota;
          destruct (r2 =? -1); apply GzRunFacts.gz_runL_ret;
          [lia | lia | intros _; exact W4 | lia | lia | intros _; exact (setlv_wokw g4 lv st W4)] ] ] ].

   
  Lemma gzsetparams_run_wk : forall g lv st, (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0
      (fun hk => GzSetparamsM.gzsetparams_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g lv st) (gz_blks g) wkr.
  Proof using ZRF CRB.
    intros g lv st WOK. unfold GzSetparamsM.gzsetparams_m.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0))
      eqn:C.
    { apply GzRunFacts.gz_runL_ret; [lia | lia | exact WOK]. }
    assert (MW : gz_mode g = GZ_WRITE).
    { apply orb_false_iff in C as [C _]. apply orb_false_iff in C as [C _]. apply negb_false_iff, Z.eqb_eq in C. exact C. }
    pose proof (WOK MW) as W. pose proof W as (WK & XA & XB & XC).
    eapply (GzWriteRunPf.gz_runL_bindN 0 0 9 9);
      [lia | lia | lia | exact (GzErrorRun.gz_error_none_runL ZHooksD.G0 g Z_OK (gz_blks g) XA (Permutation_refl _)) |].
    intros g1 k1 (P1 & E1). subst g1.
    pose proof (GzErrorRun.gz_error_m_wokw g Z_OK None None W) as W1.
    set (g1 := gz_error_m g Z_OK None None) in *.
    destruct ((lv =? gz_level g1) && (st =? gz_strategy g1)).
    { apply GzRunFacts.gz_runL_ret; [lia | lia | intros _; exact W1]. }
    destruct (gz_skip g1 =? 0) eqn:SK.
    - eapply (GzWriteRunPf.gz_runL_bindN 0 0 1 1) with (R1 := fun a k => a = (0, g1) /\ k = k1);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros a k (-> & ->). cbv beta iota. replace (0 =? -1) with false by reflexivity.
      eapply GzRunFacts.gz_runL_weaken with (n := if gz_size g1 =? 0 then 0 else 1) (j := 1);
        [destruct (gz_size g1 =? 0); lia | lia | intros a k HR; exact HR |].
      wk_tail g1 k1 lv st W1 P1.
    - pose proof W1 as ((_ & _ & _ & _ & SK1 & _) & _).
      eapply (GzRunFacts.gz_runLd_bind (fun r => if gz_size (snd r) =? 0 then 7 else 8)
                (fun r => if gz_size (snd r) =? 0 then 0 else 1) 8 1 9);
        [lia | intros a; destruct (gz_size (snd a) =? 0); lia | |].
      + eapply GzRunFacts.gz_runLd_perm with (R := GzWriteRun.wrel g1); [exact P1 | |].
        * intros a k k' Pk (Wa & Pa & Sa & Ea).
          split; [exact Wa | split; [eapply Permutation_trans; [exact Pa | exact Pk] | split; [exact Sa | exact Ea]]].
        * apply ZRF; [exact W1 | apply Z.eqb_neq in SK; lia].
      + intros [r1 g2] k2 (W2 & P2 & _ & _). cbv beta iota. cbn [snd] in W2, P2 |- *.
        destruct (r1 =? -1).
        * apply GzRunFacts.gz_runL_ret; [destruct (gz_size g2 =? 0); lia | lia | intros _; exact W2].
        * wk_tail g2 k2 lv st W2 P2.
  Qed.
End WokRun.

 
Theorem gzsetparams_run_w : GzSetparamsRunW.gzsetparams_run_w_stmt.
Proof.
  intros g lv st WOK.
  exact (gz_runL_conj_w _ _ _ _ _ _ _
           (GzSetparamsRunPf.gzsetparams_run_mode GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs g lv st WOK)
           (gzsetparams_run_wk GzCompRunPf.gz_zero_run_fine GzCompRunPf.gz_comp_run_bufs g lv st WOK)).
Qed.
