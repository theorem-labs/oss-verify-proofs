(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel
  GzRdOpsM GzBytesS GzBytesL GzBytesLC GzBytesLI GzReadCarPf GzReadRunPf GzReadSysPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation UB40 := (fun c : Z => 0 <= c < 256).
#[local] Abbreviation CB40 := (fun c : Z => 0 < c < 256).
#[local] Abbreviation HK40 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation RB40 := (GzBytesL.RB GzBytesLC.WBc).
#[local] Abbreviation IB40 := GzBytesLC.Ib.
#[local] Abbreviation SE40 := StrError.strerror_m.
#[local] Abbreviation ER40 := (fun G => @GzErrorS.gz_error_h G).
#[local] Abbreviation LK40 := (fun G => @GzReadFuel.rd_look StrError.strerror_m G).
#[local] Abbreviation DC40 f := (fun G => @GzReadFuel.rd_decomp StrError.strerror_m f G).

 
Ltac rd40 := GzBytesLC.discharge_read ZHooksD.G0 GzBytesL.G0_bytes
  GzReadCarPf.gz_init2_wb GzReadRunPf.gz_init2_zrng GzReadSysPf.gz_init2_sys
  GzReadCarPf.gz_resetH_wb GzReadRunPf.gz_resetH_zrng GzReadSysPf.gz_resetH_sys
  GzReadCarPf.gz_inflate_hm_wb_zc GzReadCarPf.gz_inflate_hm_olen GzReadCarPf.gz_inflate_hm_zrng
  GzReadSysPf.gz_inflate_hm_sys.

Lemma cb_fread_ovf40 : Forall CB40 GzRdOpsM.msg_fread_ovf.
Proof. unfold GzRdOpsM.msg_fread_ovf. repeat constructor; lia. Qed.

Lemma rb_xfer40 : forall h n p s g, RB40 g -> RB40 (GzReadM.gz_set_xfer h n p s g).
Proof.
  intros h n p s g [H HS]. unfold GzReadM.gz_set_xfer.
  split; [apply GzBytesS.gz_bytes_ok_set_skip; apply GzBytesS.gz_bytes_ok_set_x; exact H|].
  refine (GzBytesL.sb_eq _ _ _ _ _ _ _ HS); reflexivity.
Qed.

Lemma rb_have40 : forall v g, RB40 g -> RB40 (GzStateS.gz_set_have v g).
Proof.
  intros v g [H HS]. split; [apply GzBytesS.gz_bytes_ok_set_have; exact H|].
  refine (GzBytesL.sb_eq _ _ _ _ _ _ _ HS); reflexivity.
Qed.

Lemma rb_past40 : forall v g, RB40 g -> RB40 (GzStateS.gz_set_past v g).
Proof.
  intros v g [H HS]. split; [apply GzBytesS.gz_bytes_ok_set_past; exact H|].
  refine (GzBytesL.sb_eq _ _ _ _ _ _ _ HS); reflexivity.
Qed.

Lemma herr40 : forall g e msg, RB40 g -> (forall s, msg = Some s -> Forall CB40 s) ->
  GzBytesL.sm_postI IB40 RB40 (GzErrorS.gz_error_h HK40 g e msg).
Proof.
  intros g e msg H HS. apply GzBytesL.rb_gz_error_h;
    [ intros b; apply (GzBytesL.hooksS_free_keep (fun s => Forall UB40 (SysState.s_bytes s)))
    | intros n; apply (GzBytesL.hooksS_malloc_keep (fun s => Forall UB40 (SysState.s_bytes s)))
    | exact H | exact HS ].
Qed.

Lemma load40 : forall g len, RB40 g ->
  GzBytesL.sm_postI IB40 (fun r => RB40 (snd r) /\ Forall UB40 (snd (fst r))) (GzReadM.gz_load_m SE40 ER40 HK40 g len).
Proof.
  intros g len H. apply (GzBytesL.gbo_gz_load_m SE40 ER40 HK40 IB40 GzBytesLC.WBc); first [exact H | rd40].
Qed.

Lemma fetch40 : forall f ff g, RB40 g ->
  GzBytesL.sm_postI IB40 (fun r => RB40 (snd r)) (GzReadM.gz_fetch_m SE40 ER40 LK40 (DC40 f) HK40 ff g).
Proof.
  intros f ff g H.
  exact (GzBytesLI.gbo_gz_fetch_m_hooksS GzReadCarPf.gz_init2_wb GzReadRunPf.gz_init2_zrng GzReadSysPf.gz_init2_sys
           GzReadCarPf.gz_resetH_wb GzReadRunPf.gz_resetH_zrng GzReadSysPf.gz_resetH_sys
           GzReadCarPf.gz_inflate_hm_wb_zc GzReadCarPf.gz_inflate_hm_olen GzReadCarPf.gz_inflate_hm_zrng
           GzReadSysPf.gz_inflate_hm_sys ZHooksD.G0 GzBytesL.G0_bytes f ff g H).
Qed.

 
Lemma dec40 : forall f g n, RB40 g -> 0 <= n < 4294967296 ->
  GzBytesL.sm_postI IB40 (fun r => RB40 (snd r) /\ Forall UB40 (snd (fst r)))
    (GzReadFuel.rd_decomp StrError.strerror_m f HK40 g GzReadM.GzToUser n).
Proof.
  intros f g n H Hn. unfold GzReadFuel.rd_decomp, GzReadM.gz_decomp_m.
  eapply GzBytesL.sm_postI_bindQ.
  { apply (GzBytesL.gbo_gz_decomp_loop SE40 ER40 HK40 IB40 GzBytesLC.WBc);
      first [exact H | exact Hn | exact (Forall_nil _) | rd40 | (cbn; lia)]. }
  intros [[ret bytes] g1] [H1 HB]. cbn [fst snd] in H1, HB. cbv zeta.
  pose proof (rb_have40 (Z.of_nat (length bytes)) g1 H1) as H2.
  destruct (ret =? ZIface.Z_STREAM_END); apply GzBytesL.sm_postI_ret; cbn [fst snd]; (split; [| exact HB]); [|exact H2].
  destruct H2 as [H2 HS2]. split; [apply GzBytesS.gz_bytes_ok_set_how; apply GzBytesS.gz_bytes_ok_set_junk; exact H2|].
  refine (GzBytesL.sb_eq _ _ _ _ _ _ _ HS2); reflexivity.
Qed.

Lemma skip40 : forall f sf ff g, RB40 g ->
  GzBytesL.sm_postI IB40 (fun r => RB40 (snd r)) (GzReadM.gz_skip_loop SE40 ER40 LK40 (DC40 f) HK40 sf ff g).
Proof.
  intros f sf. induction sf as [|sf IH]; intros ff g H; cbn [GzReadM.gz_skip_loop];
    [apply GzBytesL.sm_postI_ret; exact H|]. cbv zeta.
  assert (NX : forall g1, RB40 g1 -> GzBytesL.sm_postI IB40 (fun r : Z * GzStateS.gzst => RB40 (snd r))
            (if GzStateS.gz_skip g1 =? 0 then ZIface.sret (0, g1)
             else GzReadM.gz_skip_loop SE40 ER40 LK40 (DC40 f) HK40 sf ff g1)).
  { intros g1 H1. destruct (GzStateS.gz_skip g1 =? 0); [apply GzBytesL.sm_postI_ret; exact H1| apply IH; exact H1]. }
  destruct (negb (GzStateS.gz_have g =? 0)).
  { apply NX. unfold GzReadM.gz_skip_have_m. cbv zeta. apply rb_xfer40. exact H. }
  destruct (negb (GzStateS.gz_eof g =? 0) && (GzStateS.gz_avail_in g =? 0)).
  { apply (GzBytesL.sm_postI_bindQ IB40 RB40).
    { destruct (_ && _); [apply herr40; [exact H| intros s E; injection E as <-; exact GzBytesL.cb_msg_unexpected_eof]|].
      apply GzBytesL.sm_postI_ret. exact H. }
    intros g1 H1. apply GzBytesL.sm_postI_ret. cbn [snd]. apply rb_past40. apply rb_xfer40. exact H1. }
  eapply GzBytesL.sm_postI_bindQ; [apply fetch40; exact H|].
  intros [rc g1] H1. cbn [snd] in H1.
  destruct ((rc =? -1) && (GzStateS.gz_have g1 =? 0)); [apply GzBytesL.sm_postI_ret; exact H1| apply NX; exact H1].
Qed.

Lemma rloop40 : forall f fuel ff len acc g, RB40 g -> Forall UB40 acc ->
  GzBytesL.sm_postI IB40 (fun r => Forall UB40 (fst r) /\ RB40 (snd r))
    (GzReadM.gz_read_loop SE40 ER40 LK40 (DC40 f) HK40 fuel ff len acc g).
Proof.
  intros f fuel. induction fuel as [|fuel IH]; intros ff len acc g H HA; cbn [GzReadM.gz_read_loop];
    [apply GzBytesL.sm_postI_ret; exact (conj HA H)|]. cbv beta zeta.
  assert (PR : forall n bytes (err : bool) g1, RB40 g1 -> Forall UB40 bytes ->
    GzBytesL.sm_postI IB40 (fun r : list Z * GzStateS.gzst => Forall UB40 (fst r) /\ RB40 (snd r))
      (if (len - n =? 0) || err
       then ZIface.sret (acc ++ bytes, GzReadM.gz_set_xfer (GzStateS.gz_have g1) (GzStateS.gz_next g1)
                                         (SysState.s64 (GzStateS.gz_pos g1 + n)) (GzStateS.gz_skip g1) g1)
       else GzReadM.gz_read_loop SE40 ER40 LK40 (DC40 f) HK40 fuel ff (len - n) (acc ++ bytes)
              (GzReadM.gz_set_xfer (GzStateS.gz_have g1) (GzStateS.gz_next g1)
                 (SysState.s64 (GzStateS.gz_pos g1 + n)) (GzStateS.gz_skip g1) g1))).
  { intros n bytes err g1 H1 HB.
    pose proof (rb_xfer40 (GzStateS.gz_have g1) (GzStateS.gz_next g1) (SysState.s64 (GzStateS.gz_pos g1 + n))
                  (GzStateS.gz_skip g1) g1 H1) as H2.
    assert (HA2 : Forall UB40 (acc ++ bytes)) by (apply GzBytesS.gbo_Forall_app; assumption).
    destruct ((len - n =? 0) || err); [apply GzBytesL.sm_postI_ret; exact (conj HA2 H2)| apply IH; assumption]. }
   
  destruct (negb (GzStateS.gz_have g =? 0)).
  { apply PR; [apply rb_xfer40; exact H|].
    pose proof (GzBytesS.gz_bytes_ok_out g (proj1 H)) as Ho.
    destruct (GzStateS.gz_out g) as [[bo oo]|]; [| constructor]. cbn in Ho.
    apply GzBytesS.gbo_Forall_firstn. apply GzBytesS.gbo_Forall_skipn. exact Ho. }
   
  destruct (negb (GzStateS.gz_eof g =? 0) && (GzStateS.gz_avail_in g =? 0)).
  { apply (GzBytesL.sm_postI_bindQ IB40 RB40).
    { destruct (_ && _); [apply herr40; [exact H| intros s E; injection E as <-; exact GzBytesL.cb_msg_unexpected_eof]|].
      apply GzBytesL.sm_postI_ret. exact H. }
    intros g1 H1. apply GzBytesL.sm_postI_ret. exact (conj HA H1). }
   
  destruct ((GzStateS.gz_how g =? GzStateS.LOOK) || (Z.min len 4294967295 <? 2 * GzStateS.gz_size g)) eqn:EL.
  { eapply GzBytesL.sm_postI_bindQ; [apply fetch40; exact H|].
    intros [rc g1] H1. cbn [snd] in H1.
    destruct ((len =? 0) || (rc =? -1) && (GzStateS.gz_have g1 =? 0));
      [apply GzBytesL.sm_postI_ret; exact (conj HA H1)| apply IH; assumption]. }
   
  destruct (GzStateS.gz_how g =? GzStateS.COPY).
  { eapply GzBytesL.sm_postI_bindQ; [apply load40; exact H|].
    intros [[rc bytes] g1] [H1 HB]. cbn [fst snd] in H1, HB. apply PR; assumption. }
   
  apply Bool.orb_false_iff in EL. destruct EL as [_ EL]. apply Z.ltb_ge in EL.
  pose proof (proj1 (proj2 (proj2 H))) as BS.
  eapply GzBytesL.sm_postI_bindQ; [apply dec40; [exact H| lia]|].
  intros [[rc bytes] g1] [H1 HB]. cbn [fst snd] in H1, HB. apply PR; [apply rb_have40; exact H1| exact HB].
Qed.

Lemma read40 : forall f fuel sf ff len g, RB40 g ->
  GzBytesL.sm_postI IB40 (fun r => Forall UB40 (fst r) /\ RB40 (snd r))
    (GzReadM.gz_read_m SE40 ER40 LK40 (DC40 f) HK40 fuel sf ff len g).
Proof.
  intros f fuel sf ff len g H. unfold GzReadM.gz_read_m.
  destruct (len =? 0); [apply GzBytesL.sm_postI_ret; exact (conj (Forall_nil _) H)|].
  apply (GzBytesL.sm_postI_bindQ IB40 (fun r : Z * GzStateS.gzst => RB40 (snd r))).
  { destruct (GzStateS.gz_skip g =? 0); [apply GzBytesL.sm_postI_ret; exact H|].
    unfold GzReadM.gz_skip_m. apply skip40. exact H. }
  intros [rc0 g0] H0. cbn [snd] in H0.
  destruct (rc0 =? -1); [apply GzBytesL.sm_postI_ret; exact (conj (Forall_nil _) H0)|].
  eapply GzBytesL.sm_postI_bindQ; [apply rloop40; [exact H0| constructor]|].
  intros [bytes g1] [HB H1]. cbn [fst snd] in HB, H1. cbv zeta. apply GzBytesL.sm_postI_ret. cbn [fst snd].
  split; [exact HB|].
  destruct (negb (len - Z.of_nat (length bytes) =? 0) && negb (GzStateS.gz_eof g1 =? 0));
    [apply rb_past40; exact H1| exact H1].
Qed.

 
Lemma fread40 : forall f fuel sf ff size nitems g, RB40 g ->
  GzBytesL.sm_postI IB40 (fun r => Forall UB40 (snd (fst r)))
    (GzRdOpsM.gzfread_m SE40 ER40 LK40 (DC40 f) HK40 fuel sf ff size nitems g).
Proof.
  intros f fuel sf ff size nitems g H. unfold GzRdOpsM.gzfread_m.
  destruct (negb (GzStateS.gz_mode g =? GzStateS.GZ_READ)); [apply GzBytesL.sm_postI_ret; constructor|].
  destruct (GzReadM.gz_serious g && (GzStateS.gz_again g =? 0) && (GzStateS.gz_have g =? 0));
    [apply GzBytesL.sm_postI_ret; constructor|].
  apply (GzBytesL.sm_postI_bindQ IB40 RB40).
  { unfold GzRdOpsM.gz_again_clear. destruct (negb (GzStateS.gz_again g =? 0));
      [apply herr40; [exact H| intros s E; discriminate]|].
    apply GzBytesL.sm_postI_ret. exact H. }
  intros g1 H1.
  destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)).
  { destruct (GzReadM.gz_serious g1); [apply GzBytesL.sm_postI_ret; constructor|].
    apply (GzBytesL.sm_postI_bindQ IB40 RB40);
      [apply herr40; [exact H1| intros s E; injection E as <-; exact cb_fread_ovf40]|].
    intros g2 _. apply GzBytesL.sm_postI_ret. constructor. }
  destruct (size * nitems =? 0); [apply GzBytesL.sm_postI_ret; constructor|].
  eapply GzBytesL.sm_postI_bindQ; [apply read40; exact H1|].
  intros [bytes g2] [HB _]. apply GzBytesL.sm_postI_ret. exact HB.
Qed.



Lemma rb_entry40 : forall g, GzRdDinvS.rd_entry g -> GzStateS.gz_bytes_ok g -> GzReadM.gz_rhinv g -> RB40 g.
Proof.
  intros g [_ ENT] GB RH.
  assert (EM : GzStateS.gz_mode g = GzStateS.GZ_READ) by (destruct RH as [M _]; exact M).
  destruct (ENT EM) as (_ & _ & WBs & _).
  pose proof (GzReadM.gz_rhinv_want g RH) as [[W1 W2] S2].
  split; [exact GB|]. split; [intros z st E; exact (WBs z st E)|].
  destruct RH as (_ & _ & B & _).
  destruct B as [(S0 & I0 & _)|(Hp & bi & ii & bo & oo & Hi & Li & _)].
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite I0. exact Logic.I.
  - refine (conj _ (conj _ _)); [lia| lia|]. unfold GzBytesL.inlen_ok. rewrite Hi. lia.
Qed.
