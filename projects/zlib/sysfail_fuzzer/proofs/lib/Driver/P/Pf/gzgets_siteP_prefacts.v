(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzReadCP0 GzReadCarS GzReadRunPf GzGetsM SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzOpenS GzRoLitP GzStrKeptRoP SchedRepS RMalloc_ifaceP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_kit gzgets_siteP_kit2 gzgets_siteP_walk gzgets_siteP_loop
  gzgets_siteP_factsRep gzgets_siteP_inv gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
#[local] Abbreviation wz := (Z_to_bv 64).

 
 
 
Module FetchWq.
Import GzStateS GzReadM.
Lemma gz_error_m_strm : forall g e m a, gz_strm (gz_error_m g e m a) = gz_strm g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Section StrmKeep.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_h_strm : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') -> gz_strm g' = gz_strm g.
  Proof using Type. intros g e m gh g' gh' H. destruct (gzgets_siteP_inv.FetchKeep.gz_error_h_shape hk g e m gh g' gh' H) as (a & ->). apply gz_error_m_strm. Qed.

  Lemma gz_load_strm : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_strm (snd r) = gz_strm g.
  Proof using Type.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn. rewrite (gz_error_h_strm _ _ _ _ _ _ E4). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. rewrite (gz_error_h_strm _ _ _ _ _ _ E4). reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma gz_avail_strm : forall g gh r gh', gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_strm (snd r) = gz_strm g.
  Proof using Type.
    intros g gh r gh' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (gz_load_strm _ _ _ _ _ E1) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.


  Lemma wq_same : forall g g', gz_strm g' = gz_strm g -> GzReadRun.gz_wq g -> GzReadRun.gz_wq g'.
  Proof using Type. intros g g' E W z st Es. apply (W z st). rewrite <- E. exact Es. Qed.

  Lemma wq_inf : forall g z st, GzReadCarS.wq st -> gz_strm g = GzInf z st -> GzReadRun.gz_wq g.
  Proof using Type. intros g z st W E z' st' E'. rewrite E in E'. injection E' as _ <-. exact W. Qed.

  Lemma gz_inf_reset_wq : forall g gh g' gh', gz_inf_reset hk g gh = MRet (g', gh') ->
    GzReadRun.gz_wq g -> GzReadRun.gz_wq g'.
  Proof using Type.
    intros g gh g' gh' H W. unfold gz_inf_reset in H. destruct (gz_strm g) as [| |z st] eqn:Es.
    1, 2: apply GzReadCP0.sret_mret in H as (-> & _); exact W.
    apply GzReadCP0.sbind_mret in H as ([[st' z'] x] & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
    apply (wq_inf _ z' st'); [| reflexivity].
    exact (GzReadRunPf.gz_resetH_wq _ _ st z gh st' z' x s1 (W z st Es) E1).
  Qed.

  Lemma gz_look_wq : forall g gh r gh', gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    GzReadRun.gz_wq g -> GzReadRun.gz_wq (snd r).
  Proof using Type.
    intros g gh r gh' H W. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    assert (K1 : GzReadRun.gz_wq g1).
    { unfold gz_look_alloc in E1. destruct (negb (gz_size g =? 0)).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. exact W.
      - apply GzReadCP0.sbind_mret in E1 as (ri & s2 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (ro & s3 & _ & E1).
        destruct ri as [[bi fi]|], ro as [[bo fo]|].
        + apply GzReadCP0.sbind_mret in E1 as ([ost zr] & s4 & EI & E1). destruct ost as [st|].
          * apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->.
            apply (wq_inf _ (ZIface.zr_strm zr) st); [| reflexivity].
            exact (GzReadRunPf.gz_init2_wq _ _ _ _ _ _ _ EI).
          * apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
            apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
            injection E as _ ->. apply (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E7)). exact W.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. apply (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E7)). exact W.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. apply (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E7)). exact W.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. apply (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E7)). exact W. }
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    cbv zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
        assert (W2 : GzReadRun.gz_wq g2) by exact (wq_same _ _ (gz_avail_strm _ _ _ _ E2) K1).
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact W2|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); exact W2|].
        apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (gz_inf_reset_wq _ _ _ _ E3 W2).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (gz_inf_reset_wq _ _ _ _ E3 K1).
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
      assert (W2 : GzReadRun.gz_wq g2) by exact (wq_same _ _ (gz_avail_strm _ _ _ _ E2) K1).
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact W2|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (-> & _); exact W2|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (gz_inf_reset_wq _ _ _ _ E3 W2).
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd]. destruct (gz_out g2) as [[bo oo]|]; exact W2.
  Qed.

  Lemma gz_decomp_loop_wq : forall fuel had ret acc g gh r gh',
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = MRet (r, gh') ->
    GzReadRun.gz_wq g -> GzReadRun.gz_wq (snd r).
  Proof using Type.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H W; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). exact W. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (W1 : GzReadRun.gz_wq g1).
    { destruct (gz_avail_in g =? 0).
      - exact (wq_same _ _ (gz_avail_strm _ _ _ _ E1) W).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. exact W. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact W1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd].
      destruct (gz_again g1 =? 0); [exact (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E2) W1)|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact W1. }
    destruct (gz_strm g1) as [| |z st] eqn:Es;
      [apply GzReadCP0.sret_mret in H as (-> & _); exact W1 | apply GzReadCP0.sret_mret in H as (-> & _); exact W1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & EI & H). cbv zeta in H.
    pose proof (GzReadRunPf.gz_inflate_hm_wq _ _ st _ _ _ _ _ _ _ _ (W1 z st Es) EI) as WQ'.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _); cbn [snd];
         apply (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E3)); eapply (wq_inf _ _ _ WQ'); reflexivity);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn [snd]; eapply (wq_inf _ _ _ WQ'); reflexivity);
    try (apply (IH _ _ _ _ _ _ _ H); eapply (wq_inf _ _ _ WQ'); reflexivity).
  Qed.

  Lemma gz_decomp_wq : forall fuel g tgt n gh r gh', gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = MRet (r, gh') ->
    GzReadRun.gz_wq g -> GzReadRun.gz_wq (snd r).
  Proof using Type.
    intros fuel g tgt n gh r gh' H W. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (gz_decomp_loop_wq _ _ _ _ _ _ _ _ E1 W) as K. cbn [snd] in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn [snd];
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; exact K.
  Qed.

  Lemma gz_fetch_loop_wq : forall c fuel g gh r gh',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    GzReadRun.gz_wq g -> GzReadRun.gz_wq (snd r).
  Proof using Type.
    intros c. induction fuel as [|f IH]; intros g gh r gh' H W; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). exact W. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      pose proof (gz_look_wq g gh (rc, g1) gh1 E1 W) as K. cbn [snd] in K.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [exact (IH _ _ _ _ H K) | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); exact W].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (gz_load_strm _ _ _ _ _ E1) as K. cbn [snd] in K.
        assert (W1 : GzReadRun.gz_wq g1) by (apply (wq_same _ _ K); exact W).
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); exact W1.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
          pose proof (gz_decomp_wq c g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 E1 W) as K. cbn [snd] in K.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [exact (IH _ _ _ _ H K) | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
        * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exact (wq_same _ _ (gz_error_h_strm _ _ _ _ _ _ E1) W).
  Qed.

  Lemma gz_fetch_m_wq : forall c fuel g gh r gh',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    GzReadRun.gz_wq g -> GzReadRun.gz_wq (snd r).
  Proof using Type.
    intros c fuel g gh r gh' H W. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact W|].
    exact (gz_fetch_loop_wq c fuel g gh r gh' H W).
  Qed.
End StrmKeep.
End FetchWq.

 
 
 
Lemma fetch_ps : forall f, gzgets_siteP_prefix.fetch_ps_stmt f.
Proof.
  intros f g gh rc g1 gh1 E.
  destruct (gzgets_siteP_inv.FetchKeep.fetch_m_keep f g gh _ gh1 E) as [PS SK]. cbn [snd] in PS, SK.
  split; [exact PS|]. split; [exact SK|].
  intros W. unfold gzgets_siteP_kit.fetch_m in E.
  exact (FetchWq.gz_fetch_m_wq ZHooksD.G0 f f g gh _ gh1 E W).
Qed.

 
 
 
Lemma pf_tail_agree : forall (m m' : mem) p g g' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    pa' ma' nx' st0' jk' hw' ef' rs' fn' pad1' pad2',
  rw_cells psegsS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m' p (GzStateP.gz_cells g' pa' ma' ia oa nx' st0' jk' hw' ef' rs' fn' ni no ao pad1' pad2' zr1 zr2) ->
  gzgets_siteP_factsRep.gfr_tail g' ia oa ni no ao zr1 zr2 = gzgets_siteP_factsRep.gfr_tail g ia oa ni no ao zr1 zr2 ->
  forall x, p + 136 <= x < p + 248 -> mrd psegsS m' (wa x) = mrd psegsS m (wa x).
Proof.
  intros m m' p g g' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pa' ma' nx' st0' jk' hw' ef' rs' fn' pad1' pad2'
    Hc Hc' ET.
  pose proof (gzgets_siteP_factsRep.gfr_tail_bytes m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc)
    as (_ & _ & T1).
  pose proof (gzgets_siteP_factsRep.gfr_tail_bytes m' p g' pa' ma' ia oa nx' st0' jk' hw' ef' rs' fn' ni no ao pad1' pad2' zr1 zr2 Hc')
    as (_ & _ & T2).
  rewrite ET in T2.
  assert (Lt : length (cells_bytes (gzgets_siteP_factsRep.gfr_tail g ia oa ni no ao zr1 zr2)) = 112%nat).
  { pose proof Hc as [[W _] _]. cbn [GzStateP.gz_cells cells_wf cell_wf] in W.
    rewrite cells_bytes_length by (cbn [gzgets_siteP_factsRep.gfr_tail cells_wf cell_wf GzStateP.c8 GzStateP.c4]; tauto).
    cbn [gzgets_siteP_factsRep.gfr_tail cells_size csize GzStateP.c8 GzStateP.c4]. lia. }
  intros x Hx. replace x with (p + 136 + Z.of_nat (Z.to_nat (x - (p + 136)))) by lia.
  rewrite (T1 (Z.to_nat (x - (p + 136)))) by lia. rewrite (T2 (Z.to_nat (x - (p + 136)))) by lia. reflexivity.
Qed.

Lemma skiphave_rep : gzgets_siteP_prefix.skiphave_rep_stmt.
Proof.
  unfold gzgets_siteP_prefix.skiphave_rep_stmt.
  intros m m' L p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
         Hblk Hc Hl1 Hl2 Hl3 Hl4 Hr Hrest Hbn Hap RH Hh Hs Hmu Hw Hc'.
  pose proof RH as (Hmode & _).
  assert (Hn : 0 < Z.min (gz_have g) (gz_skip g) <= gz_have g) by lia.
  assert (Hn2 : Z.min (gz_have g) (gz_skip g) <= gz_skip g) by lia.
  set (n := Z.min (gz_have g) (gz_skip g)) in *.
  assert (R1 : GzStateP.gzrest psegsS drC irC m L p (GzReadM.gz_skip_have_m g) pa ma ia oa).
  { eapply GzStateP.gzrest_rewin_out; [exact Hrest| reflexivity .. |].
    exact (gzgets_siteP_factsRep.gfr_consume_win g n Hmode Hn). }
  assert (AZ : forall x, p + 136 <= x < p + 248 -> mrd psegsS m' (wa x) = mrd psegsS m (wa x))
    by exact (pf_tail_agree m m' p g _ pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                pa ma nx' st0 jk hw ef rs fn pad1 pad2 Hc Hc' eq_refl).
  assert (RG : gz_ranges (GzReadM.gz_skip_have_m g)).
  { destruct (gzgets_siteP_factsRep.gfr_consume_ranges g n Hr Hn)
      as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19 & C20
          & C21 & C22 & C23).
    refine (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C8 (conj C9 (conj C10 (conj C11 (conj C12
             (conj C13 (conj C14 (conj C15 (conj C16 (conj C17 (conj _ (conj C19 (conj C20 (conj C21 (conj C22 _)))))))))))))))))))))).
    - change (gz_skip (GzGetsM.gz_x_consume n g)) with (gz_skip g) in C18.
      change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - n). unfold gz_s64 in *. lia.
    - unfold gz_posbound in *.
      change (gz_skip (GzReadM.gz_skip_have_m g)) with (gz_skip g - n).
      change (gz_pos (GzReadM.gz_skip_have_m g)) with (gz_pos (GzGetsM.gz_x_consume n g)).
      change (gz_have (GzReadM.gz_skip_have_m g)) with (gz_have (GzGetsM.gz_x_consume n g)).
      change (gz_skip (GzGetsM.gz_x_consume n g)) with (gz_skip g) in C23. lia. }
  unfold GzStateP.gzrep.
  exists pa, ma, ia, oa, nx', st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hblk|]. split; [exact Hc'|].
  split; [exact Hl1|]. split; [exact Hl2|]. split; [exact Hl3|]. split; [exact Hl4|].
  split; [exact RG|].
  split; [exact (gzgets_siteP_factsRep.gfr_gzrest_state m m' L p _ pa ma ia oa R1 Hap Hmu Hw AZ)|].
  split; [exact Hbn|]. split; [left; exact Hmode|].
  exact Hap.
Qed.

Lemma eofres_ranges : forall g, gz_ranges g -> gz_ranges (GzReadLoopDS.eofres g).
Proof.
  intros g Hr.
  destruct Hr as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & C18 & C19
                  & C20 & C21 & C22 & C23).
  unfold gz_ranges.
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
  split; [exact C6|]. split; [exact C7|]. split; [exact C8|]. split; [exact C9|]. split; [exact C10|].
  split; [exact C11|]. split; [exact C12|].
  split; [change (gz_past (GzReadLoopDS.eofres g)) with 1; unfold gz_s32; lia|].
  split; [exact C14|]. split; [exact C15|]. split; [exact C16|]. split; [exact C17|].
  split; [change (gz_skip (GzReadLoopDS.eofres g)) with 0; unfold gz_s64; lia|].
  split; [exact C19|]. split; [exact C20|]. split; [exact C21|]. split; [exact C22|].
  unfold gz_posbound in *. change (gz_skip (GzReadLoopDS.eofres g)) with 0.
  change (gz_pos (GzReadLoopDS.eofres g)) with (gz_pos g). change (gz_have (GzReadLoopDS.eofres g)) with (gz_have g). lia.
Qed.

Lemma eofres_rest : forall m L p g pa ma ia oa, gz_mode g = GZ_READ ->
  GzStateP.gzrest psegsS drC irC m L p g pa ma ia oa -> GzStateP.gzrest psegsS drC irC m L p (GzReadLoopDS.eofres g) pa ma ia oa.
Proof.
  intros m L p g pa ma ia oa Hmode Hrest.
  eapply GzStateP.gzrest_rewin_out; [exact Hrest| reflexivity .. |].
  assert (EO : gz_out_live (GzReadLoopDS.eofres g) = gz_out_live g) by reflexivity.
  rewrite EO. unfold gz_out_live. rewrite Hmode, Z.eqb_refl.
  destruct (Z.ltb_spec 0 (gz_have g)); [right; cbn [fst snd]; lia| left; reflexivity].
Qed.

Lemma eofres_tail : forall g ia oa ni no ao zr1 zr2,
  gzgets_siteP_factsRep.gfr_tail (GzReadLoopDS.eofres g) ia oa ni no ao zr1 zr2 = gzgets_siteP_factsRep.gfr_tail g ia oa ni no ao zr1 zr2.
Proof. reflexivity. Qed.

Lemma eofres_apart : forall L g p, GzStateP.gz_apart L g p -> GzStateP.gz_apart L (GzReadLoopDS.eofres g) p.
Proof. intros L g p H. exact H. Qed.

Lemma eofres_bufs : forall g, (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
  (GzStateP.gz_bufs (GzReadLoopDS.eofres g) = false -> gz_in (GzReadLoopDS.eofres g) = None /\ gz_out (GzReadLoopDS.eofres g) = None).
Proof. intros g H. exact H. Qed.

Lemma eofres_blk : forall L g p, GzStateP.blk_is L (gz_self g) p 248 -> GzStateP.blk_is L (gz_self (GzReadLoopDS.eofres g)) p 248.
Proof. intros L g p H. exact H. Qed.

Lemma eofres_rep : gzgets_siteP_prefix.eofres_rep_stmt.
Proof.
  unfold gzgets_siteP_prefix.eofres_rep_stmt.
  intros m m' L p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
         Hblk Hc Hl1 Hl2 Hl3 Hl4 Hr Hrest Hbn Hap RH Hmu Hw Hc'.
  pose proof RH as (Hmode & _).
  pose proof (eofres_rest m L p g pa ma ia oa Hmode Hrest) as R1.
  pose proof (pf_tail_agree m m' p g _ pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                pa ma nx st0 jk hw ef rs fn pad1 pad2 Hc Hc' (eofres_tail g ia oa ni no ao zr1 zr2)) as AZ.
  pose proof (eofres_apart L g p Hap) as Hap'.
  pose proof (gzgets_siteP_factsRep.gfr_gzrest_state m m' L p _ pa ma ia oa R1 Hap' Hmu Hw AZ) as R2.
  exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  exact (conj (eofres_blk L g p Hblk) (conj Hc' (conj Hl1 (conj Hl2 (conj Hl3 (conj Hl4 (conj (eofres_ranges g Hr)
          (conj R2 (conj (eofres_bufs g Hbn) (conj (or_introl Hmode) Hap')))))))))).
Qed.

 
 
 
Definition eof_slack : list byte :=
  map (fun i => match seg_rom psegsS (wa (gzgets_siteP_walk.S_GG_MSG + 23 + Z.of_nat i)) with
                | Some b => b | None => Z_to_bv 8 0 end) (seq 0 5).

Lemma eof_slack_len : length eof_slack = 5%nat.
Proof. reflexivity. Qed.

Lemma eof_msg_len : length GzReadM.msg_unexpected_eof = 22%nat.
Proof. reflexivity. Qed.

Lemma eof_ro : Mem.ro_bytes psegsS gzgets_siteP_walk.S_GG_MSG
  (GzStateP.zbytes (GzReadM.msg_unexpected_eof ++ [0]) ++ eof_slack).
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.

Lemma eof_zlen : length (GzStateP.zbytes (GzReadM.msg_unexpected_eof ++ [0])) = 23%nat.
Proof. reflexivity. Qed.

Lemma eof_msg_ok : Forall (fun c => 0 < c < 256) GzReadM.msg_unexpected_eof.
Proof. unfold GzReadM.msg_unexpected_eof. repeat (apply Forall_cons; [lia|]). apply Forall_nil. Qed.

Lemma eof_addr : gzgets_siteP_walk.S_GG_MSG = AddrPS.a_gzgets_1.
Proof. reflexivity. Qed.

Section MsgPre.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables (F : actxS) (c : vmc) (LA : list block) (p len : Z).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word).
  Variable AG : DS -> PState -> mem -> list block -> gzst -> Prop.
  Variable M0 : mem.
  #[local] Notation SP := (ac_sp F - S_DS_FRAME + -96).
  #[local] Notation LIZ := (gzgets_siteP_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 []).

  Lemma msg_pre : forall g d st m LBL fc, LIZ g d st m LBL fc ->
    gzgets_siteP_kit2.err_msg_pre F LA LBL d m SP p g (Some GzReadM.msg_unexpected_eof) (wz gzgets_siteP_walk.S_GG_MSG).
  Proof using Type.
    intros g d st m LBL fc HI.
    destruct HI as (MI & _ & _ & _ & _ & _ & REP & INH & _).
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    assert (EA : bv_unsigned (wz gzgets_siteP_walk.S_GG_MSG) = AddrPS.a_gzgets_1) by (rewrite eof_addr; reflexivity).
    unfold gzgets_siteP_kit2.err_msg_pre. cbn beta iota. rewrite EA.
    pose proof eof_ro as R. rewrite eof_addr in R.
    assert (BA : bytes_at psegsS m AddrPS.a_gzgets_1 (GzStateP.zbytes (GzReadM.msg_unexpected_eof ++ [0]) ++ eof_slack)).
    { apply (Mem.ro_bytes_at psegsS m _ _ MEMI); [lia| rewrite length_app, eof_zlen, eof_slack_len; lia| exact R]. }
    assert (RA : forall x, AddrPS.a_gzgets_1 <= x < AddrPS.a_gzgets_1 + 28 -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true).
    { intros x Hx. apply (GzRoLitP.ro_bytes_addr psegsS _ AddrPS.a_gzgets_1 x R). rewrite length_app, eof_zlen, eof_slack_len. lia. }
    apply bytes_at_app in BA. destruct BA as [BA1 BA2]. rewrite eof_zlen in BA2.
    rewrite eof_msg_len.
    split.
    { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact BA1|]. split; [exact eof_msg_ok|].
      unfold str_out. rewrite eof_msg_len. split; [lia|]. intros x Hx. right. right. right. apply RA. lia. }
    split; [lia|]. split; [lia|].
    exists eof_slack. rewrite eof_slack_len.
    split.
    { unfold GzOpenS.msg_slack. rewrite eof_msg_len.
      replace (AddrPS.a_gzgets_1 + Z.of_nat 22 + 1) with (AddrPS.a_gzgets_1 + Z.of_nat 23) by lia. split; [exact BA2|].
      cbv. intros HH. discriminate HH. }
    split.
    { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply RA. lia. }
    split.
    { unfold GzOpenS.msg_avoids_x, GzOpenS.gz_error_x. intros x Hx HX.
      destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k0 & Lk0 & Ak0 & Sk0) & _).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Lk0)))
        as (Q1 & _ & _ & Q4 & Q5).
      destruct HX as [HX|[HX|(b & FB & (b' & k & Hb' & Lk & Hr))]]; [lia| lia|].
      destruct Hb' as [<-|[]].
      destruct INH as (_ & INB & _).
      assert (Ib : In b (gz_blks g)).
      { unfold gz_msg_freed in FB. destruct (gz_msg g) as [|b0 s] eqn:Em; [discriminate|].
        match type of FB with context [if ?cc then _ else _] => destruct cc end; [discriminate|]. injection FB as <-.
        change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g). right. exact (GzStateP.in_owned_msg g b0 s Em). }
      destruct (INB b Ib) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      rewrite <- app_assoc in Ik'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik') as (P1 & _ & _ & P4 & P5). lia. }
    lia.
  Qed.
End MsgPre.

 
 
 
Lemma ea_err_body : forall g,
  (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0) ->
  (gz_how (gz_error_m g ZIface.Z_OK None None) <> COPY -> gz_eof (gz_error_m g ZIface.Z_OK None None) <> 0 ->
   gz_again (gz_error_m g ZIface.Z_OK None None) = 0 \/ gz_avail_in (gz_error_m g ZIface.Z_OK None None) = 0).
Proof. intros g H. exact H. Qed.
