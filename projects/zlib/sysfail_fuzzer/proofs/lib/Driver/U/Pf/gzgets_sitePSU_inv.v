(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame ITree InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts SysState GzBoundS GzGetsM GzReadCP0 GzReadCarS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP GzReadPW2 GzCallP GzReadP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzReadFrameHU RMalloc_ifaceP ExitKitUS GzCallConcU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadSkipWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_kit gzgets_sitePSU_facts gzgets_sitePSU_factsFrame gzgets_sitePSU_factsRep gzgets_sitePSU_loop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation wz := (Z_to_bv 64).

Module FetchKeep.
Import GzStateS GzReadM.

Lemma gz_error_h_shape : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> exists a, g' = gz_error_m g e m a.
Proof.
  intros G hk g e m s g' s' H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (-> & _). exists None. reflexivity.
    + apply GzReadCP0.sbind_mret in H as (ra & s2 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      exists (option_map fst ra). reflexivity.
  - apply GzReadCP0.sret_mret in H as (-> & _). exists None. reflexivity.
Qed.

Lemma gz_error_m_skip : forall g e m a, gz_skip (gz_error_m g e m a) = gz_skip g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Section SkipKeep.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_h_skip : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') -> gz_skip g' = gz_skip g.
  Proof using Type. intros g e m gh g' gh' H. destruct (gz_error_h_shape hk g e m gh g' gh' H) as (a & ->). apply gz_error_m_skip. Qed.

  Lemma gz_load_skip : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof using Type.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn. rewrite (gz_error_h_skip _ _ _ _ _ _ E4). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. rewrite (gz_error_h_skip _ _ _ _ _ _ E4). reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma gz_avail_skip : forall g gh r gh', gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof using Type.
    intros g gh r gh' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (gz_load_skip _ _ _ _ _ E1) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.

  Lemma gz_look_skip : forall g gh r gh', gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof using Type.
    intros g gh r gh' H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    assert (K1 : gz_skip g1 = gz_skip g).
    { unfold gz_look_alloc in E1. destruct (negb (gz_size g =? 0)).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
      - apply GzReadCP0.sbind_mret in E1 as (ri & s2 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (ro & s3 & _ & E1).
        destruct ri as [[bi fi]|], ro as [[bo fo]|].
        + apply GzReadCP0.sbind_mret in E1 as ([ost zr] & s4 & _ & E1). destruct ost.
          * apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
          * apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
            apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
            injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity. }
    assert (RS : forall g2 s g3 s', gz_inf_reset hk g2 s = MRet (g3, s') -> gz_skip g3 = gz_skip g2).
    { intros g2 s g3 s' E. unfold gz_inf_reset in E. destruct (gz_strm g2) as [| |z st].
      1, 2: apply GzReadCP0.sret_mret in E as (-> & _); reflexivity.
      apply GzReadCP0.sbind_mret in E as ([[st' z'] x] & s1 & _ & E). apply GzReadCP0.sret_mret in E as (-> & _). reflexivity. }
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    cbv zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
        pose proof (gz_avail_skip _ _ _ _ E2) as K2. cbn in K2.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3). exact K1.
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
      pose proof (gz_avail_skip _ _ _ _ E2) as K2. cbn in K2.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn. destruct (gz_out g2) as [[bo oo]|]; cbn; rewrite K2; exact K1.
  Qed.

  Lemma gz_decomp_loop_skip : forall fuel had ret acc g gh r gh',
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = MRet (r, gh') -> gz_skip (snd r) = gz_skip g.
  Proof using Type.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : gz_skip g1 = gz_skip g).
    { destruct (gz_avail_in g =? 0).
      - exact (gz_avail_skip _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
      destruct (gz_again g1 =? 0); [rewrite (gz_error_h_skip _ _ _ _ _ _ E2); exact K1|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact K1. }
    destruct (gz_strm g1) as [| |z st]; [apply GzReadCP0.sret_mret in H as (-> & _); exact K1 | apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & _ & H). cbv zeta in H.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
         cbn; rewrite (gz_error_h_skip _ _ _ _ _ _ E3); cbn; exact K1);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K1);
    try (rewrite (IH _ _ _ _ _ _ _ H); cbn; exact K1).
  Qed.

  Lemma gz_decomp_skip : forall fuel g tgt n gh r gh', gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof using Type.
    intros fuel g tgt n gh r gh' H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (gz_decomp_loop_skip _ _ _ _ _ _ _ _ E1) as K. cbn in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn;
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact K.
  Qed.
End SkipKeep.

Section FetchSkip.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_fetch_loop_skip : forall c fuel g gh r gh',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof using Type.
    intros c. induction fuel as [|f IH]; intros g gh r gh' H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      pose proof (gz_look_skip garb g gh (rc, g1) gh1 E1) as K. cbn [snd] in K.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (gz_load_skip garb _ _ _ _ _ E1) as K. cbn in K.
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
          pose proof (gz_decomp_skip garb c g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 E1) as K. cbn [snd] in K.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
        * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn [snd]. exact (gz_error_h_skip garb _ _ _ _ _ _ E1).
  Qed.

  Lemma gz_fetch_m_skip : forall c fuel g gh r gh',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof using Type.
    intros c fuel g gh r gh' H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    exact (gz_fetch_loop_skip c fuel g gh r gh' H).
  Qed.
End FetchSkip.

Lemma gz_error_m_pos : forall g e m a, gz_pos (gz_error_m g e m a) = gz_pos g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Section PosKeep.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_h_pos : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') -> gz_pos g' = gz_pos g.
  Proof using Type. intros g e m gh g' gh' H. destruct (gz_error_h_shape hk g e m gh g' gh' H) as (a & ->). apply gz_error_m_pos. Qed.

  Lemma gz_load_pos : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn. rewrite (gz_error_h_pos _ _ _ _ _ _ E4). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. rewrite (gz_error_h_pos _ _ _ _ _ _ E4). reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma gz_avail_pos : forall g gh r gh', gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros g gh r gh' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (gz_load_pos _ _ _ _ _ E1) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.

  Lemma gz_look_pos : forall g gh r gh', gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros g gh r gh' H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    assert (K1 : gz_pos g1 = gz_pos g).
    { unfold gz_look_alloc in E1. destruct (negb (gz_size g =? 0)).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
      - apply GzReadCP0.sbind_mret in E1 as (ri & s2 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (ro & s3 & _ & E1).
        destruct ri as [[bi fi]|], ro as [[bo fo]|].
        + apply GzReadCP0.sbind_mret in E1 as ([ost zr] & s4 & _ & E1). destruct ost.
          * apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
          * apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
            apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
            injection E as _ ->. rewrite (gz_error_h_pos _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_pos _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_pos _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_pos _ _ _ _ _ _ E7). reflexivity. }
    assert (RS : forall g2 s g3 s', gz_inf_reset hk g2 s = MRet (g3, s') -> gz_pos g3 = gz_pos g2).
    { intros g2 s g3 s' E. unfold gz_inf_reset in E. destruct (gz_strm g2) as [| |z st].
      1, 2: apply GzReadCP0.sret_mret in E as (-> & _); reflexivity.
      apply GzReadCP0.sbind_mret in E as ([[st' z'] x] & s1 & _ & E). apply GzReadCP0.sret_mret in E as (-> & _). reflexivity. }
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    cbv zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
        pose proof (gz_avail_pos _ _ _ _ E2) as K2. cbn in K2.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3). exact K1.
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
      pose proof (gz_avail_pos _ _ _ _ E2) as K2. cbn in K2.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn. destruct (gz_out g2) as [[bo oo]|]; cbn; rewrite K2; exact K1.
  Qed.

  Lemma gz_decomp_loop_pos : forall fuel had ret acc g gh r gh',
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = MRet (r, gh') -> gz_pos (snd r) = gz_pos g.
  Proof using Type.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : gz_pos g1 = gz_pos g).
    { destruct (gz_avail_in g =? 0).
      - exact (gz_avail_pos _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
      destruct (gz_again g1 =? 0); [rewrite (gz_error_h_pos _ _ _ _ _ _ E2); exact K1|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact K1. }
    destruct (gz_strm g1) as [| |z st]; [apply GzReadCP0.sret_mret in H as (-> & _); exact K1 | apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & _ & H). cbv zeta in H.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
         cbn; rewrite (gz_error_h_pos _ _ _ _ _ _ E3); cbn; exact K1);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K1);
    try (rewrite (IH _ _ _ _ _ _ _ H); cbn; exact K1).
  Qed.

  Lemma gz_decomp_pos : forall fuel g tgt n gh r gh', gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros fuel g tgt n gh r gh' H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (gz_decomp_loop_pos _ _ _ _ _ _ _ _ E1) as K. cbn in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn;
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact K.
  Qed.
End PosKeep.

Section FetchPos.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_fetch_loop_pos : forall c fuel g gh r gh',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros c. induction fuel as [|f IH]; intros g gh r gh' H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      pose proof (gz_look_pos garb g gh (rc, g1) gh1 E1) as K. cbn [snd] in K.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (gz_load_pos garb _ _ _ _ _ E1) as K. cbn in K.
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
          pose proof (gz_decomp_pos garb c g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 E1) as K. cbn [snd] in K.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
        * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn [snd]. exact (gz_error_h_pos garb _ _ _ _ _ _ E1).
  Qed.

  Lemma gz_fetch_m_pos : forall c fuel g gh r gh',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof using Type.
    intros c fuel g gh r gh' H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    exact (gz_fetch_loop_pos c fuel g gh r gh' H).
  Qed.
End FetchPos.

 
Lemma fetch_m_keep : forall f g gh r gh',
  gzgets_sitePSU_kit.fetch_m f g (ZHooksS.hooksS ZHooksD.G0) gh = MRet (r, gh') ->
  gz_pos (snd r) = gz_pos g /\ gz_skip (snd r) = gz_skip g.
Proof.
  intros f g gh r gh' H. unfold gzgets_sitePSU_kit.fetch_m in H.
  split; [exact (gz_fetch_m_pos ZHooksD.G0 f f g gh r gh' H)| exact (gz_fetch_m_skip ZHooksD.G0 f f g gh r gh' H)].
Qed.
End FetchKeep.

 
 
 
Lemma iv_mn_any : forall W (m m' : mem), munch [] m m' -> munch W m m'.
Proof. intros W m m' H x _. apply H. exact I. Qed.

Lemma iv_dj1 : forall lo hi A n, A + n <= lo \/ hi <= A -> disjoint_from [(lo, hi)] A n.
Proof. intros lo hi A n H. cbn. split; [exact H| exact I]. Qed.

Lemma iv_out1 : forall lo hi x, ~ (lo <= x < hi) -> outside [(lo, hi)] x.
Proof. intros lo hi x H. cbn. split; [exact H| exact I]. Qed.

Ltac ivsz :=
  match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in
      replace (Z.of_nat (cells_size cs)) with v by (vm_compute; reflexivity)
  end.

Lemma iv_bytes_det : forall (m : mem) A (bs1 bs2 : list byte),
  bytes_at psegsUS m A bs1 -> bytes_at psegsUS m A bs2 -> length bs1 = length bs2 -> bs1 = bs2.
Proof.
  intros m A bs1 bs2 (_ & _ & H1) (_ & _ & H2) L. apply (nth_ext bs1 bs2 (Z_to_bv 8 0) (Z_to_bv 8 0) L).
  intros i Hi. assert (Hi2 : (i < length bs2)%nat) by lia.
  pose proof (H1 i Hi) as E1. pose proof (H2 i Hi2) as E2. rewrite E1 in E2.
  rewrite (nth_error_nth' bs1 (Z_to_bv 8 0) Hi) in E2. rewrite (nth_error_nth' bs2 (Z_to_bv 8 0) Hi2) in E2.
  injection E2 as E2. exact E2.
Qed.

Lemma iv_bytes_agree : forall (m m' : mem) A bs, bytes_at psegsUS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma iv_bytes_firstn : forall (m : mem) A bs k, bytes_at psegsUS m A bs -> bytes_at psegsUS m A (firstn k bs).
Proof.
  intros m A bs k H. rewrite <- (firstn_skipn k bs) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Lemma iv_app_eq_len : forall {A : Type} (l1 r1 l2 r2 : list A), l1 ++ r1 = l2 ++ r2 -> length l1 = length l2 ->
  l1 = l2 /\ r1 = r2.
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros r1 [|y l2] r2 E L; cbn in *; try discriminate; [split; [reflexivity| exact E]|].
  injection E as -> E. injection L as L. destruct (IH r1 l2 r2 E L) as [-> ->]. split; reflexivity.
Qed.

 
Lemma iv_cells_past : forall g v pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = firstn 17 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    ++ GzStateP.c4 (gz_past g) :: skipn 18 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
  /\ GzStateP.gz_cells (gz_set_past v g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = firstn 17 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    ++ GzStateP.c4 v :: skipn 18 (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof. intros. split; reflexivity. Qed.

 
Lemma iv_past_recast : forall (m m' : mem) p g v pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2',
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m p (GzStateP.gz_cells g pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2') ->
  rw_cells psegsUS m' p (GzStateP.gz_cells (gz_set_past v g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m' p (GzStateP.gz_cells (gz_set_past v g) pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2').
Proof.
  intros m m' p g v pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2' H1 H2 H3.
  destruct (iv_cells_past g v pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) as [E1 F1].
  destruct (iv_cells_past g v pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2') as [E2 F2].
  set (C1 := GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  set (C2 := GzStateP.gz_cells g pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pad1' pad2' zr1' zr2') in *.
  pose proof H1 as [[W1 B1] _]. pose proof H2 as [[W2 B2] _].
  assert (EB : cells_bytes C1 = cells_bytes C2).
  { apply (iv_bytes_det m p _ _ B1 B2). rewrite !cells_bytes_length by assumption. reflexivity. }
  rewrite E1 in W1. rewrite E2 in W2. apply cells_wf_app in W1, W2. destruct W1 as [W1a W1b]. destruct W2 as [W2a W2b].
  rewrite E1, E2, !cells_bytes_app in EB. cbn [cells_bytes] in EB.
  apply iv_app_eq_len in EB as [EF ES]; [| rewrite !cells_bytes_length by assumption; reflexivity].
  apply app_inv_head in ES.
  eapply rw_cells_recast; [exact H3| | |].
  - rewrite F2. apply cells_wf_app. split; [exact W2a| exact W2b].
  - rewrite F1, F2, !cells_bytes_app. cbn [cells_bytes]. rewrite EF, ES. reflexivity.
  - reflexivity.
Qed.

 
Lemma iv_invw_consume : forall g n, GzReadSkipWS.INVW g -> 0 < n <= gz_have g -> GzReadSkipWS.INVW (GzGetsM.gz_x_consume n g).
Proof.
  intros g n ((RH & MS) & RW) Hn.
  destruct RH as (R1 & R2 & R3 & R4 & R5 & RR).
  refine (conj (conj (conj R1 (conj R2 (conj R3 (conj _ (conj _ RR))))) MS) RW).
  - change (gz_have (GzGetsM.gz_x_consume n g)) with (gz_have g - n). lia.
  - change (gz_have (GzGetsM.gz_x_consume n g)) with (gz_have g - n).
    change (gz_next (GzGetsM.gz_x_consume n g)) with (gz_next g + n).
    change (gz_size (GzGetsM.gz_x_consume n g)) with (gz_size g).
    intros H. destruct (R5 ltac:(lia)) as [N1 N2]. lia.
Qed.

Lemma iv_invw_past : forall g, GzReadSkipWS.INVW g -> GzReadSkipWS.INVW (gz_set_past 1 g).
Proof.
  intros g ((RH & MS) & RW).
  destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & RR).
  exact (conj (conj (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10
           (conj (or_intror eq_refl) RR))))))))))) MS) RW).
Qed.

Lemma iv_n32769 : Z.of_nat 32769 = 32769.
Proof. vm_compute. reflexivity. Qed.

Lemma iv_s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof. exact gzgets_sitePSU_factsRep.gfr_s64_id. Qed.

 
Lemma iv_cells_len : forall g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  cells_wf (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat /\ length pad2 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat.
Proof. intros. cbn in H. tauto. Qed.


 
 
 
Section Inv.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables (F : actxSU) (c : vmc) (LA : list block) (p len : Z).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word).
  Variable AG : DS -> PState -> mem -> list block -> gzst -> Prop.
  Variable M0 : mem.

  Hypothesis CREP : gzgets_sitePSU_facts.consume_rep_stmt.
  Hypothesis OUTB : gzgets_sitePSU_facts.out_bytes_stmt.
  Hypothesis AOK : suactx_ok F.
  Hypothesis LEN : 2 <= len <= 32769.
  Hypothesis PR : 0 < p /\ p + 248 <= ATOP.

  #[local] Notation SP := (ac_sp F - SU_DS_FRAME + -96).
  #[local] Notation LI := (gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0).

  Hypothesis AG_fetch : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LI acc g d st m LBL fc ->
    gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelW g (rcv, g') kept ->
    AG d' st' m' LBL' g'.
  Hypothesis AG_io : forall d st m m' LBL g lo hi,
    AG d st m LBL g -> SU_SC_IO <= lo -> lo <= hi -> hi <= SU_SC_IO + 32769 ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' -> AG d st m' LBL g.
  Hypothesis AG_state : forall d st m m' LBL g g',
    AG d st m LBL g -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    GzStateP.gzrep psegsUS drC irC m' (gzgets_sitePSU_kit.Lmap d LBL) p g' ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g -> AG d st m' LBL g'.

   
  Lemma iv_blk : forall (d : DS) st m LBL g errv, MemInvSUcNL hp F d st m c LA LBL errv ->
    GzStateP.gzrep psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g ->
    exists k, In k LBL /\ blk_addr k = p /\ 248 <= blk_size k /\ 0 < blk_addr k /\ blk_addr k + blk_size k <= ATOP
      /\ (blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k).
  Proof using Type.
    clear AOK LEN PR.
    intros d st m LBL g errv MI REP.
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k & Lk & Ak & Sk) & _).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as Ik.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Ik))
      as (R1 & _ & _ & R4 & R5).
    exists k. exact (conj Ik (conj Ak (conj Sk (conj R1 (conj R4 R5))))).
  Qed.

   
  Lemma iv_fp : forall (d : DS) st m LBL g errv, MemInvSUcNL hp F d st m c LA LBL errv ->
    GzStateP.gz_in_heap (gzgets_sitePSU_kit.Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    forall b k, In b (gz_blks g) -> gzgets_sitePSU_kit.Lmap d LBL b = Some k ->
      0 < blk_addr k /\ blk_addr k + blk_size k <= ATOP
      /\ (blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k).
  Proof using Type.
    clear AOK LEN PR.
    intros d st m LBL g errv MI (_ & INB & _) b k Hb Lk.
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    destruct (INB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
    rewrite <- app_assoc in Ik'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik') as (R1 & _ & _ & R4 & R5). exact (conj R1 (conj R4 R5)).
  Qed.

   
  Lemma iv_gzfp : forall (d : DS) st m LBL g errv a, MemInvSUcNL hp F d st m c LA LBL errv ->
    GzStateP.gzrep psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g ->
    GzStateP.gz_in_heap (gzgets_sitePSU_kit.Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    (p <= a < p + 248 \/ GzStateP.gz_blks_fp (gzgets_sitePSU_kit.Lmap d LBL) (gz_blks g) a) ->
    0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a).
  Proof using Type.
    clear AOK LEN PR.
    intros d st m LBL g errv a MI REP INH [Ha|(b & k & Hb & Lk & Hr)].
    - destruct (iv_blk d st m LBL g errv MI REP) as (k & _ & Ak & Sk & K1 & K4 & K5). lia.
    - destruct (iv_fp d st m LBL g errv MI INH b k Hb Lk) as (K1 & K4 & K5). lia.
  Qed.

   
  Lemma iv_io_wr : forall (d : DS) st m LBL errv, MemInvSUcNL hp F d st m c LA LBL errv -> wr_at psegsUS m SU_SC_IO 32769.
  Proof using Type.
    clear AOK LEN PR.
    intros d st m LBL errv MI.
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((io & [_ WR]) & _) & _).
    replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in WR by (vm_compute; reflexivity). exact WR.
  Qed.


   
  Lemma iv_out : forall acc g (d : DS) st m LBL fc pa ma ia oa,
    LI acc g d st m LBL fc -> GzStateP.gzrest psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa ->
    0 < gz_have g ->
    bytes_at psegsUS m (oa + gz_next g) (to_bytes (GzGetsM.gz_x_avail g))
    /\ Z.of_nat (length (GzGetsM.gz_x_avail g)) = gz_have g
    /\ Forall (fun b => 0 <= b < 256) (GzGetsM.gz_x_avail g)
    /\ 0 <= gz_next g /\ 0 < oa /\ oa + gz_next g + gz_have g <= ATOP
    /\ (oa + gz_next g + gz_have g <= AddrUS.img_lo \/ AddrUS.img_hi <= oa).
  Proof using OUTB.
    intros acc g d st m LBL fc pa ma ia oa HI Hrest Hh.
    destruct HI as (MI & _ & _ & _ & _ & _ & REP & INH & MD & INV & _).
    destruct INV as ((RH & _) & _).
    pose proof RH as (_ & _ & SZ & _ & HNX & _).
    destruct (HNX Hh) as [NX0 NXH].
    pose proof REP as (pa' & ma' & ia' & oa' & nx' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pd1 & pd2 & zz1 & zz2
                       & _ & _ & _ & _ & _ & _ & Hr & _).
    assert (S0 : 0 < gz_size g) by (destruct SZ as [(S0 & _)|(S0 & _)]; lia).
    assert (BUF : GzStateP.gz_bufs g = true).
    { unfold GzStateP.gz_bufs. destruct (Z.eqb_spec (gz_size g) 0); [lia| reflexivity]. }
    destruct (OUTB m _ p g pa ma ia oa Hrest MD Hh BUF RH Hr) as (BA & LN & FB).
    destruct SZ as [(S1 & _)|(_ & bi & ii & bo & oo & EI & LI1 & EO & LO)]; [lia|].
    destruct Hrest as (_ & _ & _ & HBUF & _). destruct (HBUF BUF) as [_ HO].
    unfold GzStateP.buf_ok in HO. rewrite EO in HO. destruct HO as ((ko & Lko & Ako & Sko) & _).
    assert (IB : In bo (gz_blks g)).
    { change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g). right. exact (GzStateP.in_owned_out g bo oo EO). }
    destruct (iv_fp d st m LBL g _ MI INH bo ko IB Lko) as (K1 & K4 & K5).
    split; [exact BA|]. split; [exact LN|]. split; [exact FB|]. lia.
  Qed.

                                             
  Lemma li_rd : forall acc g d st m m1 m2 LBL fc n (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    LI acc g d st m LBL fc ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrest psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa ->
    0 < gz_have g -> 0 < n <= gz_have g -> Z.of_nat (length acc) + n <= len - 1 ->
    bytes_at psegsUS m (oa + gz_next g) (to_bytes (GzGetsM.gz_x_avail g))
    /\ Forall (fun b => 0 <= b < 256) (GzGetsM.gz_x_avail g)
    /\ Z.of_nat (length (GzGetsM.gz_x_avail g)) = gz_have g
    /\ 0 < oa + gz_next g /\ oa + gz_next g + gz_have g < 2^64
    /\ (Frame.munch [] m m1 -> Frame.wmono psegsUS m m1 ->
        bytes_at psegsUS m1 (oa + gz_next g) (to_bytes (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)))
        /\ (exists junk, rw_cells psegsUS m1 (SU_SC_IO + Z.of_nat (length acc)) [CB (Z.to_nat n) junk])
        /\ (oa + gz_next g + n <= SU_SC_IO + Z.of_nat (length acc) \/ SU_SC_IO + Z.of_nat (length acc) + n <= oa + gz_next g)
        /\ (Frame.munch [(SU_SC_IO + Z.of_nat (length acc), SU_SC_IO + Z.of_nat (length acc) + n)] m1 m2 ->
            Frame.wmono psegsUS m1 m2 ->
            rw_cells psegsUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))).
  Proof using OUTB LEN PR.
    intros acc g d st m m1 m2 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HI Hc Hrest Hh Hn Hacc.
    pose proof iv_n32769 as N32.
    destruct (iv_out acc g d st m LBL fc pa ma ia oa HI Hrest Hh) as (BA & LN & FB & NX0 & OA & OE & OI).
    pose proof HI as (MI & _ & _ & _ & _ & _ & REP & _ & _ & _ & _ & _ & _ & _ & (junk & IOC) & _).
    destruct (iv_blk d st m LBL g _ MI REP) as (k & _ & Ak & Sk & K1 & K4 & K5).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    split; [exact BA|]. split; [exact FB|]. split; [exact LN|]. split; [lia|]. split; [lia|].
    intros MU1 WM1. unfold SU_SC_IO in *.
    split.
    { replace (to_bytes (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g))) with (firstn (Z.to_nat n) (to_bytes (GzGetsM.gz_x_avail g)))
        by (unfold to_bytes; apply firstn_map).
      eapply bytes_at_transport; [exact (iv_bytes_firstn m _ _ (Z.to_nat n) BA)| exact MU1| exact I]. }
    split.
    { destruct IOC as [[W B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. apply bytes_at_app in B.
      destruct B as [_ B2]. cbn [cells_wf cell_wf] in W. destruct W as (_ & LJ & _).
      unfold to_bytes in B2. rewrite length_map in B2.
      exists (firstn (Z.to_nat n) junk). apply rw_cells_of_parts.
      - cbn. rewrite length_firstn. split; [lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r.
        eapply bytes_at_transport; [exact (iv_bytes_firstn m _ _ (Z.to_nat n) B2)| exact MU1| exact I].
      - pose proof (iv_io_wr d st m LBL _ MI) as WR. unfold SU_SC_IO in WR.
        pose proof (Frame.wr_at_transport psegsUS m m1 _ _ WR WM1) as WR1.
        cbn [cells_size csize]. rewrite Nat.add_0_r.
        apply (wr_at_sub psegsUS m1 _ _ _ _ WR1); lia. }
    split; [lia|].
    intros MU2 WM2.
    assert (Hc1 : rw_cells psegsUS m1 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (eapply rw_cells_transport; [exact Hc| exact MU1| exact WM1| exact I]).
    eapply rw_cells_transport; [exact Hc1| exact MU2| exact WM2|]. apply iv_dj1. ivsz. lia.
  Qed.

                                    
  Lemma li_cc : forall acc g d st m m1 m2 m3 LBL fc n (pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    LI acc g d st m LBL fc ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrest psegsUS drC irC m (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa ->
    0 < n <= gz_have g -> Z.of_nat (length acc) + n <= len - 1 ->
    Frame.munch [] m m1 -> Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    Frame.munch [(SU_SC_IO + Z.of_nat (length acc), SU_SC_IO + Z.of_nat (length acc) + n)] m1 m2 ->
    Frame.wmono psegsUS m1 m2 -> mem_inv psegsUS m2 ->
    rw_cells psegsUS m2 (SU_SC_IO + Z.of_nat (length acc))
      [CB (Z.to_nat n) (to_bytes (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)))] ->
    Frame.munch [(p, p + 248)] m2 m3 -> Frame.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
    rw_cells psegsUS m3 p
      (GzStateP.gz_cells (GzGetsM.gz_x_consume n g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    LI (acc ++ firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)) (GzGetsM.gz_x_consume n g) d st m3 LBL fc.
  Proof using CREP OUTB AOK LEN PR AG_io AG_state.
    intros acc g d st m m1 m2 m3 LBL fc n pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2
      HI Hc Hrest Hn Hacc MU1 WM1 MI1h MU2 WM2 MI2h CUR MU3 WM3 MI3h Hc3.
    pose proof iv_n32769 as N32.
    destruct (iv_out acc g d st m LBL fc pa ma ia oa HI Hrest ltac:(lia)) as (BA & LN & FB & NX0 & OA & OE & OI).
    destruct HI as (MI & LR & ND & IDS & FR12 & LOC & REP & INH & MD & INV & HC & LOW & BND & F2S & (junk & IOC) & M0C
                    & FA & FRM & WQ0 & SZ0 & AGH).
    destruct (iv_blk d st m LBL g _ MI REP) as (k & Ik & Ak & Sk & K1 & K4 & K5).
    pose proof REP as (pa' & ma' & ia' & oa' & nx'' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pd1 & pd2 & zz1 & zz2
                       & Hs & _ & _ & _ & _ & _ & Hr & _ & Hb & _ & Hap).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in AROOM, AAB.
    set (cur := SU_SC_IO + Z.of_nat (length acc)) in *.
    assert (CR : AddrUS.d_sc_io <= cur /\ cur + n <= AddrUS.d_sc_io + 32769) by (unfold cur, SU_SC_IO; lia).
    assert (MU1' : forall W, munch W m m1) by (intros W; exact (iv_mn_any W m m1 MU1)).
     
    pose proof (gzgets_sitePSU_factsFrame.io_minv hp F d st m m1 c LA LBL _ SU_SC_IO SU_SC_IO AOK MI ltac:(lia) ltac:(lia)
                  ltac:(unfold SU_SC_IO; lia) (MU1' _) WM1 MI1h) as MI1.
    pose proof (gzgets_sitePSU_factsFrame.io_minv hp F d st m1 m2 c LA LBL _ cur (cur + n) AOK MI1 ltac:(unfold SU_SC_IO in *; lia)
                  ltac:(lia) ltac:(unfold SU_SC_IO in *; lia) MU2 WM2 MI2h) as MI2.
    pose proof (gzgets_sitePSU_factsFrame.state_minv hp F d st m2 m3 c LA LBL _ k p AOK MI2 Ik Ak Sk MU3 WM3 MI3h) as MI3.
     
    assert (OUTIO : forall a, (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) -> 0 <= a < 2^64 -> m2 (wa a) = m (wa a)).
    { intros a Ha Hb0. rewrite (MU2 (wa a)) by (rewrite wa_unsigned by lia; apply iv_out1; unfold SU_SC_IO in *; lia).
      apply MU1. exact I. }
     
    assert (Hc2 : rw_cells psegsUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply rw_cells_transport; [| exact MU2| exact WM2|].
      - eapply rw_cells_transport; [exact Hc| exact MU1| exact WM1| exact I].
      - apply iv_dj1. ivsz. unfold SU_SC_IO in *. lia. }
    assert (WM02 : wmono psegsUS m m2) by exact (wmono_trans psegsUS m m1 m2 WM1 WM2).
    assert (Hrest2 : GzStateP.gzrest psegsUS drC irC m2 (gzgets_sitePSU_kit.Lmap d LBL) p g pa ma ia oa).
    { eapply GzStateP.gzrest_munch; [exact GzReadFrameHU.gz_defrepC_heap_frame| exact GzReadFrameHU.gz_infrepC_heap_frame
                                    | exact Hrest| exact Hap| exact WM02|].
      intros a Ha _. apply OUTIO.
      - destruct Ha as [Ha|(b & k' & Hb' & Lk' & Hr')]; [lia|].
        assert (Hb2 : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g); right; exact Hb').
        destruct (iv_fp d st m LBL g _ MI INH b k' Hb2 Lk') as (Q1 & Q4 & Q5). lia.
      - destruct Ha as [Ha|(b & k' & Hb' & Lk' & Hr')]; [lia|].
        assert (Hb2 : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateP.gz_owned g); right; exact Hb').
        destruct (iv_fp d st m LBL g _ MI INH b k' Hb2 Lk') as (Q1 & Q4 & Q5). lia. }
    pose proof Hc as [[HWF _] _]. destruct (iv_cells_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HWF) as (L1 & L2 & L3 & L4).
    pose proof (CREP m2 m3 _ p g n pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2 Hs Hc2 L1 L2 L3 L4 Hr Hrest2
                  Hb MD Hap Hn MU3 WM3 Hc3) as REP3.
     
    assert (LF : length (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)) = Z.to_nat n) by (rewrite length_firstn; lia).
    pose proof IOC as [[IW IB] _]. cbn [cells_bytes cbytes] in IB. rewrite app_nil_r in IB. apply bytes_at_app in IB.
    destruct IB as [IB1 _]. cbn [cells_wf cell_wf] in IW. unfold to_bytes in IW. rewrite length_map in IW. destruct IW as (_ & LJ & _).
    assert (LAC : (length acc + Z.to_nat n <= 32769)%nat) by lia.
    unfold gzgets_sitePSU_loop.LI0.
    split; [exact MI3|]. split; [exact LR|]. split; [exact ND|]. split; [exact IDS|].
    split.
    { eapply rw_cells_transport; [| exact MU3| exact WM3|].
      - eapply rw_cells_transport; [| exact MU2| exact WM2|].
        + eapply rw_cells_transport; [exact FR12| exact MU1| exact WM1| exact I].
        + apply iv_dj1. ivsz. unfold SU_SC_IO, SU_DS_FRAME in *. lia.
      - apply iv_dj1. ivsz. unfold SU_DS_FRAME in *. lia. }
    split.
    { pose proof (gzgets_sitePSU_factsFrame.locale_keep hp F d st m m1 c LA LBL _ SU_SC_IO SU_SC_IO AOK MI LOC
                    ltac:(left; lia) (MU1' _) WM1) as LOC1.
      pose proof (gzgets_sitePSU_factsFrame.locale_keep hp F d st m1 m2 c LA LBL _ cur (cur + n) AOK MI1 LOC1
                    ltac:(left; unfold SU_SC_IO in *; lia) MU2 WM2) as LOC2.
      exact (gzgets_sitePSU_factsFrame.locale_keep hp F d st m2 m3 c LA LBL _ p (p + 248) AOK MI2 LOC2
               ltac:(right; left; exists k; split; [exact Ik| lia]) MU3 WM3). }
    split; [exact REP3|]. split; [exact INH|]. split; [exact MD|].
    split; [exact (iv_invw_consume g n INV Hn)|]. split; [exact HC|].
    assert (E64 : SysState.s64 (gz_pos g + n) = gz_pos g + n).
    { apply iv_s64_id. unfold GzBoundS.gz_lowU, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *. destruct LOW as [LW1 LW2].
      pose proof Hr as (HU & _). unfold gz_u32 in HU. lia. }
    split.
    { unfold GzBoundS.gz_lowU in *. destruct LOW as [LW1 LW2].
      change (gz_skip (GzGetsM.gz_x_consume n g)) with (gz_skip g).
      change (gz_pos (GzGetsM.gz_x_consume n g)) with (SysState.s64 (gz_pos g + n)).
      change (gz_have (GzGetsM.gz_x_consume n g)) with (gz_have g - n). rewrite E64. lia. }
    split.
    { change (gz_skip (GzGetsM.gz_x_consume n g)) with (gz_skip g).
      change (gz_pos (GzGetsM.gz_x_consume n g)) with (SysState.s64 (gz_pos g + n)). rewrite E64.
      rewrite length_app, LF. unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *. lia. }
    split; [exact F2S|].
    split.
    { assert (ECUR : cur = AddrUS.d_sc_io + Z.of_nat (length acc)) by reflexivity.
       
      pose proof (iv_io_wr d st m3 LBL _ MI3) as WR3.
      pose proof MI3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((io3 & IO3) & _) & _).
      pose proof (stk_of_rw_cells psegsUS m3 _ _ IO3) as ST3.
      replace (Z.of_nat (cells_size [CB 32769 io3])) with 32769 in ST3 by (vm_compute; reflexivity).
      destruct (stk_split psegsUS m3 SU_SC_IO (cur + n) (SU_SC_IO + 32769) ST3 ltac:(unfold SU_SC_IO in *; lia)) as [_ ST3b].
      destruct (stk_bytes psegsUS m3 _ _ ST3b ltac:(unfold SU_SC_IO in *; lia)) as (bs & Lbs & Bbs).
      exists bs.
      replace (length (acc ++ firstn (Z.to_nat n) (GzGetsM.gz_x_avail g))) with (length acc + Z.to_nat n)%nat
        by (rewrite length_app, LF; reflexivity).
      replace (to_bytes (acc ++ firstn (Z.to_nat n) (GzGetsM.gz_x_avail g)))
        with (to_bytes acc ++ to_bytes (firstn (Z.to_nat n) (GzGetsM.gz_x_avail g))) by (unfold to_bytes; rewrite map_app; reflexivity).
      apply rw_cells_of_parts.
      - split; [|split; [|exact I]]; cbn [cell_wf].
        + unfold to_bytes. rewrite length_app, !length_map, LF. reflexivity.
        + rewrite Lbs.
          first [solve [clear - Hn Hacc CR ECUR N32 LEN; unfold SU_SC_IO in *; lia] | (unfold SU_SC_IO in *; lia)].
      - cbn [cells_bytes cbytes]. rewrite app_nil_r, <- app_assoc. apply bytes_at_app. split.
        + eapply bytes_at_transport; [| exact MU3|].
          * eapply bytes_at_transport; [| exact MU2|].
            -- eapply bytes_at_transport; [exact IB1| exact MU1| exact I].
            -- apply iv_dj1. unfold to_bytes. rewrite length_map. lia.
          * apply iv_dj1. unfold to_bytes. rewrite length_map. unfold SU_SC_IO in *. lia.
        + apply bytes_at_app. split.
          * match goal with |- bytes_at _ _ ?A _ => replace A with cur by (unfold to_bytes; rewrite length_map; reflexivity) end.
            destruct CUR as [[_ CB2] _]. cbn [cells_bytes cbytes] in CB2. rewrite app_nil_r in CB2.
            eapply bytes_at_transport; [exact CB2| exact MU3|]. apply iv_dj1. unfold to_bytes. rewrite length_map, LF.
            first [solve [clear - ECUR Hn Hacc CR N32 LEN; unfold SU_SC_IO in *; lia] | (unfold SU_SC_IO in *; lia)].
          * match goal with |- bytes_at _ _ ?A _ => replace A with (cur + n)
              by (unfold to_bytes; rewrite !length_map, LF;
                  first [solve [clear - ECUR Hn; unfold SU_SC_IO in *; lia] | (unfold SU_SC_IO in *; lia)]) end.
            exact Bbs.
      - cbn [cells_size csize]. replace (Z.of_nat (length acc + Z.to_nat n + (32769 - (length acc + Z.to_nat n) + 0))) with 32769
          by (first [solve [clear - Hn Hacc N32 LEN; lia] | lia]). exact WR3. }
    split.
    { intros E. exfalso. apply (f_equal (@length Z)) in E. rewrite length_app, LF in E. cbn in E. lia. }
    split.
    { apply Forall_app. split; [exact FA|]. rewrite <- (firstn_skipn (Z.to_nat n) (GzGetsM.gz_x_avail g)) in FB.
      apply Forall_app in FB. exact (proj1 FB). }
    split; [exact FRM|].
    split; [exact WQ0|]. split; [exact SZ0|].
    pose proof (AG_io d st m m1 LBL g SU_SC_IO SU_SC_IO AGH ltac:(lia) ltac:(lia) ltac:(unfold SU_SC_IO; lia) (MU1' _) WM1) as AG1.
    pose proof (AG_io d st m1 m2 LBL g cur (cur + n) AG1 ltac:(unfold SU_SC_IO in *; lia) ltac:(lia)
                  ltac:(unfold SU_SC_IO in *; lia) MU2 WM2) as AG2.
    exact (AG_state d st m2 m3 LBL g _ AG2 MU3 WM3 REP3 eq_refl eq_refl).
  Qed.


   
  Lemma li_past : forall acc g d st m m' LBL fc (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    LI acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 ->
    rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' -> mem_inv psegsUS m' ->
    rw_cells psegsUS m' p (GzStateP.gz_cells (gz_set_past 1 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    LI acc (gz_set_past 1 g) d st m' LBL fc.
  Proof using AOK LEN PR AG_state.
    intros acc g d st m m' LBL fc pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 HI Hacc Hc MU WM MIh Hc'.
    pose proof iv_n32769 as N32.
    destruct HI as (MI & LR & ND & IDS & FR12 & LOC & REP & INH & MD & INV & HC & LOW & BND & F2S & (junk & IOC) & M0C
                    & FA & FRM & WQ0 & SZ0 & AGH).
    destruct (iv_blk d st m LBL g _ MI REP) as (k & Ik & Ak & Sk & K1 & K4 & K5).
    pose proof REP as (pa' & ma' & ia' & oa' & nx' & st0' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pd1 & pd2 & zz1 & zz2
                       & Hs & Hcl & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in AROOM, AAB.
    pose proof (gzgets_sitePSU_factsFrame.state_minv hp F d st m m' c LA LBL _ k p AOK MI Ik Ak Sk MU WM MIh) as MI'.
    pose proof (iv_past_recast m m' p g 1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                  pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pd1 pd2 zz1 zz2 Hc Hcl Hc') as Hcl'.
    assert (AZ : forall x, p + 136 <= x < p + 248 -> mrd psegsUS m' (wa x) = mrd psegsUS m (wa x)).
    { pose proof (gzgets_sitePSU_factsRep.gfr_tail_bytes m p g pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pd1 pd2 zz1 zz2
                    Hcl) as (_ & _ & T1).
      pose proof (gzgets_sitePSU_factsRep.gfr_tail_bytes m' p _ pa' ma' ia' oa' nx' st0' jk' hw' ef' rs' fn' ni' no' ao' pd1 pd2 zz1 zz2
                    Hcl') as (_ & _ & T2).
      change (gzgets_sitePSU_factsRep.gfr_tail (gz_set_past 1 g) ia' oa' ni' no' ao' zz1 zz2)
        with (gzgets_sitePSU_factsRep.gfr_tail g ia' oa' ni' no' ao' zz1 zz2) in T2.
      assert (Lt : length (cells_bytes (gzgets_sitePSU_factsRep.gfr_tail g ia' oa' ni' no' ao' zz1 zz2)) = 112%nat).
      { rewrite cells_bytes_length by (cbn [gzgets_sitePSU_factsRep.gfr_tail cells_wf cell_wf GzStateP.c8 GzStateP.c4]; tauto).
        reflexivity. }
      intros x Hx. replace x with (p + 136 + Z.of_nat (Z.to_nat (x - (p + 136)))) by lia.
      rewrite (T1 (Z.to_nat (x - (p + 136)))) by lia. rewrite (T2 (Z.to_nat (x - (p + 136)))) by lia. reflexivity. }
    pose proof (gzgets_sitePSU_factsRep.gfr_gzrest_state m m' _ p (gz_set_past 1 g) pa' ma' ia' oa' Hrest Hap MU WM AZ) as Hrest'.
    assert (REP' : GzStateP.gzrep psegsUS drC irC m' (gzgets_sitePSU_kit.Lmap d LBL) p (gz_set_past 1 g)).
    { exists pa', ma', ia', oa', nx', st0', jk', hw', ef', rs', fn', ni', no', ao', pd1, pd2, zz1, zz2.
      split; [exact Hs|]. split; [exact Hcl'|].
      split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
      split.
      { assert (V1 : gz_s32 1) by (unfold gz_s32; lia). revert Hr V1. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. clear. tauto. }
      split; [exact Hrest'|]. split; [exact Hb|]. split; [exact Hm|]. exact Hap. }
    unfold gzgets_sitePSU_loop.LI0.
    split; [exact MI'|]. split; [exact LR|]. split; [exact ND|]. split; [exact IDS|].
    split.
    { eapply rw_cells_transport; [exact FR12| exact MU| exact WM|]. apply iv_dj1. ivsz. unfold SU_DS_FRAME in *. lia. }
    split.
    { exact (gzgets_sitePSU_factsFrame.locale_keep hp F d st m m' c LA LBL _ p (p + 248) AOK MI LOC
               ltac:(right; left; exists k; split; [exact Ik| lia]) MU WM). }
    split; [exact REP'|]. split; [exact INH|]. split; [exact MD|].
    split; [exact (iv_invw_past g INV)|]. split; [exact HC|]. split; [exact LOW|]. split; [exact BND|].
    split; [exact F2S|].
    split.
    { exists junk. eapply rw_cells_transport; [exact IOC| exact MU| exact WM|]. apply iv_dj1.
      cbn [cells_size csize]. unfold SU_SC_IO. lia. }
    split.
    { intros E a Ha. unfold SU_SC_IO in Ha.
      rewrite (MU (wa a)) by (rewrite wa_unsigned by lia; apply iv_out1; lia). exact (M0C E a ltac:(unfold SU_SC_IO; lia)). }
    split; [exact FA|]. split; [exact FRM|]. split; [exact WQ0|]. split; [exact SZ0|].
    exact (AG_state d st m m' LBL g _ AGH MU WM REP' eq_refl eq_refl).
  Qed.

   
  Lemma li_fetch : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LI acc g d st m LBL fc -> Z.of_nat (length acc) <= len - 1 -> gz_have g = 0 ->
    gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    gzgets_sitePSU_loop.PDR g (rcv, g') kept -> gzgets_sitePSU_loop.FK g g' m m' ->
    LI acc g' d' st' m' LBL' fc'.
  Proof using LEN PR AG_fetch.
    intros acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI Hacc H0 FP PK FKh.
    pose proof iv_n32769 as N32.
    pose proof FP as (MI' & PRS & MAG & FRM' & ND' & IDS' & LR' & _ & _ & _ & REP' & RH' & WQ' & UI' & HC' & MSG' & WB' & INH'
                      & F2S' & _).
    destruct PK as (RRW & _).
    destruct FKh as (PS & SK & IOK).
    pose proof HI as (MI & LR & ND & IDS & FR12 & LOC & REP & INH & MD & INV & HC & LOW & BND & F2S & (junk & IOC) & M0C
                      & FA & FRM & WQ0 & SZ0 & AGH).
    unfold gzgets_sitePSU_loop.LI0.
    split; [exact MI'|]. split; [exact LR'|]. split; [exact ND'|]. split; [exact IDS'|].
    split.
    { eapply DrvAgree.rw_cells_magree; [exact MAG| exact FR12|]. intros a Ha. cbv beta. destruct Ha as [Ha _]. exact Ha. }
    split.
    { apply (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F (winArmSU F)) m m'); [exact PRS| |exact LOC].
      intros a Ha. unfold ExitKitUS.locale_tlsSU, RATP in Ha. unfold pclientSU. right. right.
      unfold PRELRO_LO, GLOBALS_TOP, plib_wSU, PLIB_W_LO, PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP.
      split; [lia|]. intros HH. lia. }
    split; [exact REP'|]. split; [exact INH'|]. split; [exact (proj1 RH')|].
    split; [exact (conj (conj RH' MSG') (conj WB' (conj WQ' UI')))|]. split; [exact HC'|].
    split.
    { unfold GzBoundS.gz_lowU in *. pose proof RH' as (_ & _ & _ & HV' & _). destruct LOW as [LW1 LW2]. rewrite PS, SK. lia. }
    split; [rewrite PS, SK; exact BND|].
    split; [exact F2S'|].
    split.
    { exists junk. destruct IOC as [[W B] _]. apply rw_cells_of_parts; [exact W| |].
      - apply (iv_bytes_agree m m' _ _ B). intros a Ha. apply IOK.
        rewrite cells_bytes_length in Ha by exact W. cbn [cells_size csize] in Ha. lia.
      - cbn [cells_size csize]. replace (Z.of_nat (length acc + (32769 - length acc + 0))) with 32769 by lia.
        exact (iv_io_wr d' st' m' LBL' _ MI'). }
    split.
    { intros E a Ha. rewrite (IOK a Ha). exact (M0C E a Ha). }
    split; [exact FA|]. split; [exact FRM'|].
    split.
    { intros z s0 E. pose proof (WQ' z s0 E) as Q. unfold GzReadCarS.wq in Q. exact Q. }
    split.
    { pose proof FP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (f0 & gh0 & E0) & _).
      exact (proj1 (GzReadSzPf.fetch_sz ZHooksD.G0 f0 f0 g SZ0 (GzReadSzPf.rhinv_want g (proj1 (proj1 INV))) _ _ _ E0)). }
    exact (AG_fetch acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI FP RRW).
  Qed.

   
  Lemma fk_h : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LI acc g d st m LBL fc -> gz_have g = 0 ->
    gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    gzgets_sitePSU_loop.PDR g (rcv, g') kept -> gzgets_sitePSU_loop.FK g g' m m'.
  Proof using Type.
    clear AOK LEN PR.
    intros acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI H0 FP PK.
    destruct HI as (MI & _ & _ & _ & _ & _ & REP & INH & _).
    pose proof FP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RUN & CP & _).
    destruct RUN as (f0 & gh' & E).
    destruct (FetchKeep.fetch_m_keep f0 g _ _ _ E) as [PS SK]. cbn [snd] in PS, SK.
    split; [exact PS|]. split; [exact SK|].
    intros a Ha.
    destruct CP as ((_ & _ & _ & _ & _ & RP & _) & _).
    assert (RA : 0 <= a < 2^64) by (unfold SU_SC_IO in Ha; lia).
    refine (proj1 (GzCallConcU.gzc_rpres_clientU _ _ _ m m' a RP RA _ _)).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr. right. left. unfold SU_SC_IO in Ha.
      unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. split; [lia|]. intros HH. lia.
    - intros HH. cbv beta in HH. destruct HH as [[HX|HN]|HS].
      + assert (HX' : p <= a < p + 248 \/ GzStateP.gz_blks_fp (gzgets_sitePSU_kit.Lmap d LBL) (gz_blks g) a).
        { destruct HX as [HX|(b & k & Hb & _ & Lk & Hr)]; [left; exact HX| right; exists b, k; tauto]. }
        destruct (iv_gzfp d st m LBL g _ a MI REP INH HX') as [Q1 Q2]. unfold SU_SC_IO in Ha. lia.
      + unfold GzReadP.no_buf in HN. exact HN.
      + unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT in HS.
        rewrite unsigned_lit in HS by (unfold RATP; lia). unfold RATP, SU_SC_IO in *. lia.
  Qed.
End Inv.
