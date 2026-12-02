(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState SysStateBody StrError GzErrorS
  GzReadFuel GzReadRun GzReadCP0 GzPathS GzOpenM GzBoundS GzReadFacts GzReadRunPf GzReadFuelSPf GzReadF2Keep.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).

 
Section XhaveU.
   
  Definition xh_exit (bo : N) (oo : list Z) (r : Z * list Z * gzst) : gzst :=
    gz_set_have (Z.of_nat (length (snd (fst r)))) (gz_set_out (Some (bo, GzReadM.write_at oo 0 (snd (fst r)))) (snd r)).

  Definition gz_load_xhave_pre_stmt : Prop :=
    forall g bo oo gh, gz_out g = Some (bo, oo) ->
      GzReadM.gz_rhinv g -> gz_how g = COPY -> gz_have g = 0 -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g ->
      gz_avail_in g = 0 -> GzBoundS.gz_bndU g -> GzReadRun.gz_msgok g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
      exists r gh',
        GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk0
          (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) (2 * gz_size g) gh = MRet (r, gh')
        /\ GzReadM.gz_rhinv (xh_exit bo oo r) /\ GzReadRun.gz_wq (xh_exit bo oo r) /\ GzReadRun.gz_ui (xh_exit bo oo r)
        /\ gz_avail_in (xh_exit bo oo r) = 0 /\ GzReadRun.gz_msgok (xh_exit bo oo r)
        /\ gz_u32 (gz_have (xh_exit bo oo r)) /\ gz_posbound (xh_exit bo oo r)
        /\ Forall (fun b => 0 <= b < 256) (snd (fst r))
        /\ SysState.sys_wf (ZHooksS.gs_sys gh').

  Lemma gz_error_m_pos_skip : forall g e m a,
    gz_pos (gz_error_m g e m a) = gz_pos g /\ gz_skip (gz_error_m g e m a) = gz_skip g.
  Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; split; reflexivity. Qed.

  Lemma gz_error_h_pos_skip : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
    GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> gz_pos g' = gz_pos g /\ gz_skip g' = gz_skip g.
  Proof.
    intros G hk g e m s g' s' H.
    destruct (GzReadFacts.gz_error_h_shape G hk g e m s g' s' H) as (a & ->).
    exact (gz_error_m_pos_skip g e m a).
  Qed.

   
  Lemma gz_load_pos_skip : forall {G} (hk : ZHooksS.gzhooks G) g len s r s',
    GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g len s = MRet (r, s') ->
    gz_pos (snd r) = gz_pos g /\ gz_skip (snd r) = gz_skip g.
  Proof.
    intros G hk g len s r s' H. unfold GzReadM.gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & s2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & s3 & _ & H).
      destruct (e =? SysState.EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). split; reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          apply gz_error_h_pos_skip in E2 as (E2a & E2b). cbn. rewrite E2a, E2b. split; reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & s4 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        apply gz_error_h_pos_skip in E2 as (E2a & E2b). cbn. rewrite E2a, E2b. split; reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); split; reflexivity.
  Qed.

  Lemma gz_load_xhave_pre : gz_load_xhave_pre_stmt.
  Proof.
    intros g bo oo gh EO RH HC H0 WQ UI A0 ((LS & LP) & SB) MO SW.
    unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in SB.
    set (g0 := GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g).
    assert (RH0 : GzReadM.gz_rhinv g0) by exact (RP.rhinv_xfer0 g RH).
    pose proof RH as (_ & _ & R3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R15 & _).
    assert (SZ : 0 < gz_size g) by (destruct R3 as [(_ & _ & X) | (S0 & _)]; [rewrite EO in X; discriminate X | exact S0]).
    assert (L0 : 0 <= 2 * gz_size g) by lia.
    assert (MO0 : GzReadRun.gz_msgok g0) by exact MO.
    destruct (GzReadFuelSPf.runLd_ex _ _ _ _ _ _ gh
                (RP.gz_load_runLd2 ZHooksD.G0 g0 (2 * gz_size g) (gz_blks g0) L0 MO0 (GzReadM.gz_rhinv_path g0 RH0)
                   (Permutation_refl _)) SW)
      as ([[rc bytes] g1] & gh' & E & SW' & kept & (P1 & M1 & C1 & L1)).
    cbn [fst snd] in P1, M1, C1, L1.
    destruct C1 as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15).
    cbn [gz_self gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_strm gz_avail_in gz_next_in gz_have gz_next gz_how
         gz_direct gz_junk g0 GzReadM.gz_set_xfer gz_set_skip gz_set_x] in C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11,
      C12, C13, C14, C15.
    destruct (GzReadFacts.gz_load_m_keeps StrError.strerror_m _ _ g0 (2 * gz_size g) gh rc bytes g1 gh' E)
      as (_ & _ & _ & _ & _ & _ & K7).
    pose proof (K7 RH0) as RH1.
    destruct (gz_load_pos_skip hk0 g0 (2 * gz_size g) gh (rc, bytes, g1) gh' E) as (PS0 & SK0). cbn [snd] in PS0, SK0.
    assert (PS : gz_pos g1 = gz_pos g) by (rewrite PS0; reflexivity).
    assert (SK : gz_skip g1 = gz_skip g) by (rewrite SK0; reflexivity).
    pose proof (eq_refl : 2 ^ 62 = 4611686018427387904) as P62.
    pose proof (eq_refl : 2 ^ 63 = 9223372036854775808) as P63.
    pose proof (RP.load_m_bytes ZHooksD.G0 g0 (2 * gz_size g) gh rc bytes g1 gh' SW L0 E) as BY.
    exists (rc, bytes, g1), gh'. split; [exact E|]. unfold xh_exit. cbn [fst snd].
    assert (HB : Z.of_nat (length bytes) <= 2 * 65536) by lia.
    split.
    { apply RP.rhinv_out_have; [exact RH1 | rewrite C4; exact SZ | rewrite C7; exact EO | exact C12 | rewrite C4; exact L1]. }
    split; [unfold GzReadRun.gz_wq in *; cbn; rewrite C8; exact WQ|].
    split; [unfold GzReadRun.gz_ui in *; cbn; rewrite C8; exact UI|].
    split; [cbn; rewrite C9; exact A0|].
    split; [unfold GzReadRun.gz_msgok in *; cbn; exact M1|].
    split; [unfold gz_u32; cbn; lia|].
    split; [unfold gz_posbound, GZ_OFF_MAX; cbn; rewrite PS, SK; lia|].
    split; [exact BY | exact SW'].
  Qed.
End XhaveU.

 
Section Fetch.
   
  Definition fetch_model (f : nat) (g : gzst) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
    gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) hk0 f g.

   
  Definition fetch_hpre (g : gzst) : Prop :=
    GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ (gz_how g = COPY -> gz_avail_in g = 0).

   
  Definition rd_f2sS (g : gzst) (s : SysState.sysS) : Prop :=
    (SysState.desc_of s (gz_fd g) <> None -> SysState.s_size s <= GZ_RD_FILE_MAX) /\ SysState.sys_wf s.

   
  Definition fetch_mpost (g : gzst) : Prop :=
    GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ (gz_how g = COPY -> gz_avail_in g = 0)
    /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g.

  Definition gz_fetch_pre_stmt : Prop :=
    forall (g : gzst) (gh : ZHooksS.zgS) (f : nat), (GZ_RD_FUEL <= f)%nat ->
      fetch_hpre g -> rd_f2sS g (ZHooksS.gs_sys gh) ->
      exists r gh', fetch_model f g gh = MRet (r, gh')
        /\ (forall f', (GZ_RD_FUEL <= f')%nat -> fetch_model f' g gh = MRet (r, gh'))
        /\ fetch_mpost (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').

   
  Definition gz_fetch_pre_d_stmt : Prop :=
    forall (ptr : Type) (d : DState.dstate ptr DslZlibS.zt DslZlibS.zobj) (g : gzst) (f : nat),
      (GZ_RD_FUEL <= f)%nat -> fetch_hpre g -> rd_f2sS g (DslZlibS.zt_sys (DState.d_t d)) ->
      exists r gh', fetch_model f g (ZHooksS.gs0 d) = MRet (r, gh')
        /\ (forall f', (GZ_RD_FUEL <= f')%nat -> fetch_model f' g (ZHooksS.gs0 d) = MRet (r, gh'))
        /\ fetch_mpost (snd r) /\ SysState.sys_wf (ZHooksS.gs_sys gh').

  Lemma fetch_hpre_fj : forall g gh, fetch_hpre g -> rd_f2sS g (ZHooksS.gs_sys gh) -> GzReadFuelSPf.fj g gh.
  Proof.
    intros g gh (RI & WQ & UI & MO & WB & CP) (F2 & W).
    apply GzReadFuelSPf.fj_intro.
    - exact (conj (proj1 RI) MO).
    - exact (conj WB (conj WQ UI)).
    - exact W.
    - exact CP.
    - exact F2.
  Qed.

  Lemma gz_fetch_pre : gz_fetch_pre_stmt.
  Proof.
    intros g gh f LF HP DP. unfold fetch_model.
    pose proof (fetch_hpre_fj g gh HP DP) as J.
    assert (H0 : gz_have g = 0) by (destruct HP as ((_ & X) & _); exact X).
    destruct (GzReadFuelSPf.fetch_exists f g gh J H0 LF) as (r & gh' & E).
    exists r, gh'. split; [exact E|]. split.
    - intros f' LF'. rewrite (GzReadFuelSPf.fetch_at f' g gh J H0 LF'), <- (GzReadFuelSPf.fetch_at f g gh J H0 LF).
      exact E.
    - destruct (GzReadFuelSPf.fetch_fj f g gh r gh' J H0 LF E) as ((RH & MO) & (WB & WQ & UI) & W & CP & _).
      split; [|exact W].
      split; [exact RH|]. split; [exact WQ|]. split; [exact UI|]. split; [exact CP|]. split; [exact MO | exact WB].
  Qed.

  Lemma gz_fetch_pre_d : gz_fetch_pre_d_stmt.
  Proof. intros ptr d g f LF HP DP. exact (gz_fetch_pre g (ZHooksS.gs0 d) f LF HP DP). Qed.

   
   
  Lemma fetch_hpre_opened : forall self pblk path gm fd start, gm_mode gm = GZ_READ ->
    Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX -> fetch_hpre (gz_opened self pblk path gm fd start).
  Proof.
    intros self pblk path gm fd start HM HP.
    unfold gz_opened. rewrite HM. cbv zeta. rewrite Z.eqb_refl.
    unfold fetch_hpre. split; [split|].
    - unfold GzReadM.gz_rhinv.
      cbn [gz_mode gz_how gz_size gz_in gz_out gz_have gz_next gz_avail_in gz_next_in gz_skip gz_again gz_eof gz_past
           gz_strm gz_want gz_err].
      split; [reflexivity|]. split; [left; reflexivity|]. split; [left; split; [reflexivity | split; reflexivity]|].
      split; [lia|]. split; [intros X; exfalso; lia|]. split; [lia|]. split; [intros X; exfalso; lia|]. split; [lia|].
      split; [left; reflexivity|]. split; [left; reflexivity|]. split; [left; reflexivity|].
      split; [intros X; discriminate X|]. split; [intros X; exfalso; lia|]. split; [unfold GZBUFSIZE; lia|].
      split; [lia|]. split; [intros _; reflexivity|]. split; [intros z st X; discriminate X|].
      split; [left; reflexivity|]. exact HP.
    - reflexivity.
    - split; [intros z st X; discriminate X|]. split; [intros z st X; discriminate X|].
      split; [intros _; reflexivity|]. split; [split; [intros z st X; discriminate X | exact I]|].
      intros _; reflexivity.
  Qed.

   
  Lemma fetch_hpre_open_run : forall path mode gm gh g gh',
    gz_mode_of mode = Some gm -> gm_mode gm = GZ_READ -> Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
    GzOpenM.gzopen_m hk0 path mode gh = MRet (Some g, gh') -> fetch_hpre g.
  Proof.
    intros path mode gm gh g gh' HMO HM HP E. unfold GzOpenM.gzopen_m, GzOpenM.gz_open_m in E.
    apply GzReadCP0.sbind_mret in E as (a & gh1 & _ & E).
    destruct a as [[self f0]|]; cbv beta iota in E.
    2:{ apply GzReadCP0.sret_mret in E as (X & _). discriminate X. }
    rewrite HMO in E. cbv beta iota in E.
    apply GzReadCP0.sbind_mret in E as (a2 & gh2 & _ & E).
    destruct a2 as [[pblk f1]|]; cbv beta iota in E.
    2:{ apply GzReadCP0.sbind_mret in E as (u & gh3 & _ & E). apply GzReadCP0.sret_mret in E as (X & _). discriminate X. }
    rewrite Z.eqb_refl in E. cbv iota in E.
    apply GzReadCP0.sbind_mret in E as (fd' & gh3 & _ & E). cbv beta in E.
    destruct (fd' =? -1).
    { apply GzReadCP0.sbind_mret in E as (u & gh4 & _ & E). apply GzReadCP0.sbind_mret in E as (u' & gh5 & _ & E).
      apply GzReadCP0.sret_mret in E as (X & _). discriminate X. }
    unfold GzOpenM.gz_open_tail in E. rewrite HM in E.
    change (GZ_READ =? GZ_APPEND) with false in E. cbv iota in E. rewrite Z.eqb_refl in E. cbv iota in E.
    apply GzReadCP0.sbind_mret in E as (st & gh4 & _ & E). cbv beta in E.
    apply GzReadCP0.sret_mret in E as (X & _). injection X as X. subst g.
    exact (fetch_hpre_opened self pblk path gm fd' _ HM HP).
  Qed.

   
  Lemma rd_f2sS_zero : forall g, rd_f2sS g SysState.sys_zero.
  Proof.
    intros g. split; [|exact SysStateBody.sys_wf_zero].
    intros _. change (SysState.s_size SysState.sys_zero) with 0. unfold GZ_RD_FILE_MAX. lia.
  Qed.

  

  Lemma fetch_hpre_deliv : forall g g', fetch_mpost g ->
    gz_mode g' = gz_mode g -> gz_how g' = gz_how g -> gz_size g' = gz_size g -> gz_in g' = gz_in g ->
    gz_out g' = gz_out g -> gz_avail_in g' = gz_avail_in g -> gz_next_in g' = gz_next_in g ->
    gz_again g' = gz_again g -> gz_eof g' = gz_eof g -> gz_past g' = gz_past g -> gz_strm g' = gz_strm g ->
    gz_want g' = gz_want g -> gz_err g' = gz_err g -> gz_msg g' = gz_msg g -> gz_path g' = gz_path g ->
    gz_have g' = 0 -> 0 <= gz_skip g' -> fetch_hpre g'.
  Proof.
    intros g g' (RH & WQ & UI & CP & MO & WB) Em Ehw Es Ei Eo Ea En Eag Ee Ep Est Ew Eer Emsg Epa H0 SK.
    unfold fetch_hpre, GzReadM.gz_rinv, GzReadM.gz_rhinv, GzReadRun.gz_wq, GzReadRun.gz_ui, GzReadRun.gz_msgok,
      GzReadRun.gz_rdWB, GzPathS.gz_path_ok in *.
    rewrite Em, Ehw, Es, Ei, Eo, Ea, En, Eag, Ee, Ep, Est, Ew, Eer, Emsg, Epa, H0.
    destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
    refine (conj (conj (conj R1 (conj R2 (conj R3 (conj (Z.le_refl 0) (conj (fun X => False_ind _ (Z.lt_irrefl 0 X))
              (conj R6 (conj R7 (conj SK (conj R9 (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16
              (conj R17 (conj R18 R19)))))))))))))))))) eq_refl) (conj WQ (conj UI (conj MO (conj WB CP))))).
  Qed.
End Fetch.

 
 
Section PosKeep.
  Context {G : Type} (hk : ZHooksS.gzhooks G).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_m_phk : forall g e m a,
    gz_pos (gz_error_m g e m a) = gz_pos g /\ gz_have (gz_error_m g e m a) = gz_have g.
  Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; split; reflexivity. Qed.

  Lemma gz_error_h_phk : forall g e m s g' s', GzErrorS.gz_error_h hk g e m s = MRet (g', s') ->
    gz_pos g' = gz_pos g /\ gz_have g' = gz_have g.
  Proof.
    intros g e m s g' s' H. destruct (GzReadFacts.gz_error_h_shape G hk g e m s g' s' H) as (a & ->).
    exact (gz_error_m_phk g e m a).
  Qed.

  Lemma gz_avail_pos : forall g s r s', gz_avail_m StrError.strerror_m err hk g s = MRet (r, s') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros g s r s' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H).
    pose proof (proj1 (gz_load_pos_skip hk _ _ _ _ _ E1)) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.

  Lemma gz_look_pos : forall g s r s', gz_look_m StrError.strerror_m err hk g s = MRet (r, s') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros g s r s' H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & s1 & E1 & H).
    assert (K1 : gz_pos g1 = gz_pos g).
    { unfold gz_look_alloc in E1. destruct (negb (gz_size g =? 0)).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
      - apply GzReadCP0.sbind_mret in E1 as (ri & s2 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (ro & s3 & _ & E1).
        destruct ri as [[bi fi]|], ro as [[bo fo]|].
        + apply GzReadCP0.sbind_mret in E1 as ([ost zr] & s4 & _ & E1). destruct ost.
          * apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
          * apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
            apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
            injection E as _ ->. rewrite (proj1 (gz_error_h_phk _ _ _ _ _ _ E7)). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (proj1 (gz_error_h_phk _ _ _ _ _ _ E7)). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (proj1 (gz_error_h_phk _ _ _ _ _ _ E7)). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (proj1 (gz_error_h_phk _ _ _ _ _ _ E7)). reflexivity. }
    assert (RS : forall g2 s0 g3 s0', gz_inf_reset hk g2 s0 = MRet (g3, s0') -> gz_pos g3 = gz_pos g2).
    { intros g2 s0 g3 s0' E. unfold gz_inf_reset in E. destruct (gz_strm g2) as [| |z st].
      1, 2: apply GzReadCP0.sret_mret in E as (-> & _); reflexivity.
      apply GzReadCP0.sbind_mret in E as ([[st' z'] x] & s2 & _ & E). apply GzReadCP0.sret_mret in E as (-> & _). reflexivity. }
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    cbv zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & s2 & E2 & H).
        pose proof (gz_avail_pos _ _ _ _ E2) as K2. cbn in K2.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3). exact K1.
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & s2 & E2 & H).
      pose proof (gz_avail_pos _ _ _ _ E2) as K2. cbn in K2.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn. destruct (gz_out g2) as [[bo oo]|]; cbn; rewrite K2; exact K1.
  Qed.

  Lemma gz_decomp_loop_pos : forall fuel had ret acc g s r s',
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g s = MRet (r, s') -> gz_pos (snd r) = gz_pos g.
  Proof.
    induction fuel as [|f IH]; intros had ret acc g s r s' H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H).
    assert (K1 : gz_pos g1 = gz_pos g).
    { destruct (gz_avail_in g =? 0).
      - exact (gz_avail_pos _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & s2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
      destruct (gz_again g1 =? 0); [rewrite (proj1 (gz_error_h_phk _ _ _ _ _ _ E2)); exact K1|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact K1. }
    destruct (gz_strm g1) as [| |z st]; [apply GzReadCP0.sret_mret in H as (-> & _); exact K1 | apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & s2 & _ & H). cbv zeta in H.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & s3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
         cbn; rewrite (proj1 (gz_error_h_phk _ _ _ _ _ _ E3)); cbn; exact K1);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K1);
    try (rewrite (IH _ _ _ _ _ _ _ H); cbn; exact K1).
  Qed.

  Lemma gz_decomp_pos : forall fuel g tgt n s r s', gz_decomp_m StrError.strerror_m err hk fuel g tgt n s = MRet (r, s') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros fuel g tgt n s r s' H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & s1 & E1 & H).
    pose proof (gz_decomp_loop_pos _ _ _ _ _ _ _ _ E1) as K. cbn in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn;
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact K.
  Qed.

  Lemma gz_fetch_loop_pos : forall c fuel g s r s',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g s = MRet (r, s') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros c. induction fuel as [|f IH]; intros g s r s' H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & s1 & E1 & H). cbv beta iota in H.
      pose proof (gz_look_pos g s (rc, g1) s1 E1) as K. cbn [snd] in K.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H). cbv beta iota zeta in H.
        pose proof (proj1 (gz_load_pos_skip hk _ _ _ _ _ E1)) as K. cbn in K.
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & s1 & E1 & H). cbv beta iota in H.
          pose proof (gz_decomp_pos c g GzToOut (2 * gz_size g) s ((rc, bytes), g1) s1 E1) as K. cbn [snd] in K.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
        * apply GzReadCP0.sbind_mret in H as (g1 & s1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn [snd]. exact (proj1 (gz_error_h_phk _ _ _ _ _ _ E1)).
  Qed.

  Lemma gz_fetch_m_pos : forall c fuel g s r s',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g s = MRet (r, s') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros c fuel g s r s' H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    exact (gz_fetch_loop_pos c fuel g s r s' H).
  Qed.
End PosKeep.

 


Section FetchB.
  Definition gz_fetch_pre5_stmt : Prop :=
    forall (g : gzst) (gh : ZHooksS.zgS) (f : nat), (GZ_RD_FUEL <= f)%nat ->
      fetch_hpre g -> GzBoundS.gz_lowU g -> GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP ->
      rd_f2sS g (ZHooksS.gs_sys gh) ->
      exists r gh', fetch_model f g gh = MRet (r, gh')
        /\ (forall f', (GZ_RD_FUEL <= f')%nat -> fetch_model f' g gh = MRet (r, gh'))
        /\ fetch_mpost (snd r) /\ rd_f2sS (snd r) (ZHooksS.gs_sys gh')
        /\ gz_posbound (snd r) /\ gz_u32 (gz_have (snd r)).

  Lemma gz_fetch_pre5 : gz_fetch_pre5_stmt.
  Proof.
    intros g gh f LF HP (LS & LP) SB DP.
    pose proof (eq_refl : 2 ^ 62 = 4611686018427387904) as P62.
    pose proof (eq_refl : 2 ^ 63 = 9223372036854775808) as P63.
    pose proof (eq_refl : 2 ^ 21 = 2097152) as P21.
    pose proof (eq_refl : 2 ^ 32 = 4294967296) as P32.
    unfold GzBoundS.gz_sum, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in SB.
    assert (H0 : gz_have g = 0) by (destruct HP as ((_ & X) & _); exact X).
    destruct (gz_fetch_pre g gh f LF HP DP) as (r & gh' & E & ST & MP & W').
    exists r, gh'. split; [exact E|]. split; [exact ST|]. split; [exact MP|].
    unfold fetch_model in E.
    pose proof (GzReadF2Keep.fetch_f2 ZHooksD.G0 f f g gh r gh' (proj1 DP) E) as F2'.
    pose proof (gz_fetch_m_pos hk0 f f g gh r gh' E) as K1.
    pose proof (GzReadFuelSPf.gz_fetch_m_skip ZHooksD.G0 f f g gh r gh' E) as K2.
    pose proof MP as (RH1 & _).
    pose proof RH1 as (_ & _ & _ & H41 & H51 & _ & _ & H81 & _ & _ & _ & _ & _ & _ & H151 & _).
    assert (HB : gz_have (snd r) <= 2 * 65536).
    { destruct (Z.eq_dec (gz_have (snd r)) 0) as [Z0|Z0]; [lia|]. destruct (H51 ltac:(lia)). lia. }
    split; [exact (conj F2' W')|]. split.
    - unfold gz_posbound, GZ_OFF_MAX. rewrite K1, K2. split; [split; lia | lia].
    - unfold gz_u32. lia.
  Qed.
End FetchB.

 
 
Section SkipU.
  Definition skip_model (sf f : nat) (g : gzst) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
    gz_skip_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) hk0 sf f g.

   
  Definition skip_hpre (g : gzst) : Prop :=
    GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g
    /\ 0 < gz_skip g /\ (gz_how g = COPY -> gz_avail_in g = 0)
    /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0)
    /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP.

  Definition gz_skip_pre_stmt : Prop :=
    forall (g : gzst) (gh : ZHooksS.zgS) (f sf : nat), (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      skip_hpre g -> rd_f2sS g (ZHooksS.gs_sys gh) ->
      exists r gh', skip_model sf f g gh = MRet (r, gh')
        /\ (forall f' sf', (GZ_RD_FUEL <= f')%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf')%nat ->
              skip_model sf' f' g gh = MRet (r, gh'))
        /\ fetch_mpost (snd r) /\ rd_f2sS (snd r) (ZHooksS.gs_sys gh')
        /\ gz_posbound (snd r) /\ gz_u32 (gz_have (snd r)).

   
  Lemma skip_loop_f2 : forall a f g gh r gh', GzReadF2Keep.rd_f2 g gh ->
    gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) hk0 a f g gh = MRet (r, gh') ->
    GzReadF2Keep.rd_f2 (snd r) gh'.
  Proof.
    induction a as [|a IH]; intros f g gh r gh' F H; cbn [gz_skip_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). exact F. }
    cbv beta iota zeta in H.
    destruct (negb (gz_have g =? 0)).
    - assert (F1 : GzReadF2Keep.rd_f2 (GzReadM.gz_skip_have_m g) gh) by exact F.
      destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0).
      + apply GzReadCP0.sret_mret in H as (-> & ->). exact F1.
      + exact (IH f _ gh r gh' F1 H).
    - destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
      + apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        assert (F1 : GzReadF2Keep.rd_f2 g1 gh1).
        { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
          - exact (GzReadF2Keep.rd_f2_rr g gh g1 gh1 F (GzReadF2Keep.err_rr ZHooksD.G0 _ _ _ _ _ _ (gz_fd g) E1)
                     (GzReadFuelSPf.gz_error_h_fd _ _ _ _ _ _ _ E1)).
          - apply GzReadCP0.sret_mret in E1 as (-> & ->). exact F. }
        exact F1.
      + apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
        pose proof (GzReadF2Keep.fetch_f2 ZHooksD.G0 f f g gh (rc, g1) gh1 F E1) as F1. cbn [snd] in F1.
        destruct ((rc =? -1) && (gz_have g1 =? 0)); [apply GzReadCP0.sret_mret in H as (-> & ->); exact F1|].
        destruct (gz_skip g1 =? 0); [apply GzReadCP0.sret_mret in H as (-> & ->); exact F1 | exact (IH f g1 gh1 r gh' F1 H)].
  Qed.

  Lemma s64_id : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
  Proof.
    intros x Hx. pose proof (eq_refl : 2 ^ 63 = 9223372036854775808) as P63.
    pose proof (eq_refl : 2 ^ 64 = 18446744073709551616) as P64.
    unfold SysState.s64, SysState.m64. destruct (Z.leb_spec 0 x) as [X0|X0].
    - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
    - assert (E : x mod 2 ^ 64 = x + 2 ^ 64).
      { rewrite <- (Z.mod_add x 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia. }
      rewrite E. destruct (Z.ltb_spec (x + 2 ^ 64) (2 ^ 63)); lia.
  Qed.

   
  Lemma skip_loop_bound : forall a f g gh r gh', GzReadFuelSPf.fj g gh -> (GZ_RD_FUEL <= f)%nat ->
    0 <= gz_pos g + gz_have g -> gz_pos g + gz_skip g + 2 * GZ_RD_BUF_MAX <= GZ_OFF_MAX ->
    gz_skip_loop StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) hk0 a f g gh = MRet (r, gh') ->
    gz_pos g + gz_have g <= gz_pos (snd r) + gz_have (snd r)
    /\ gz_pos (snd r) + gz_skip (snd r) <= gz_pos g + gz_skip g.
  Proof.
    pose proof (eq_refl : 2 ^ 63 = 9223372036854775808) as P63.
    induction a as [|a IH]; intros f g gh r gh' J LF LO SB H; cbn [gz_skip_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd]. lia. }
    cbv beta iota zeta in H.
    pose proof J as ((RH & _) & _).
    pose proof RH as (_ & _ & _ & H4 & H5 & _ & _ & H8 & _ & _ & _ & _ & _ & _ & H15 & _).
    unfold GZ_OFF_MAX, GZ_RD_BUF_MAX in SB.
    destruct (negb (gz_have g =? 0)) eqn:HV.
    - apply negb_true_iff, Z.eqb_neq in HV. assert (HP : 0 < gz_have g) by lia.
      destruct (H5 HP) as (N1 & N2).
      pose proof (GzReadFuelSPf.skip_have_fj g gh J HP) as J1.
      set (n := Z.min (gz_have g) (gz_skip g)) in *.
      assert (N0 : 0 <= n <= gz_have g /\ n <= gz_skip g) by (unfold n; lia).
      assert (Fp : gz_pos (GzReadM.gz_skip_have_m g) = gz_pos g + n).
      { change (SysState.s64 (gz_pos g + n) = gz_pos g + n). apply s64_id. lia. }
      assert (Fh : gz_have (GzReadM.gz_skip_have_m g) = gz_have g - n) by reflexivity.
      assert (Fs : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - n) by reflexivity.
      destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0).
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd]. rewrite Fp, Fh, Fs. lia.
      + destruct (IH f _ gh r gh' J1 LF ltac:(rewrite Fp, Fh; lia) ltac:(rewrite Fp, Fs; unfold GZ_OFF_MAX, GZ_RD_BUF_MAX; lia) H)
          as (B1 & B2).
        rewrite Fp, Fh in B1. rewrite Fp, Fs in B2. lia.
    - apply negb_false_iff, Z.eqb_eq in HV.
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
      + apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        assert (K : gz_pos g1 = gz_pos g /\ gz_have g1 = gz_have g /\ 0 <= gz_skip g).
        { destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
          - destruct (gz_error_h_phk hk0 _ _ _ _ _ _ E1) as (K1 & K2). split; [exact K1|]. split; [exact K2 | exact H8].
          - apply GzReadCP0.sret_mret in E1 as (-> & _). split; [reflexivity|]. split; [reflexivity | exact H8]. }
        destruct K as (K1 & K2 & K3). cbn. rewrite K1, K2. lia.
      + apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
        pose proof (GzReadFuelSPf.fetch_fj f g gh (rc, g1) gh1 J HV LF E1) as J1. cbn [snd] in J1.
        pose proof (gz_fetch_m_pos hk0 f f g gh (rc, g1) gh1 E1) as K1. cbn [snd] in K1.
        pose proof (GzReadFuelSPf.gz_fetch_m_skip ZHooksD.G0 f f g gh (rc, g1) gh1 E1) as K2. cbn [snd] in K2.
        pose proof J1 as ((RH1 & _) & _). pose proof RH1 as (_ & _ & _ & H41 & _).
        destruct ((rc =? -1) && (gz_have g1 =? 0)).
        * apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd]. rewrite K1, K2. lia.
        * destruct (gz_skip g1 =? 0).
          -- apply GzReadCP0.sret_mret in H as (-> & _). cbn [snd]. rewrite K1, K2. lia.
          -- destruct (IH f g1 gh1 r gh' J1 LF ltac:(rewrite K1; lia) ltac:(rewrite K1, K2; unfold GZ_OFF_MAX, GZ_RD_BUF_MAX; lia) H)
               as (B1 & B2).
             rewrite K1 in B1. rewrite K1, K2 in B2. lia.
  Qed.

  Lemma gz_skip_pre : gz_skip_pre_stmt.
  Proof.
    intros g gh f sf LF LS (RH & WQ & UI & MO & WB & SP & CP & EA & (LS0 & LP0) & SB) (F2 & W).
    pose proof (eq_refl : 2 ^ 62 = 4611686018427387904) as P62.
    pose proof (eq_refl : 2 ^ 63 = 9223372036854775808) as P63.
    pose proof (eq_refl : 2 ^ 21 = 2097152) as P21.
    pose proof (eq_refl : 2 ^ 32 = 4294967296) as P32.
    unfold GzBoundS.gz_sum, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in SB.
    assert (J : GzReadFuelSPf.fj g gh)
      by (apply GzReadFuelSPf.fj_intro; [exact (conj RH MO) | exact (conj WB (conj WQ UI)) | exact W | exact CP | exact F2]).
    pose proof (GzReadFuelSPf.sphi_lt_sfuel g gh J) as SPH.
    unfold skip_model, gz_skip_m.
    destruct (GzReadFuelSPf.skip_exists sf f g gh J LF) as (r & gh' & E).
    exists r, gh'. split; [exact E|]. split.
    - intros f' sf' LF' LS'.
      rewrite (GzReadFuelSPf.skip_stable (GzRdSFuel.GZ_RD_SFUEL g) sf' f' g gh J SPH LS' LF').
      rewrite <- (GzReadFuelSPf.skip_stable (GzRdSFuel.GZ_RD_SFUEL g) sf f g gh J SPH LS LF). exact E.
    - destruct (GzReadFuelSPf.skip_post_fj sf f g gh r gh' J LF E) as ((RH1 & MO1) & (WB1 & WQ1 & UI1) & W1 & CP1 & _).
      pose proof RH as (_ & _ & _ & H4 & _).
      assert (LO : 0 <= gz_pos g + gz_have g) by exact LP0.
      assert (SB0 : gz_pos g + gz_skip g + 2 * GZ_RD_BUF_MAX <= GZ_OFF_MAX) by (unfold GZ_RD_BUF_MAX, GZ_OFF_MAX; lia).
      destruct (skip_loop_bound sf f g gh r gh' J LF LO SB0 E) as (B1 & B2).
      pose proof RH1 as (_ & _ & _ & H41 & H51 & _ & _ & H81 & _ & _ & _ & _ & _ & _ & H151 & _).
      assert (HB : gz_have (snd r) <= 2 * 65536).
      { destruct (Z.eq_dec (gz_have (snd r)) 0) as [Z0|Z0]; [lia|]. destruct (H51 ltac:(lia)). lia. }
      split; [|split; [exact (conj (skip_loop_f2 sf f g gh r gh' F2 E) W1)|split]].
      + split; [exact RH1|]. split; [exact WQ1|]. split; [exact UI1|]. split; [exact CP1|]. split; [exact MO1 | exact WB1].
      + unfold gz_posbound, GZ_OFF_MAX. split; [split; lia | lia].
      + unfold gz_u32. lia.
  Qed.
End SkipU.
