(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateSync InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState SysStateBody StrError GzErrorS GzReadFuel GzReadCP0
  GzReadSysPf GzReadFuelSPf GzReadF2Keep GzReadRun GzReadRunPd.
Import ListNotations.
Open Scope Z_scope.

Lemma gz_error_m_size : forall g e m a, gz_size (gz_error_m g e m a) = gz_size g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Lemma gz_error_h_size : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> gz_size g' = gz_size g.
Proof.
  intros G hk g e m s g' s' H. destruct (GzReadFuelSPf.gz_error_h_shape hk g e m s g' s' H) as (a & ->). apply gz_error_m_size.
Qed.

Section Keep.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wf gh := (SysState.sys_wf (ZHooksS.gs_sys gh)).

   
  Lemma read_wf : forall fd n gh r gh', 0 <= n -> wf gh -> ZHooksS.gh_read hk fd n gh = MRet (r, gh') -> wf gh'.
  Proof.
    intros fd n gh r gh' N0 W H. cbn [ZHooksS.gh_read ZHooksS.hooksS] in H. unfold ZHooksS.sys_read_step in H.
    pose proof (SysStateBody.sys_read_wf (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false W N0) as X.
    destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[rr0 e'] bs] s'] eqn:E.
    injection H as <- <-. cbn [ZHooksS.gs_sys ZHooksS.gs_with]. exact X.
  Qed.

  Lemma load_loop_wf : forall fuel fd len acc gh r gh', wf gh -> Z.of_nat (length acc) <= len ->
    gz_load_loop hk fuel fd len acc gh = MRet (r, gh') -> wf gh'.
  Proof.
    induction fuel as [|f IH]; intros fd len acc gh r gh' W AL H; cbn [gz_load_loop] in H.
    { apply GzReadCP0.sret_mret in H as (_ & ->). exact W. }
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh1 & E1 & H).
    assert (G0 : 0 <= Z.min (len - Z.of_nat (length acc)) GZ_LOAD_MAX) by (unfold GZ_LOAD_MAX; lia).
    pose proof (read_wf _ _ _ _ _ G0 W E1) as W1.
    destruct (GzReadFuelSPf.read_hook_fl garb fd _ gh (ret, bytes) gh1 (GzReadFuelSPf.sysok_of_wf _ W) G0 E1) as (_ & _ & R).
    cbn [fst snd] in R.
    destruct R as [(-> & -> & _) | (R0 & R1 & R2 & _)].
    - cbn in H. apply GzReadCP0.sret_mret in H as (_ & ->). exact W1.
    - destruct (ret <=? 0); [apply GzReadCP0.sret_mret in H as (_ & ->); exact W1|].
      destruct (Z.of_nat (length acc) + ret <? len) eqn:E2; [|apply GzReadCP0.sret_mret in H as (_ & ->); exact W1].
      apply Z.ltb_lt in E2.
      refine (IH fd len (acc ++ bytes) gh1 r gh' W1 _ H). rewrite length_app, Nat2Z.inj_add. lia.
  Qed.

  Lemma load_wf : forall g len gh r gh', wf gh -> 0 <= len -> gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    wf gh'.
  Proof.
    intros g len gh r gh' W L0 H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & E1 & H).
    assert (S1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh)
      by (cbn [ZHooksS.gh_set_errno ZHooksS.hooksS] in E1; injection E1 as _ <-; reflexivity).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & E2 & H).
    assert (W2 : wf gh2) by (refine (load_loop_wf _ _ _ _ gh1 _ _ _ _ E2); [rewrite S1; exact W | cbn; lia]).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & E3 & H).
      assert (S3 : ZHooksS.gs_sys gh3 = ZHooksS.gs_sys gh2)
        by (cbn [ZHooksS.gh_errno ZHooksS.hooksS] in E3; injection E3 as _ <-; reflexivity).
      destruct (e =? EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
      + apply GzReadCP0.sret_mret in H as (_ & ->). rewrite S3. exact W2.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
        rewrite (GzReadFuelSPf.gz_error_h_sys garb _ _ _ _ _ _ E4), S3. exact W2.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
        rewrite (GzReadFuelSPf.gz_error_h_sys garb _ _ _ _ _ _ E4), S3. exact W2.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (_ & ->); exact W2.
  Qed.

  Lemma load_size : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_size (snd r) = gz_size g.
  Proof.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H).
      destruct (e =? EAGAIN); [destruct (negb (length bytes =? 0)%nat)|].
      + apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (gz_error_h_size _ _ _ _ _ _ _ E4).
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exact (gz_error_h_size _ _ _ _ _ _ _ E4).
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

   
  Lemma avail_wf_size : forall g gh r gh', wf gh -> 0 <= gz_avail_in g <= gz_size g ->
    gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') -> wf gh' /\ gz_size (snd r) = gz_size g.
  Proof.
    intros g gh r gh' W AV H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR)));
      [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact W | reflexivity]|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact W | reflexivity]|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & ->); split; [exact W | reflexivity]].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    assert (LL : 0 <= gz_size g - gz_avail_in g) by lia.
    pose proof (load_wf _ _ _ _ _ W LL E1) as W1. pose proof (load_size _ _ _ _ _ E1) as Z1. cbn [snd] in Z1.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & ->); cbn; split; first [exact W1 | exact Z1].
  Qed.

   
  Lemma decomp_loop_wf : forall fuel had ret acc g gh r gh', wf gh -> 0 <= gz_size g ->
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = MRet (r, gh') -> wf gh'.
  Proof.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' W SZ H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (_ & ->). exact W. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : wf gh1 /\ gz_size g1 = gz_size g).
    { destruct (gz_avail_in g =? 0) eqn:A0.
      - apply Z.eqb_eq in A0. destruct (avail_wf_size g gh (rc, g1) gh1 W ltac:(lia) E1) as (W1 & Z1). exact (conj W1 Z1).
      - apply GzReadCP0.sret_mret in E1 as (E & ->). injection E as _ ->. split; [exact W | reflexivity]. }
    destruct K1 as (W1 & Z1).
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (_ & ->); exact W1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
      destruct (gz_again g1 =? 0).
      - rewrite (GzReadFuelSPf.gz_error_h_sys garb _ _ _ _ _ _ E2). exact W1.
      - apply GzReadCP0.sret_mret in E2 as (_ & ->). exact W1. }
    destruct (gz_strm g1) as [| |z st];
      [apply GzReadCP0.sret_mret in H as (_ & ->); exact W1 | apply GzReadCP0.sret_mret in H as (_ & ->); exact W1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & E2 & H). cbv zeta in H.
    pose proof (GzReadSysPf.gz_inflate_hm_sys garb st _ _ z gh1 _ gh2 E2) as S2.
    assert (W2 : wf gh2) by (rewrite S2; exact W1).
    repeat match type of H with context [if ?c then _ else _] => destruct c end;
    first
      [ apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (_ & ->);
        rewrite (GzReadFuelSPf.gz_error_h_sys garb _ _ _ _ _ _ E3); exact W2
      | apply GzReadCP0.sret_mret in H as (_ & ->); exact W2
      | refine (IH _ _ _ _ _ _ _ W2 _ H); cbn; lia ].
  Qed.

  Lemma decomp_m_wf : forall fuel g tgt n gh r gh', wf gh -> 0 <= gz_size g ->
    gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = MRet (r, gh') -> wf gh'.
  Proof.
    intros fuel g tgt n gh r gh' W SZ H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (decomp_loop_wf _ _ _ _ _ _ _ _ W SZ E1) as W1.
    cbv beta iota zeta in H.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (_ & ->); exact W1.
  Qed.

   
  Lemma look_wf : forall g gh r gh', GzReadM.gz_rhinv g -> wf gh ->
    gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') -> wf gh'.
  Proof.
    intros g gh r gh' RH W H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    destruct (GzReadFuelSPf.gz_look_alloc_exit garb g gh ok g1 gh1 RH E1) as (S1 & _ & _ & _ & _ & AR1 & _).
    assert (W1 : wf gh1) by (rewrite S1; exact W).
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (_ & ->); exact W1|].
    cbv zeta in H.
    assert (AV : forall rc g2 gh2, gz_avail_m StrError.strerror_m err hk g1 gh1 = MRet ((rc, g2), gh2) -> wf gh2)
      by (intros rc g2 gh2 E2; exact (proj1 (avail_wf_size _ _ _ _ W1 AR1 E2))).
    assert (RS : forall g2 gh2 g3 gh3, wf gh2 -> gz_inf_reset hk g2 gh2 = MRet (g3, gh3) -> wf gh3)
      by (intros g2 gh2 g3 gh3 W2 E3; rewrite (proj1 (GzReadF2Keep.inf_reset_sys garb _ _ _ _ E3)); exact W2).
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H). pose proof (AV _ _ _ E2) as W2.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (_ & ->); exact W2|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (_ & ->); exact W2|].
        apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
        exact (RS _ _ _ _ W2 E3).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
        exact (RS _ _ _ _ W1 E3).
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H). pose proof (AV _ _ _ E2) as W2.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (_ & ->); exact W2|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (_ & ->); exact W2|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
        exact (RS _ _ _ _ W2 E3).
      + apply GzReadCP0.sret_mret in H as (_ & ->). exact W2.
  Qed.
End Keep.

 
Theorem decomp_wf : forall garb c g tgt n gh r gh', GzReadM.gz_rhinv g ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadFuel.rd_decomp StrError.strerror_m c (ZHooksS.hooksS garb) g tgt n gh = MRet (r, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros garb c g tgt n gh r gh' RH W H. pose proof (GzReadFuelSPf.size_bound g RH) as SB.
  exact (decomp_m_wf garb c g tgt n gh r gh' W ltac:(lia) H).
Qed.

Theorem look_wf_rd : forall garb g gh r gh', GzReadM.gz_rhinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadFuel.rd_look StrError.strerror_m (ZHooksS.hooksS garb) g gh = MRet (r, gh') -> SysState.sys_wf (ZHooksS.gs_sys gh').
Proof. intros garb g gh r gh' RH W H. exact (look_wf garb g gh r gh' RH W H). Qed.



Theorem fetch_wf : forall f g gh r gh', GzReadRun.gz_rhinvE g -> gz_have g = 0 -> GzReadRun.gz_rdW g ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f g gh = MRet (r, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros f g gh r gh' (RH & MO) H0 RW W H.
  destruct (GzReadRunPd.gz_fetch_runW g f (conj (conj RH H0) MO) RW gh W)
    as (r0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & W0 & _).
  pose proof (eq_trans (eq_sym H) E0) as EQ. injection EQ as _ <-. exact W0.
Qed.

Theorem avail_wf : forall garb g gh r gh', 0 <= gz_avail_in g <= gz_size g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g gh = MRet (r, gh') ->
  SysState.sys_wf (ZHooksS.gs_sys gh').
Proof. intros garb g gh r gh' AV W H. exact (proj1 (avail_wf_size garb g gh r gh' W AV H)). Qed.
