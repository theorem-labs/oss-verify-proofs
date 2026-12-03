(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzRunFacts GzRunS GzWriteRun
  GzWriteRunPf GzCompRunPf DeflMuFuel GzPathS SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.
#[local] Notation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Lemma sbind_mret : forall {G A B} (m : ZIface.SM G A) (k : A -> ZIface.SM G B) (gh : G) (b : B) (gh' : G),
  ZIface.sbind m k gh = Prog.MRet (b, gh') -> exists a gh1, m gh = Prog.MRet (a, gh1) /\ k a gh1 = Prog.MRet (b, gh').
Proof.
  intros G A B m k gh b gh' H. unfold ZIface.sbind in H.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E; cbn [Prog.mbind fst snd] in H; try discriminate.
  exists a, gh1. split; [reflexivity| exact H].
Qed.

Lemma sret_mret : forall {G A} (a b : A) (gh gh' : G), ZIface.sret a gh = Prog.MRet (b, gh') -> b = a /\ gh' = gh.
Proof. intros G A a b gh gh' H. unfold ZIface.sret in H. injection H as E1 E2. split; congruence. Qed.

Local Ltac sb H := apply sbind_mret in H; let x := fresh "x" in let y := fresh "gh" in let E := fresh "E" in
  destruct H as (x & y & E & H); cbv beta in H.

Lemma gz_init_res : forall {G} (hk : ZHooksS.gzhooks G) gzerr (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
  gz_init_m hk gzerr g gh = Prog.MRet (a, gh') -> fst a = 0 \/ fst a = -1.
Proof.
  intros G hk gzerr g gh a gh' H. unfold gz_init_m in H. cbv zeta in H.
  sb H. destruct x as [[bi fi]|].
  - destruct (negb (gz_direct g =? 0)).
    + apply sret_mret in H. destruct H as [-> _]. left. reflexivity.
    + sb H. destruct x as [[bo fo]|].
      * sb H. destruct x as [od zr]. destruct od as [ds|].
        -- lazymatch type of H with context [if ?c then _ else _] => destruct c end.
           ++ apply sret_mret in H. destruct H as [-> _]. left. reflexivity.
           ++ sb H. sb H. sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
        -- sb H. sb H. sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
      * sb H. sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
  - sb H. apply sret_mret in H. destruct H as [-> _]. right. reflexivity.
Qed.

Lemma comp_lfr : forall garb g flush,
  GzRunFacts.gz_lfr garb (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).
Proof. intros garb g flush. exact (proj1 (proj2 (GzWriteRunPf.gz_write_lfr garb g flush 0 [] 0))). Qed.

Lemma zero_loop_lfr : forall garb f first g,
  GzRunFacts.gz_lfr garb (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f first g).
Proof.
  intros garb f. induction f as [|f IH]; intros first g.
  - cbn [zero_loop]. apply GzRunFacts.gz_lfr_ret.
  - cbn [zero_loop]. cbv zeta.
    apply (GzRunFacts.gz_lfr_bind garb
             (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                          (gz_set_next_in (GpBuf 0)
                             (gz_set_avail_in (if gz_skip g <? gz_size g then gz_skip g else gz_size g)
                                (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                                     (repeat 0 (Z.to_nat (if gz_skip g <? gz_size g then gz_skip g else gz_size g))))) g
                                 else g))) ZW_NO_FLUSH)).
    + apply comp_lfr.
    + intros [r g2]. cbv beta iota zeta.
      destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
      destruct (_ =? 0); [apply GzRunFacts.gz_lfr_ret| apply IH].
Qed.

Definition zupd (n : Z) (g : gzst) : gzst :=
  gz_set_skip (gz_skip g - (n - gz_avail_in g)) (gz_set_pos (SysState.s64 (gz_pos g + (n - gz_avail_in g))) g).

Lemma wok_set_in : forall g b bs s1, gz_wok g -> gz_in g = Some (b, bs) -> length s1 = length bs -> byte_list s1 ->
  gz_wok (gz_set_in (Some (b, s1)) g).
Proof.
  intros g b bs s1 W Ein Hl Hbl. unfold gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size gz_in gz_out gz_strm gz_avail_in
       gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split.
  - intros Hs. destruct (W9 Hs) as (? & ? & ? & _). congruence.
  - intros Hs. destruct (W10 Hs) as (E1 & (b0 & bs0 & Ei0 & Hz0 & Hb0) & E3 & E4 & E5).
    rewrite Ein in Ei0. injection Ei0 as <- <-.
    split; [exact E1|]. split; [exists b, s1; split; [reflexivity| split; [unfold zlen in *; rewrite Hl; exact Hz0| exact Hbl]]|].
    split; [exact E3|]. split; [exact E4| exact E5].
Qed.

Lemma wok_pass : forall g n, gz_wok g -> gz_size g <> 0 -> 0 < n <= gz_size g ->
  gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)).
Proof.
  intros g n W Hs Hn. unfold gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_in gz_set_next_in gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split; [intros H; exfalso; exact (Hs H)|].
  intros _. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  right. exists 0. split; [reflexivity|]. lia.
Qed.

Lemma wok_zupd : forall g n, gz_wok g -> 0 <= n - gz_avail_in g <= gz_skip g -> gz_wok (zupd n g).
Proof.
  intros g n W Hk. unfold gz_wok, zupd in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_skip gz_set_pos gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 4 (split; [assumption|]). split; [lia|]. do 3 (split; [assumption|]). split; assumption.
Qed.

Lemma wok_fail : forall g, gz_wok g -> gz_size g <> 0 -> gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)).
Proof.
  intros g W Hs. unfold gz_wok in *.
  destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10).
  cbn [gz_set_next_in gz_set_avail_in gz_mode gz_want gz_direct gz_skip gz_again gz_reset gz_finish gz_size
       gz_in gz_out gz_strm gz_avail_in gz_next_in gz_next_out gz_next gz_avail_out].
  do 8 (split; [assumption|]). split; [intros H; exfalso; exact (Hs H)|].
  intros _. destruct (W10 Hs) as (E1 & E2 & _ & E4 & E5).
  split; [exact E1|]. split; [exact E2|]. split; [| split; [exact E4| exact E5]].
  left. split; [reflexivity|]. right. exists 0. split; [reflexivity|]. lia.
Qed.

Lemma splice0_repeat : forall (bs : list Z) (N : nat), (N <= length bs)%nat ->
  splice bs 0 (repeat 0 N) = repeat 0 N ++ skipn N bs.
Proof.
  intros bs N HN. unfold splice, zfirst, zskip, zlen. rewrite repeat_length. cbn [Z.to_nat firstn app].
  rewrite Z.add_0_l, Nat2Z.id. reflexivity.
Qed.

Lemma wok_pass0 : forall g n, gz_wok g -> gz_size g <> 0 -> 0 <= n <= gz_size g ->
  gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)).
Proof.
  intros g n W Hs Hn. destruct (Z.eq_dec n 0) as [E|E].
  - subst n. exact (wok_fail g W Hs).
  - exact (wok_pass g n W Hs ltac:(lia)).
Qed.

Lemma byte_list_splice0 : forall bs N, byte_list bs -> byte_list (splice bs 0 (repeat 0 N)).
Proof.
  intros bs N H. unfold byte_list in *. unfold splice.
  apply Forall_forall. intros x Hx. apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
  - apply (proj1 (Forall_forall _ _) H). unfold zfirst in Hx.
    rewrite <- (firstn_skipn (Z.to_nat 0) bs). apply in_app_iff. left. exact Hx.
  - apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
    + apply repeat_spec in Hx. lia.
    + apply (proj1 (Forall_forall _ _) H). unfold zskip in Hx.
      rewrite <- (firstn_skipn (Z.to_nat (0 + zlen (repeat 0 N))) bs). apply in_app_iff. right. exact Hx.
Qed.

Definition zpass_in (first : bool) (g : gzst) : gzst :=
  let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
  gz_set_next_in (GpBuf 0) (gz_set_avail_in n
    (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0 (repeat 0 (Z.to_nat n)))) g else g)).

Lemma zpass_in_ok : forall first g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
  GzWriteRun.gz_wokw (zpass_in first g) /\ gz_size (zpass_in first g) = gz_size g
  /\ gz_skip (zpass_in first g) = gz_skip g
  /\ gz_avail_in (zpass_in first g) = (if gz_skip g <? gz_size g then gz_skip g else gz_size g).
Proof.
  intros first g [W WX] Hs. unfold zpass_in. cbv zeta.
  set (n := if gz_skip g <? gz_size g then gz_skip g else gz_size g).
  pose proof W as W'. unfold gz_wok in W'.
  destruct W' as (_ & Hw2 & _ & _ & Hsk & _ & _ & _ & _ & W10).
  destruct (W10 Hs) as (Esw & (b & bs & Ein & Hzl & Hbl) & _).
  assert (Hn : 0 <= n <= gz_size g) by (unfold n; destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia).
  assert (W1 : gz_wok (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                         (repeat 0 (Z.to_nat n)))) g else g)
               /\ GzWriteRun.gz_wokx (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                         (repeat 0 (Z.to_nat n)))) g else g)).
  { destruct first; [| split; [exact W| exact WX]].
    rewrite Ein. cbn [buf_set buf_bytes]. split.
    - apply (wok_set_in g b bs _ W Ein); [| exact (byte_list_splice0 bs _ Hbl)].
      unfold zlen in Hzl. rewrite (splice0_repeat bs (Z.to_nat n)) by lia.
      rewrite app_length, repeat_length, skipn_length. lia.
    - exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl WX). }
  destruct W1 as [W1 WX1].
  assert (Es1 : gz_size (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                    (repeat 0 (Z.to_nat n)))) g else g) = gz_size g) by (destruct first; reflexivity).
  assert (Ek1 : gz_skip (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
                    (repeat 0 (Z.to_nat n)))) g else g) = gz_skip g) by (destruct first; reflexivity).
  split; [split|].
  - apply wok_pass0; [exact W1| rewrite Es1; exact Hs| rewrite Es1; exact Hn].
  - exact (GzCompRunPf.wokx_frame _ _ eq_refl eq_refl eq_refl eq_refl WX1).
  - cbn [gz_set_next_in gz_set_avail_in gz_size gz_skip gz_avail_in]. split; [exact Es1|]. split; [exact Ek1| reflexivity].
Qed.

Lemma zero_loop_run : forall f first g (gh : ZHooksS.zgS),
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m f first g gh = Prog.MRet (a, gh')
    /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
    /\ SysState.sys_wf (ZHooksS.gs_sys gh').
Proof.
  intros f. induction f as [|f IH]; intros first g gh WW Hs SW.
  - exists (0, g), gh. cbn [zero_loop]. unfold ZIface.sret. auto.
  - destruct (zpass_in_ok first g WW Hs) as (WWc & Esc & Ekc & Eac).
    change (zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m (S f) first g gh) with
      (ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m (zpass_in first g) ZW_NO_FLUSH)
         (fun rg => let '(r, g2) := rg in
            let k := (if gz_skip g <? gz_size g then gz_skip g else gz_size g) - gz_avail_in g2 in
            let g3 := gz_set_skip (gz_skip g2 - k) (gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2) in
            if r =? -1 then ZIface.sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))
            else if gz_skip g3 =? 0 then ZIface.sret (0, g3)
            else zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m f false g3) gh).
    destruct (GzCompRunPf.comp_m_nz (zpass_in first g) ZW_NO_FLUSH (gz_blks (zpass_in first g)) WWc ltac:(cbv; split; discriminate)
                ltac:(rewrite Esc; exact Hs) (Permutation_refl _) gh SW)
      as ([r g2] & gh1 & es & Erun & _ & Esch & Ecfg & _ & _ & _ & _ & _ & SW1 & Hcm).
    unfold ZIface.sbind. rewrite Erun. cbn [Prog.mbind fst snd]. cbv beta iota zeta.
    destruct Hcm as (WW2 & _ & (_ & Es2 & _ & _ & Ek2 & _ & Ea2 & _) & _).
    cbn [snd] in WW2, Es2, Ek2, Ea2.
    destruct (r =? -1).
    + eexists; exists gh1. split; [reflexivity|]. auto.
    + match goal with |- context [if ?c then _ else _] => destruct c end.
      * eexists; exists gh1. split; [reflexivity|]. auto.
      * destruct (IH false (gz_set_skip (gz_skip g2 - ((if gz_skip g <? gz_size g then gz_skip g else gz_size g)
                    - gz_avail_in g2)) (gz_set_pos (SysState.s64 (gz_pos g2 + ((if gz_skip g <? gz_size g
                    then gz_skip g else gz_size g) - gz_avail_in g2))) g2)) gh1) as (a' & gh' & E' & S' & C' & W');
          [| | exact SW1|].
        -- destruct WW2 as [W2 WX2]. split.
           ++ apply (wok_zupd g2 _ W2). rewrite Ek2, Ekc in *. rewrite Eac in Ea2.
              destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia.
           ++ exact (GzCompRunPf.wokx_frame g2 _ eq_refl eq_refl eq_refl eq_refl WX2).
        -- cbn [gz_set_skip gz_set_pos gz_size]. rewrite Es2, Esc. exact Hs.
        -- exists a', gh'. split; [exact E'|]. rewrite S', C', Esch, Ecfg. auto.
Qed.

Definition zcont (f : nat) (g : gzst) (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
  let '(r, g2) := rg in
  let k := n - gz_avail_in g2 in
  let g3 := gz_set_skip (gz_skip g2 - k) (gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2) in
  if r =? -1 then ZIface.sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))
  else if gz_skip g3 =? 0 then ZIface.sret (0, g3)
  else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f false g3.

Lemma pass_run_eq : forall (hk : GH) f first g gh x gh1,
  gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (zpass_in first g) [] ZW_NO_FLUSH gh
    = Prog.MRet (x, gh1) ->
  zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) first g gh
  = (let '(r, g2, _) := x in zcont f g (r, g2) hk) gh1.
Proof.
  intros hk f first g gh x gh1 E.
  cbn [zero_loop]. cbv zeta. unfold gz_comp_m, ZIface.sbind.
  change (gz_set_next_in (GpBuf 0) (gz_set_avail_in (if gz_skip g <? gz_size g then gz_skip g else gz_size g)
            (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
               (repeat 0 (Z.to_nat (if gz_skip g <? gz_size g then gz_skip g else gz_size g))))) g else g)))
    with (zpass_in first g).
  rewrite E. cbn [Prog.mbind fst snd]. destruct x as [[r g2] e]. unfold ZIface.sret. cbn [Prog.mbind fst snd].
  reflexivity.
Qed.

Lemma zcont_lfr : forall garb f g rg, GzRunFacts.gz_lfr garb (fun hk => zcont f g rg hk).
Proof.
  intros garb f g [r g2]. unfold zcont. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
  destruct (_ =? 0); [apply GzRunFacts.gz_lfr_ret| apply zero_loop_lfr].
Qed.

Lemma granted_ge : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

Lemma kept_fresh : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (granted_ge es t [] own b Ht Hb EV H).
Qed.

Definition F2G8_stmt : Prop :=
  forall g gh a gh', GzWriteRun.gz_wokw g -> 8 <= gz_size g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g ZW_NO_FLUSH gh = Prog.MRet (a, gh') ->
    fst a = 0 -> gz_avail_in (snd a) = 0.

Lemma f2g8 : F2G8_stmt.
Proof.
  intros g gh a gh' WW S8 SW E H0.
  destruct (GzCompRunPf.comp_m_drain DeflMuFuel.dloop_fuel g (gz_blks g) WW S8 (Permutation_refl _) gh SW)
    as (a0 & gh0 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & DR)).
  cbv beta in E0. rewrite E in E0. injection E0 as Ea _. subst a0. exact (DR H0).
Qed.

Lemma want8 : forall g, gz_wok g -> 8 <= gz_want g.
Proof. intros g W. exact (proj1 (proj2 W)). Qed.

Lemma wok_want : forall g, gz_wok g -> 2 <= gz_want g /\ 2 * gz_want g <= 8388640.
Proof. intros g W. unfold gz_wok in W. destruct W as (_ & W1 & W2 & _). split; [lia| exact W2]. Qed.

Lemma gz_init_res0 : forall {G} (hk : ZHooksS.gzhooks G) gzerr (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
  gz_init_m hk gzerr g gh = Prog.MRet (a, gh') -> fst a = 0 ->
  gz_size (snd a) = gz_want g /\ gz_skip (snd a) = gz_skip g.
Proof.
  intros G hk gzerr g gh a gh' H H0. unfold gz_init_m in H. cbv zeta in H.
  sb H. destruct x as [[bi fi]|].
  - destruct (negb (gz_direct g =? 0)).
    + apply sret_mret in H. destruct H as [-> _]. split; reflexivity.
    + sb H. destruct x as [[bo fo]|].
      * sb H. destruct x as [od zr]. destruct od as [ds|].
        -- lazymatch type of H with context [if ?c then _ else _] => destruct c end.
           ++ apply sret_mret in H. destruct H as [-> _]. split; reflexivity.
           ++ sb H. sb H. sb H. apply sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
        -- sb H. sb H. sb H. apply sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
      * sb H. sb H. apply sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
  - sb H. apply sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
Qed.

Definition zk3 (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(r1, g2) := rg in
  if r1 =? -1 then ZIface.sret (-1, g2)
  else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g2))) true g2.

Definition zk2 (g1 : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sbind (if gz_avail_in g1 =? 0 then ZIface.sret (0, g1)
                else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 ZW_NO_FLUSH)
    (fun rg => zk3 rg hk).

Definition zk1 (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(r0, g1) := rg in if r0 =? -1 then ZIface.sret (-1, g1) else zk2 g1 hk.

Lemma zero_m_eq : forall (hk : GH) g gh,
  gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g gh
  = ZIface.sbind (if gz_size g =? 0 then gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g))
      (fun rg => zk1 rg hk) gh.
Proof. intros hk g gh. reflexivity. Qed.

Lemma zk3_lfr : forall garb rg, GzRunFacts.gz_lfr garb (fun hk => zk3 rg hk).
Proof.
  intros garb [r g2]. unfold zk3. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply zero_loop_lfr].
Qed.

Lemma zk2_lfr : forall garb g1, GzRunFacts.gz_lfr garb (fun hk => zk2 g1 hk).
Proof.
  intros garb g1. unfold zk2.
  apply (GzRunFacts.gz_lfr_bind garb
           (fun hk => if gz_avail_in g1 =? 0 then ZIface.sret (0, g1)
                      else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 ZW_NO_FLUSH)
           (fun rg hk => zk3 rg hk)).
  - destruct (gz_avail_in g1 =? 0); [apply GzRunFacts.gz_lfr_ret| apply comp_lfr].
  - intros rg. apply zk3_lfr.
Qed.

Lemma zk1_lfr : forall garb rg, GzRunFacts.gz_lfr garb (fun hk => zk1 rg hk).
Proof.
  intros garb [r g1]. unfold zk1. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply zk2_lfr].
Qed.

Lemma zk3_run : forall rg (gh : ZHooksS.zgS), GzWriteRun.gz_wokw (snd rg) ->
  gz_size (snd rg) <> 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zk3 rg HK gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.
Proof.
  intros [r g2] gh WW Hs SW. cbn [snd] in WW, Hs. unfold zk3. cbv beta iota zeta.
  destruct (r =? -1); [eexists; eexists; split; [reflexivity| auto]|].
  destruct (zero_loop_run (S (Z.to_nat (gz_skip g2))) true g2 gh WW Hs SW) as (a & gh' & E & Sx & Cx & _).
  exists a, gh'. auto.
Qed.

Lemma zk2_run : forall g1 (gh : ZHooksS.zgS), GzWriteRun.gz_wokw g1 -> gz_size g1 <> 0 ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zk2 g1 HK gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.
Proof.
  intros g1 gh WW Hs SW. unfold zk2.
  destruct (gz_avail_in g1 =? 0).
  - exact (zk3_run (0, g1) gh WW Hs SW).
  - destruct (GzCompRunPf.comp_m_nz g1 ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) Hs (Permutation_refl _) gh SW)
      as ([r g2] & gh1 & es & Erun & _ & Esch & Ecfg & _ & Etk & Ent & _ & _ & SW1 & Hcm).
    destruct Hcm as (WW2 & _ & (_ & Es2 & _) & _). cbn [snd] in WW2, Es2.
    destruct (zk3_run (r, g2) gh1 WW2 ltac:(cbn [snd]; rewrite Es2; exact Hs) SW1) as (a & gh' & E & Sx & Cx).
    exists a, gh'. split; [| split; [rewrite Sx; exact Esch| rewrite Cx; exact Ecfg]].
    unfold ZIface.sbind. rewrite Erun. cbn [Prog.mbind]. exact E.
Qed.

Lemma zk1_run : forall rg (gh : ZHooksS.zgS), GzWriteRun.gz_wokw (snd rg) ->
  (fst rg <> -1 -> gz_size (snd rg) <> 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zk1 rg HK gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.
Proof.
  intros [r g1] gh WW Hs SW. cbn [fst snd] in WW, Hs. unfold zk1. cbv beta iota zeta.
  destruct (Z.eqb_spec r (-1)) as [E|E]; [eexists; eexists; split; [reflexivity| auto]|].
  exact (zk2_run g1 gh WW (Hs E) SW).
Qed.

 
Lemma s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x Hx. unfold SysState.s64, SysState.m64.
  destruct (Z_lt_le_dec x 0) as [Hn|Hp].
  - assert (E : x mod 2^64 = x + 2^64) by (symmetry; apply (Z.mod_unique x (2^64) (-1)); lia).
    rewrite E. destruct (Z.ltb_spec (x + 2^64) (2^63)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2^63)); lia.
Qed.

 
Lemma posbound_zupd : forall g k, gz_u32 (gz_have g) -> gz_posbound g -> 0 <= k <= gz_skip g ->
  gz_posbound (gz_set_skip (gz_skip g - k) (gz_set_pos (SysState.s64 (gz_pos g + k)) g)).
Proof.
  intros g k Hh [[H0 H1] H2] Hk. unfold gz_u32 in Hh. unfold GZ_OFF_MAX in H2.
  unfold gz_posbound. cbn [gz_set_skip gz_set_pos gz_skip gz_pos gz_have].
  rewrite s64_id by lia. unfold GZ_OFF_MAX. lia.
Qed.

 
Lemma ranges_zupd : forall g k, gz_ranges g -> 0 <= k <= gz_skip g ->
  gz_ranges (gz_set_skip (gz_skip g - k) (gz_set_pos (SysState.s64 (gz_pos g + k)) g)).
Proof.
  intros g k Hr Hk.
  pose proof (SysStateBody.s64_range (gz_pos g + k)) as R.
  unfold gz_ranges in Hr |- *.
  destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                  & H20 & H21 & Hb & Hpb).
  cbn [gz_set_skip gz_set_pos gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
       gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out].
  split; [exact H1|]. split; [unfold gz_s64; exact R|].
  do 15 (split; [assumption|]).
  split; [unfold gz_s64 in *; lia|].
  do 3 (split; [assumption|]).
  split; [exact Hb|].
  exact (posbound_zupd g k H1 Hpb Hk).
Qed.
