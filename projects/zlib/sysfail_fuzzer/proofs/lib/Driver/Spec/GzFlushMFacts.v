(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzRunFacts GzRunS GzWriteRun
  GzWriteRunPf GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).

 
Lemma fl_sbind_mret : forall {G A B} (m : ZIface.SM G A) (k : A -> ZIface.SM G B) (gh : G) (b : B) (gh' : G),
  ZIface.sbind m k gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (b, gh') -> exists a gh1, m gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh1) /\ k a gh1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (b, gh').
Proof.
  intros G A B m k gh b gh' H. unfold ZIface.sbind in H.
  destruct (m gh) as [[a gh1]|bs k'|c|k'] eqn:E; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd] in H; try discriminate.
  exists a, gh1. split; [reflexivity| exact H].
Qed.

 
Lemma zero_loop_res : forall f first g gh r g' gh',
  zero_loop HK (GzErrorS.gz_error_h HK) StrError.strerror_m f first g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((r, g'), gh') -> r = 0 \/ r = -1.
Proof.
  induction f as [|f IH]; intros first g gh r g' gh' H; cbn [zero_loop] in H.
  - unfold ZIface.sret in H. injection H as Er _ _. left. lia.
  - cbv zeta in H. apply fl_sbind_mret in H. destruct H as ([r1 g1] & gh1 & E1 & H). cbv beta iota in H.
    destruct (r1 =? -1).
    + unfold ZIface.sret in H. injection H as Er _ _. right. lia.
    + destruct (_ =? 0).
      * unfold ZIface.sret in H. injection H as Er _ _. left. lia.
      * exact (IH false _ _ r g' gh' H).
Qed.

Lemma zero_m_res : forall g gh r g' gh',
  gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet ((r, g'), gh') -> r = 0 \/ r = -1.
Proof.
  intros g gh r g' gh' H. unfold gz_zero_m in H.
  apply fl_sbind_mret in H. destruct H as ([r0 g0] & gh0 & E0 & H). cbv beta iota in H.
  destruct (r0 =? -1).
  - unfold ZIface.sret in H. injection H as Er _ _. right. lia.
  - apply fl_sbind_mret in H. destruct H as ([r1 g1] & gh1 & E1 & H). cbv beta iota in H.
    destruct (r1 =? -1).
    + unfold ZIface.sret in H. injection H as Er _ _. right. lia.
    + exact (zero_loop_res _ _ _ _ r g' gh' H).
Qed.

 
Definition K1 {G} (g1 : gzst) (flush : Z) (hk : ZHooksS.gzhooks G) : ZIface.SM G (Z * gzst) :=
  if (flush <? 0) || (ZW_FINISH <? flush) then ZIface.sret (ZW_STREAM_ERROR, g1)
  else
    ZIface.sbind (if gz_skip g1 =? 0 then ZIface.sret (0, g1)
                  else gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1) (fun p =>
      let '(r, g2) := p in
      if negb (gz_skip g1 =? 0) && (r =? -1) then ZIface.sret (gz_err g2, g2)
      else ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 flush) (fun p3 =>
             let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3))).

Lemma K1_lfr : forall g1 flush, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => K1 g1 flush hk).
Proof.
  intros g1 flush. unfold K1.
  destruct ((flush <? 0) || (ZW_FINISH <? flush)); [apply GzRunFacts.gz_lfr_ret|].
  apply GzRunFacts.gz_lfr_bind.
  - destruct (gz_skip g1 =? 0); [apply GzRunFacts.gz_lfr_ret|].
    exact (proj1 (proj2 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g1 0 0 [] 0)))).
  - intros [r g2]. cbv beta iota.
    destruct (negb (gz_skip g1 =? 0) && (r =? -1)); [apply GzRunFacts.gz_lfr_ret|].
    apply GzRunFacts.gz_lfr_bind.
    + exact (proj1 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g2 flush 0 [] 0))).
    + intros [r3 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_ret.
Qed.

 
Lemma K1_run : forall g1 flush gh, GzWriteRun.gz_wokw g1 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, K1 g1 flush HK gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh
                /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros g1 flush gh W1 SW. unfold K1.
  destruct ((flush <? 0) || (ZW_FINISH <? flush)) eqn:F.
  { eexists _, gh. split; [reflexivity| split; reflexivity]. }
  assert (HF : 0 <= flush <= 5).
  { apply Bool.orb_false_iff in F as [F1 F2]. apply Z.ltb_ge in F1. apply Z.ltb_ge in F2.
    unfold ZW_FINISH in F2. lia. }
   
  assert (TAIL : forall g2 gh2, GzWriteRun.gz_wokw g2 -> SysState.sys_wf (ZHooksS.gs_sys gh2) ->
            exists b gh3,
              ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 flush)
                (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)) gh2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (b, gh3)
              /\ ZHooksS.gs_sched32 gh3 = ZHooksS.gs_sched32 gh2 /\ ZHooksS.gs_cfg gh3 = ZHooksS.gs_cfg gh2).
  { intros g2 gh2 W2 SW2.
    destruct (GzCompRunPf.gz_comp_run_L g2 flush W2 HF gh2 SW2)
      as ([r3 g3] & gh3 & es3 & E3 & _ & S3 & C3 & _).
    exists (gz_err g3, g3), gh3. unfold ZIface.sbind. rewrite E3. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind].
    split; [reflexivity| split; assumption]. }
  destruct (gz_skip g1 =? 0) eqn:SK.
  - cbn [negb andb]. unfold ZIface.sbind at 1, ZIface.sret at 1. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind].
    exact (TAIL g1 gh W1 SW).
  - assert (HS : 0 < gz_skip g1).
    { destruct W1 as [Wk _]. unfold gz_wok in Wk. destruct Wk as (_ & _ & _ & _ & Hsk & _).
      apply Z.eqb_neq in SK. lia. }
    destruct (GzCompRunPf.gz_zero_run_fine g1 W1 HS gh SW)
      as ([r g2] & gh2 & es & E2 & _ & S2 & C2 & _ & _ & _ & _ & _ & SW2 & (W2 & _)).
    cbn [snd] in W2.
    unfold ZIface.sbind at 1. rewrite E2. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind negb andb fst snd].
    destruct (r =? -1).
    + eexists _, gh2. split; [reflexivity| split; assumption].
    + destruct (TAIL g2 gh2 W2 SW2) as (b & gh3 & E3 & S3 & C3).
      exists b, gh3. split; [exact E3| split; [rewrite S3; exact S2| rewrite C3; exact C2]].
Qed.

 
Lemma fl_granted_ge : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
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

Lemma n_zero_le : forall r : Z * gzst, (if gz_size (snd r) =? 0 then 7 else 8) <= 8.
Proof. intros r. destruct (gz_size (snd r) =? 0); lia. Qed.

 
Definition KC (rg : Z * gzst * list Z) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(_, g3, _) := rg in ZIface.sret (gz_err g3, g3).

Lemma KC_lfr : forall a, GzRunFacts.gz_lfr ZHooksD.G0 (KC a).
Proof. intros [[r g3] e]. unfold KC. apply GzRunFacts.gz_lfr_ret. Qed.

 
Lemma comp_tail_eq : forall g2 flush gh a gh',
  gz_comp_x HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 [] flush gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh') ->
  ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 flush)
    (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)) gh
  = ZIface.sbind (gz_comp_x HK (GzErrorS.gz_error_h HK) StrError.strerror_m g2 [] flush) (fun rg => KC rg HK) gh.
Proof.
  intros g2 flush gh a gh' E. unfold gz_comp_m, ZIface.sbind. rewrite E. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind].
  destruct a as [[r g3] e]. reflexivity.
Qed.

 
Definition KZ (flush : Z) (p : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(r, g2) := p in
  if r =? -1 then ZIface.sret (gz_err g2, g2)
  else ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 flush) (fun p3 =>
         let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)).

Lemma KZ_lfr : forall flush a, GzRunFacts.gz_lfr ZHooksD.G0 (KZ flush a).
Proof.
  intros flush [r g2]. unfold KZ.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
  apply GzRunFacts.gz_lfr_bind.
  - exact (proj1 (proj2 (GzWriteRunPf.gz_write_lfr ZHooksD.G0 g2 flush 0 [] 0))).
  - intros [r3 g3]. cbv beta iota. apply GzRunFacts.gz_lfr_ret.
Qed.

Lemma KZ_run : forall flush (a : Z * gzst) gh, 0 <= flush <= 5 -> GzWriteRun.gz_wokw (snd a) ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, KZ flush a HK gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (b, gh2) /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh
                /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros flush [r g2] gh HF W SW. cbn [snd] in W. unfold KZ.
  destruct (r =? -1).
  - eexists _, gh. split; [reflexivity| split; reflexivity].
  - destruct (GzCompRunPf.gz_comp_run_L g2 flush W HF gh SW) as ([r3 g3] & gh3 & es3 & E3 & _ & S3 & C3 & _).
    exists (gz_err g3, g3), gh3. unfold ZIface.sbind. rewrite E3. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind].
    split; [reflexivity| split; assumption].
Qed.

 
Lemma K1_skip0 : forall g1 flush gh, ((flush <? 0) || (ZW_FINISH <? flush)) = false -> (gz_skip g1 =? 0) = true ->
  K1 g1 flush HK gh
  = ZIface.sbind (gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g1 flush)
      (fun p3 => let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)) gh.
Proof. intros g1 flush gh F S. unfold K1. rewrite F, S. reflexivity. Qed.

 
Lemma K1_zero : forall g1 flush gh, ((flush <? 0) || (ZW_FINISH <? flush)) = false -> (gz_skip g1 =? 0) = false ->
  K1 g1 flush HK gh
  = ZIface.sbind (gz_zero_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g1) (fun a => KZ flush a HK) gh.
Proof. intros g1 flush gh F S. unfold K1. rewrite F, S. reflexivity. Qed.
