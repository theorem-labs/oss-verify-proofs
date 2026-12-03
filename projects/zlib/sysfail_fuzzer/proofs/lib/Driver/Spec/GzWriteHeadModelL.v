(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Module WK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.



Definition wh_kd (a : Z) (src : list Z) (len : Z) (rg : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  let '(r2, g) := rg in
  if r2 =? -1 then ZIface.sret (0, g)
  else wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len.
Definition wh_dir (a : Z) (src : list Z) (len : Z) (g : gzst) (hk : GH) : SMG (Z * gzst) :=
  ZIface.sbind (if gz_avail_in g =? 0 then ZIface.sret (0, g)
                else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
    (fun rg => wh_kd a src len rg hk).
Definition wh_k2 (a : Z) (src : list Z) (len : Z) (rg : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  let '(r1, g) := rg in
  if r1 =? -1 then ZIface.sret (0, g)
  else if len <? gz_size g then wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (S (Z.to_nat (2 * len)))) g src len len
  else wh_dir a src len g hk.
Definition wh_k1 (a : Z) (src : list Z) (len : Z) (rg : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  WK.write_k hk (GzErrorS.gz_error_h hk) StrError.strerror_m a src len rg.

 
Definition wh_KR {A} (k : GH -> SMG A) (gh : ZHooksS.zgS) : Prop :=
  exists b gh', k HK gh = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (b, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.

Ltac wh_kret := eexists; eexists; split; [reflexivity| split; reflexivity].

 
Ltac wh_lret := apply GzRunFacts.gz_lfr_ret.

Lemma wh_kd_lfr : forall a src len rg, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wh_kd a src len rg hk).
Proof.
  intros a src len [r g]. unfold wh_kd. cbv beta iota.
  destruct (r =? -1); [wh_lret| apply GzWriteRunPf.lfr_wdir_loop].
Qed.

Lemma wh_dir_lfr : forall a src len g, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wh_dir a src len g hk).
Proof.
  intros a src len g. unfold wh_dir.
  apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
           (fun hk => if gz_avail_in g =? 0 then ZIface.sret (0, g)
                      else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH)
           (fun rg hk => wh_kd a src len rg hk)).
  - destruct (gz_avail_in g =? 0); [wh_lret| apply GzWriteRunPf.lfr_comp].
  - intros rg. apply wh_kd_lfr.
Qed.

Lemma wh_k2_lfr : forall a src len rg, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wh_k2 a src len rg hk).
Proof.
  intros a src len [r g]. unfold wh_k2. cbv beta iota.
  destruct (r =? -1); [wh_lret|]. destruct (len <? gz_size g); [apply GzWriteRunPf.lfr_wbuf_loop| apply wh_dir_lfr].
Qed.

Lemma wh_k1_lfr : forall a src len rg, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wh_k1 a src len rg hk).
Proof.
  intros a src len [r g]. unfold wh_k1, WK.write_k. cbv beta iota.
  destruct (r =? -1); [wh_lret|].
  apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
           (fun hk => if gz_skip g =? 0 then ZIface.sret (0, g)
                      else gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
           (fun rg hk => wh_k2 a src len rg hk)).
  - destruct (gz_skip g =? 0); [wh_lret| apply GzWriteRunPf.lfr_zero].
  - intros rg. apply wh_k2_lfr.
Qed.

 
Lemma wh_kd_run : forall a src len rg gh, GzWriteRun.gz_wokw (snd rg) -> gz_size (snd rg) <> 0 ->
  0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  wh_KR (fun hk => wh_kd a src len rg hk) gh.
Proof.
  intros a src len [r g] gh [W X] NZ LN LS BS SW. cbn [snd] in W, X, NZ. unfold wh_KR, wh_kd. cbv beta iota.
  destruct (r =? -1); [wh_kret|].
  pose proof (GzWritePf.GzWdir_q2.wokr_of_wok g W) as WR.
  pose proof WR as (_ & _ & _ & _ & _ & A2 & Rs2 & F2 & _).
  assert (WR' : GzWritePf.GzWdir_q2.wokr (gz_set_next_in (GpAt a) g)).
  { apply (GzWritePf.GzWdir_q2.wokr_frame g); try reflexivity;
      [intros q _ H; exact H | exact A2 | exact Rs2 | exact F2 | exact WR]. }
  assert (WX' : GzWriteRun.gz_wokx (gz_set_next_in (GpAt a) g))
    by exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl X).
  destruct (GzWritePf.GzWdir_q3.wdir_runLd (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len
              (gz_blks (gz_set_next_in (GpAt a) g)) WR' WX' (ex_intro _ a eq_refl) LN (Z.le_refl _) LS BS NZ
              (Permutation_refl _) gh SW) as (x & gh' & es & E & _ & Es & Ec & _).
  exists x, gh'. split; [exact E| split; assumption].
Qed.

Lemma wh_dir_run : forall a src len g gh, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
  0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  wh_KR (fun hk => wh_dir a src len g hk) gh.
Proof.
  intros a src len g gh WW NZ LN LS BS SW. unfold wh_KR, wh_dir.
  destruct (gz_avail_in g =? 0).
  - exact (wh_kd_run a src len (0, g) gh WW NZ LN LS BS SW).
  - destruct (GzCompRunPf.comp_m_nz g ZW_NO_FLUSH (gz_blks g) WW ltac:(cbv; split; discriminate) NZ
                (Permutation_refl _) gh SW) as ([r g3] & gh1 & es & E & _ & Es & Ec & _ & _ & _ & _ & _ & SW1 & Hcm).
    destruct Hcm as (WW3 & _ & (_ & Es3 & _) & _). cbn [snd] in WW3, Es3.
    destruct (wh_kd_run a src len (r, g3) gh1 WW3 ltac:(cbn [snd]; rewrite Es3; exact NZ) LN LS BS SW1)
      as (y & gh2 & E2 & Es2 & Ec2).
    exists y, gh2. split; [| split; [rewrite Es2; exact Es| rewrite Ec2; exact Ec]].
    unfold ZIface.sbind. rewrite E. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.mbind fst snd]. exact E2.
Qed.

Lemma wh_k2_run : forall a src len rg gh, GzWriteRun.gz_wokw (snd rg) -> gz_size (snd rg) <> 0 ->
  0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  wh_KR (fun hk => wh_k2 a src len rg hk) gh.
Proof.
  intros a src len [r g] gh WW NZ LN LS BS SW. cbn [snd] in WW, NZ. unfold wh_KR, wh_k2. cbv beta iota.
  destruct (r =? -1); [wh_kret|].
  destruct (len <? gz_size g).
  - destruct (GzWritePf.GzWbuf_p3.wbuf_runLd3 (S (S (Z.to_nat (2 * len)))) g src len len (gz_blks g) WW NZ
                (Permutation_refl _) ltac:(lia) LS BS gh SW) as (x & gh' & es & E & _ & Es & Ec & _).
    exists x, gh'. split; [exact E| split; assumption].
  - exact (wh_dir_run a src len g gh WW NZ LN LS BS SW).
Qed.

Lemma wh_k1_run : forall a src len rg gh, GzWriteRun.gz_wokw (snd rg) -> (fst rg <> -1 -> gz_size (snd rg) <> 0) ->
  0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  wh_KR (fun hk => wh_k1 a src len rg hk) gh.
Proof.
  intros a src len [r g] gh WW NZ LN LS BS SW. cbn [fst snd] in WW, NZ. unfold wh_KR, wh_k1, WK.write_k. cbv beta iota.
  destruct (Z.eqb_spec r (-1)) as [E|E]; [wh_kret|].
  destruct (WK.write_k_runL g a src len (gz_blks g) WW (NZ E) LN LS BS (Permutation_refl _) gh SW)
    as (x & gh' & es & Ex & _ & Es & Ec & _).
  exists x, gh'. split; [exact Ex| split; assumption].
Qed.

Lemma wh_zero_runLd : forall g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
  GzRunFacts.gz_runLd GzCompRunPf.ntz 1 ZHooksD.G0
    (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (GzCompRunPf.zrel_pb g (gz_blks g)).
Proof.
  intros g WW NZ. assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_zero_m. rewrite E. exact (GzCompRunPf.zero_rest_pb g (gz_blks g) WW NZ (Permutation_refl _)).
Qed.

Section GzWriteHeadModelL.
  Context {ptr : Type}.
  #[local] Abbreviation DS := (DState.dstate ptr DslZlibS.zt DslZlibS.zobj).

 
Definition wh_ids_ok (d : DS) (own : list N) (n : Z) : Prop :=
  List.NoDup own /\ incl own (map fst (DState.d_blocks d)) /\ List.NoDup (map fst (DState.d_blocks d))
  /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
  /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + n <= 2 ^ 32.
Definition wh_exit (d : DS) (own : list N) (es : list ZHooksD.zev) (d1 : DS) : Prop :=
  GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es
  /\ DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
  /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
  /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)).

 
Lemma wh_runLd_at : forall {A} (nt : A -> Z) j (m : GH -> SMG A) own R (d : DS),
  GzRunFacts.gz_runLd nt j ZHooksD.G0 m own R -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  exists a gh1 es, m HK (ZHooksS.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, gh1) /\ ZHooksS.gs_log gh1 = rev es
    /\ ZHooksS.gs_sched32 gh1 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh1 = DState.d_cfg d
    /\ GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es
    /\ ZHooksS.gs_tick gh1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
    /\ Z.of_nat (GzRunS.gz_ntick es) <= nt a /\ SysState.sys_wf (ZHooksS.gs_sys gh1) /\ R a (GzRunS.gz_kept own es).
Proof.
  intros A nt j m own R d H SW.
  destruct (H (ZHooksS.gs0 d) SW) as (a & gh1 & es & E & EL & Es & Ec & EV & Et & En & _ & _ & SW1 & HR).
  cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in EL, Es, Ec, EV, Et.
  rewrite app_nil_r in EL.
  exists a, gh1, es. split; [exact E|]. split; [exact EL|]. split; [exact Es|]. split; [exact Ec|].
  split; [exact EV|]. split; [exact Et|]. split; [exact En|]. split; [exact SW1 | exact HR].
Qed.
End GzWriteHeadModelL.
