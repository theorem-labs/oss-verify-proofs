(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0fU GzZrTopU GzZrC9hU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top.AsmGzCloseU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top.ClosedArmsU238.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzHandleSU GzRpresFreshU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU.
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzWriteSUc GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS GzKeepSeqP ZliftSKitP ZliftSeqDP GzZrC5d GzZrC8m GzZrC9h GzZrTop GzRpresFreshP RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_writeWalkSU WriteStateU WriteLawsU WriteHandleU WriteSpecU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
Module WK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWrun_q1.
Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.
Module RC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.
Module IF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteSpecU.
Module HN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteStateU.Hnd.
Module WB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_writeWalkSU.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.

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

Definition wh_ids_ok (d : DS) (own : list N) (n : Z) : Prop :=
  List.NoDup own /\ incl own (map fst (DState.d_blocks d)) /\ List.NoDup (map fst (DState.d_blocks d))
  /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
  /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + n <= 2 ^ 32.
Definition wh_exit (d : DS) (own : list N) (es : list ZHooksD.zev) (d1 : DS) : Prop :=
  GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es /\ GzKeepSeqP.gz_oldkeep d d1
  /\ DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
  /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
  /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)).

Lemma wh_run_eq : forall {A} (m m' : GH -> SMG A) (d : DS) st (Q : A * DS -> PState -> machine_state -> Prop) ms,
  m HK (ZHooksS.gs0 d) = m' HK (ZHooksS.gs0 d) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H.
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m d).
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m' d) in H.
  rewrite E. exact H.
Qed.

Lemma wh_ret : forall (A : Type) (x : A) (d : DS) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) ms,
  Q (x, d) st ms -> implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret x) d) st Q ms.
Proof.
  intros A x d st Q ms H.
  apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS A ZHooksD.G0 x d st Q ms)).
  apply implM_ret. apply evt_done. exact H.
Qed.

Definition wh_KR {A} (k : GH -> SMG A) (gh : ZHooksS.zgS) : Prop :=
  exists b gh', k HK gh = Prog.MRet (b, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.

Ltac wh_kret := eexists; eexists; split; [reflexivity| split; reflexivity].

Lemma wh_runLd_at : forall {A} (nt : A -> Z) j (m : GH -> SMG A) own R (d : DS),
  GzRunFacts.gz_runLd nt j ZHooksD.G0 m own R -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  exists a gh1 es, m HK (ZHooksS.gs0 d) = Prog.MRet (a, gh1) /\ ZHooksS.gs_log gh1 = rev es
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

Lemma wh_seq : forall {A} (m1 : GH -> SMG A) (k : A -> GH -> SMG (Z * gzst)) (n : Z) (own : list N)
    (P : A -> list ZHooksD.zev -> Prop) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : A * DS -> PState -> machine_state -> Prop),
  (exists a gh1 es, m1 HK (ZHooksS.gs0 d) = Prog.MRet (a, gh1) /\ ZHooksS.gs_log gh1 = rev es
     /\ ZHooksS.gs_sched32 gh1 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh1 = DState.d_cfg d
     /\ GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es
     /\ ZHooksS.gs_tick gh1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
     /\ Z.of_nat (GzRunS.gz_ntick es) <= n /\ SysState.sys_wf (ZHooksS.gs_sys gh1) /\ P a es) ->
  (forall a es, P a es -> forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) -> wh_KR (k a) gh) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
  wh_ids_ok d own n ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1, P a es -> wh_exit d own es d1 -> Q1 (a, d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k a) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => k a hk)) d) st Q ms.
Proof.
  intros A m1 k n own P d st Q ms Q1 R1 KR KL IDS Hi HC.
  destruct R1 as (a & gh1 & es & E1 & EL & Esch & Ecfg & EV & Etk & Ent & SW1 & HP).
  destruct IDS as (NDO & INC & ND & LT & T0 & TR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free PS _ ZHooksD.G0 m1 n d own st Q1 ms a gh1 es
                E1 EL EV Ent NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  destruct (KR a es HP (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) SW1) as (b & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, k a HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (b, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (KL a _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0 m1 k d a t1 s1 e1 l1 b t2 s2 e2 l2 st _ Q ms
           E1 E2l Hi').
  intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
  apply (HC a es d1 st1 ms1 HP); [| exact HQ1].
  split; [exact EV|]. split; [exact OK|]. split; [rewrite Ean; exact Etk|].
  split; [exact Esc1|]. split; [exact Ecf1|]. rewrite Edt. exact SW1.
Qed.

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
    unfold ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd]. exact E2.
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

Lemma wh_len0 : forall g a src (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  Q ((0, g), d) st ms -> implM PS (GzWriteS.gz_write_z g a src 0 d) st Q ms.
Proof.
  intros g a src d st Q ms H. unfold GzWriteS.gz_write_z.
  apply (wh_run_eq _ (fun _ => ZIface.sret (0, g)) d st Q ms); [reflexivity| exact (wh_ret _ (0, g) d st Q ms H)].
Qed.

Lemma wh_noinit : forall g a src len (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  len <> 0 -> gz_size g <> 0 ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 a src len (0, g) hk) d) st Q ms ->
  implM PS (GzWriteS.gz_write_z g a src len d) st Q ms.
Proof.
  intros g a src len d st Q ms Hl Hs H. unfold GzWriteS.gz_write_z.
  apply (wh_run_eq _ (fun hk => wh_k1 a src len (0, g) hk) d st Q ms); [| exact H].
  cbv beta. rewrite (WK.write_k_eq HK _ _ g a src len Hl). rewrite (proj2 (Z.eqb_neq _ _) Hs). reflexivity.
Qed.

Lemma wh_init_seq : forall g a src len (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> 0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> wh_ids_ok d (gz_blks g) 7 ->
  implM PS (GzWriteS.gz_init_z g d) st Q1 ms ->
  (forall r g1 es d1 st1 ms1,
     GzCompRunPf.irel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) ->
     Z.of_nat (GzRunS.gz_ntick es) <= 7 -> wh_exit d (gz_blks g) es d1 ->
     Q1 ((r, g1), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 a src len (r, g1) hk) d1) st1 Q ms1) ->
  implM PS (GzWriteS.gz_write_z g a src len d) st Q ms.
Proof.
  intros g a src len d st Q ms Q1 WW Hs0 LN LS BS SW IDS Hi HC.
  unfold GzWriteS.gz_write_z.
  apply (wh_run_eq _ (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => wh_k1 a src len rg hk))
           d st Q ms).
  { cbv beta. rewrite (WK.write_k_eq HK _ _ g a src len ltac:(lia)). rewrite Hs0. reflexivity. }
  apply (wh_seq (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg hk => wh_k1 a src len rg hk) 7 (gz_blks g)
           (fun x es => GzCompRunPf.irel g x (GzRunS.gz_kept (gz_blks g) es) /\ Z.of_nat (GzRunS.gz_ntick es) <= 7)
           d st Q ms Q1).
  - destruct (wh_runLd_at _ _ _ _ _ d (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ (GzCompRunPf.init_runL6 g WW Hs0)) SW)
      as (x & gh1 & es & E & EL & Es & Ec & EV & Et & En & SW1 & Hw).
    exists x, gh1, es. cbv beta in En.
    split; [exact E|]. split; [exact EL|]. split; [exact Es|]. split; [exact Ec|]. split; [exact EV|].
    split; [exact Et|]. split; [exact En|]. split; [exact SW1|]. split; [exact Hw | exact En].
  - intros [r g1] es ((Hw & RS & _) & _) gh SW'. cbn [fst snd] in RS.
    apply wh_k1_run; [exact (proj1 Hw)| | exact LN| exact LS| exact BS| exact SW'].
    cbn [fst snd]. intros Hr. destruct RS as [(E0 & _)|(_ & NZ)]; [exact (False_ind _ (Hr E0))| exact NZ].
  - intros x. apply wh_k1_lfr.
  - exact IDS.
  - exact Hi.
  - intros [r g1] es d1 st1 ms1 (Hw & Ent) EX HQ1.
    exact (HC r g1 es d1 st1 ms1 Hw Ent EX HQ1).
Qed.

Lemma wh_k1_fail : forall a src len g1 (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  Q ((0, g1), d) st ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 a src len (-1, g1) hk) d) st Q ms.
Proof.
  intros a src len g1 d st Q ms H.
  apply (wh_run_eq _ (fun _ => ZIface.sret (0, g1)) d st Q ms); [reflexivity| exact (wh_ret _ _ d st Q ms H)].
Qed.

Lemma wh_skip0 : forall a src len r g1 (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  r <> -1 -> gz_skip g1 = 0 ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 a src len (0, g1) hk) d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 a src len (r, g1) hk) d) st Q ms.
Proof.
  intros a src len r g1 d st Q ms Hr Hsk H.
  apply (wh_run_eq _ (fun hk => wh_k2 a src len (0, g1) hk) d st Q ms); [| exact H].
  cbv beta. unfold wh_k1, WK.write_k. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hr), Hsk. reflexivity.
Qed.

Lemma wh_zero_runLd : forall g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
  GzRunFacts.gz_runLd GzCompRunPf.ntz 1 ZHooksD.G0
    (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (GzCompRunPf.zrel_pb g (gz_blks g)).
Proof.
  intros g WW NZ. assert (E : (gz_size g =? 0) = false) by (apply Z.eqb_neq; exact NZ).
  unfold gz_zero_m. rewrite E. exact (GzCompRunPf.zero_rest_pb g (gz_blks g) WW NZ (Permutation_refl _)).
Qed.

Lemma wh_zero_seq : forall a src len r g1 (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
  r <> -1 ->
  GzWriteRun.gz_wokw g1 -> gz_size g1 <> 0 -> gz_skip g1 <> 0 -> 0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> wh_ids_ok d (gz_blks g1) 1 ->
  implM PS (GzWriteS.gz_zero_z g1 d) st Q1 ms ->
  (forall r2 g2 es d1 st1 ms1,
     GzCompRunPf.zrel_pb g1 (gz_blks g1) (r2, g2) (GzRunS.gz_kept (gz_blks g1) es) ->
     Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz (r2, g2) -> wh_exit d (gz_blks g1) es d1 ->
     Q1 ((r2, g2), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 a src len (r2, g2) hk) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 a src len (r, g1) hk) d) st Q ms.
Proof.
  intros a src len r g1 d st Q ms Q1 Hr WW NZ Hsk LN LS BS SW IDS Hi HC.
  apply (wh_run_eq _ (fun hk => ZIface.sbind (gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
                                  (fun rg => wh_k2 a src len rg hk)) d st Q ms).
  { cbv beta. unfold wh_k1, WK.write_k. cbv beta iota.
    rewrite (proj2 (Z.eqb_neq _ _) Hr), (proj2 (Z.eqb_neq _ 0) Hsk). reflexivity. }
  apply (wh_seq (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
           (fun rg hk => wh_k2 a src len rg hk) 1 (gz_blks g1)
           (fun x es => GzCompRunPf.zrel_pb g1 (gz_blks g1) x (GzRunS.gz_kept (gz_blks g1) es)
                        /\ Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz x) d st Q ms Q1).
  - destruct (wh_runLd_at _ _ _ _ _ d (wh_zero_runLd g1 WW NZ) SW)
      as (x & gh1 & es & E & EL & Es & Ec & EV & Et & En & SW1 & Hz).
    pose proof (GzCompRunPf.ntz_le1 x) as N1.
    exists x, gh1, es. split; [exact E|]. split; [exact EL|]. split; [exact Es|]. split; [exact Ec|].
    split; [exact EV|]. split; [exact Et|]. split; [lia|]. split; [exact SW1|]. split; [exact Hz | exact En].
  - intros [r2 g2] es (((WW2 & _ & _ & Es2 & _) & _) & _) gh SW'. cbn [snd] in WW2, Es2.
    apply wh_k2_run; [exact WW2| cbn [snd]; rewrite Es2; exact NZ| exact LN| exact LS| exact BS| exact SW'].
  - intros x. apply wh_k2_lfr.
  - exact IDS.
  - exact Hi.
  - intros [r2 g2] es d1 st1 ms1 (Hz & Ent) EX HQ1. exact (HC r2 g2 es d1 st1 ms1 Hz Ent EX HQ1).
Qed.

Lemma wh_k2_fail : forall a src len g2 (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  Q ((0, g2), d) st ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 a src len (-1, g2) hk) d) st Q ms.
Proof.
  intros a src len g2 d st Q ms H.
  apply (wh_run_eq _ (fun _ => ZIface.sret (0, g2)) d st Q ms); [reflexivity| exact (wh_ret _ _ d st Q ms H)].
Qed.

Lemma wh_k2_buf : forall a src len r g (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  r <> -1 -> len < gz_size g ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
              (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (S (Z.to_nat (2 * len)))) g src
                           len len) d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 a src len (r, g) hk) d) st Q ms.
Proof.
  intros a src len r g d st Q ms Hr Hlt H.
  apply (wh_run_eq _ (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (S (Z.to_nat (2 * len)))) g
                                  src len len) d st Q ms); [| exact H].
  cbv beta. unfold wh_k2. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hr), (proj2 (Z.ltb_lt _ _) Hlt). reflexivity.
Qed.

Lemma wh_k2_dir : forall a src len r g (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  r <> -1 -> gz_size g <= len ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_dir a src len g hk) d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 a src len (r, g) hk) d) st Q ms.
Proof.
  intros a src len r g d st Q ms Hr Hle H.
  apply (wh_run_eq _ (fun hk => wh_dir a src len g hk) d st Q ms); [| exact H].
  cbv beta. unfold wh_k2. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hr), (proj2 (Z.ltb_ge _ _) Hle). reflexivity.
Qed.

#[local] Abbreviation WH := (GzWriteS.gz_whandle PS CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).

Lemma wh_wc : forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst), WH m d LBL p g ->
  GzWriteS.gz_whandle_c PS CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m d LBL p g.
Proof. intros m d LBL p g H. apply GzWriteS.gz_whandle_whandle_c. exact H. Qed.

Lemma wh_zbytes_len : forall l, length (zbytes l) = length l.
Proof. intros l. unfold zbytes. induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma wh_vals : GzWriteDSU.GZWRITE_DEPTH_U = 16704 /\ GzWriteDSU.GZINIT_DEPTH_U = 16400 /\ GzWriteDSU.GZZERO_DEPTH_U = 16640
  /\ GzWriteDS.GZINIT_TICKS_D = 8 /\ GzWriteDS.GZZERO_TICKS_D = 16 /\ GzWriteDS.GZWRITE_TICKS_D = 24
  /\ GzWriteDS.GZ_RUN_TICKS_D = 8.
Proof.
  pose proof GzWriteDS.depths_values_P as (_ & A & _ & _ & B & C & _ & _).
  pose proof GzWriteDS.ticks_values_D as (D & E & _).
  split; [exact C|]. split; [exact A|]. split; [exact B|]. split; [reflexivity|]. split; [exact D|].
  split; [exact E | reflexivity].
Qed.

Lemma wh_ra40 : bv_unsigned (wz WB.GWR_4c) mod 2 = 0.
Proof. unfold WB.GWR_4c. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma wh_ra58 : bv_unsigned (wz WB.GWR_64) mod 2 = 0.
Proof. unfold WB.GWR_64. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma wh_ret40 : ret_pc (wz WB.GWR_4c) = wz WB.GWR_4c.
Proof. unfold WB.GWR_4c. apply ret_pc_even; [lia | reflexivity]. Qed.
Lemma wh_ret58 : ret_pc (wz WB.GWR_64) = wz WB.GWR_64.
Proof. unfold WB.GWR_64. apply ret_pc_even; [lia | reflexivity]. Qed.

Lemma wh_cells_ss : forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte),
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells PS m (p + 40) [C4 (wz (gz_size g))] /\ rw_cells PS m (p + 112) [C8 (wz (gz_skip g))].
Proof.
  intros m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  pose proof (GK.gzk_cells_nth PS m p _ 7%nat Hc ltac:(cbn [gz_cells length]; lia)) as C7.
  pose proof (GK.gzk_cells_nth PS m p _ 22%nat Hc ltac:(cbn [gz_cells length]; lia)) as C22.
  cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in C7, C22.
  change (Z.of_nat 40) with 40 in C7. change (Z.of_nat 112) with 112 in C22.
  split; [exact C7 | exact C22].
Qed.

Section WriteHeadU.
  Context {rc : runConstT}.

  Let HINIT := @AsmGzCloseU.d6_init rc GzWriteDSU.GZINIT_DEPTH_U GzWriteDS.GZINIT_TICKS_D (Z.le_refl _) (Z.le_refl _).
  Let HZERO := @ClosedArmsU238.zero_U rc.

  #[local] Abbreviation CPRE := (@GzCallP.gz_call_pre rc PS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU
                                   CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U).
  #[local] Abbreviation CPOST := (GzCallP.gz_call_post PS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                                    CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU).
  #[local] Abbreviation WPOST := (GzWriteS.gz_w_post PS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
                                    CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU WH).
  #[local] Abbreviation INVW := (HN.INVW CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                                   CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU).
  #[local] Abbreviation ENTRY := (HN.gzw_entry CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU CC.gzc_rauxv_okU CC.gzc_RATPU
                                    CC.gzc_prelro0U).

  Lemma HLAWS : HN.GZW_LAWS CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
    CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact WriteLawsU.gzw_laws_c. Qed.

  Lemma HI_INIT : HN.gzw_inv_init_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.gzw_inv_init CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC). Qed.
  Lemma HI_PRE : HN.gzw_inv_pre_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.gzw_inv_pre CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU). Qed.
  Lemma HI_POST : HN.gzw_inv_post_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.gzw_inv_post CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC). Qed.
  Lemma HI_EXIT : HN.gzw_inv_exit_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.gzw_inv_exit CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC). Qed.
  Lemma HI_BYTES : HN.gzw_inv_bytes_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.gzw_inv_bytes CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC). Qed.
  Lemma HI_CPE : HN.GZW_LAWS CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
    CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC ->
    forall (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B p : Z)
           (g0 : gzst) (s0 s1 s2 s3 s4 s5 : word) (j : word) (m1 m : mem) (st : PState) (d : DS) (LBL : list block)
           (fc : bv 32) (g : gzst),
      ENTRY m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 ->
      INVW d0 LB LBL0 sp tp lo B p g0 ra s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g ->
      CPOST sp tp LB LBL0 (gzfp (Lof d0 LBL0) p g0) lo m0 st d m LBL fc B.
  Proof.
    intros L m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 j m1 m st d LBL fc g E I.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.inv_cpost_e CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
    CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC L m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 s0 s1 s2 s3 s4 s5 j m1 E m st d LBL fc g I).
  Qed.

  Lemma wh_pre : forall D T (m : mem) st (d : DS) LB LBL ra sp tp fc lo B, CPRE D T m st d LB LBL ra sp tp fc lo B ->
    mem_inv PS m /\ stk PS m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - D
    /\ CC.gzc_RHEAPU st (LB ++ LBL) m /\ ATOP <= lo /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + T < 2 ^ 31
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) /\ bv_unsigned sp <= 2 ^ 47.
  Proof.
    intros D T m st d LB LBL ra sp tp fc lo B PRE.
    pose proof (GzZrTopU.sys_wf_pre D T m st d LB LBL ra sp tp fc lo B PRE) as SW.
    destruct PRE as ((HR & _ & _ & _ & HSPB & (_ & HSTK & HLOD & HMI & _ & _) & _ & _ & HAT & _) &
                     (_ & _ & _ & _ & HB47 & _ & _ & _ & HAN0 & HANT & _ & (HFA & HND))).
    split; [exact HMI|]. split; [exact HSTK|]. split; [exact HLOD|]. split; [exact HR|]. split; [exact HAT|].
    split; [exact HAN0|]. split; [exact HANT|]. split; [exact HND|]. split; [exact HFA|]. split; [exact SW | lia].
  Qed.

  Lemma wh_exit_1b4 : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState)
      (d : DS) (LB LBL : list block) (p : Z) (g : gzst) (lo B : Z) (m1 : mem) (j : word)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (g' : gzst)
      (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) (F' : bvmap 5 word),
    ENTRY m st d LB LBL ra sp tp fc lo B m1 ->
    INVW d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g' -> WH m' d' LBL' p g' ->
    DState.d_alloc_n d' < 2 ^ 31 -> 64 <= bv_unsigned sp ->
    evt PS (WPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((0, g'), d') st')
      (MS (mkR x1 (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 (wz 0) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
               s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F' (wz WB.GWR_21c) fc' None m' (seg_rom PS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 j m' st' d' LBL' fc' g'
      x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 F' HENT INV HW HA HSP.
    assert (SPR : 0 <= bv_unsigned sp < 2 ^ 64)
      by (pose proof (bv_unsigned_in_range _ sp) as R; unfold bv_modulus in R; exact R).
    pose proof wh_vals as (EWD & _).
    pose proof (HI_PRE d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g' 0 0 (wz 0) INV
                  ltac:(lia) ltac:(rewrite EWD; lia) ltac:(lia) ltac:(lia)
                  ltac:(rewrite unsigned_lit by lia; reflexivity)) as PRE0.
    destruct (wh_pre 0 0 m' st' d' LB LBL' (wz 0) (HN.gzw_spk sp) tp fc' lo B PRE0) as (MI & ST & HLO0 & _).
    unfold HN.gzw_spk in ST, HLO0. rewrite unsigned_lit in ST, HLO0 by lia.
    pose proof INV as (_ & _ & _ & _ & _ & FR & _).
    eapply (WB.wr_epi _ (bv_unsigned sp) lo ra s0 s1 s2 s3 s4 s5 s6 m' F' fc'); [exact MI | exact ST | lia | exact FR |].
    intros _.
    rewrite (Z_to_bv_bv_unsigned sp).
    apply evt_done.
    exact (HI_EXIT HLAWS m st d LB LBL ra sp gp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s6 m1 0 g' m' st' d' LBL'
             fc' x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' HENT INV HW).
  Qed.

  Section Walk.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS)
            (LB LBL : list block) (p : Z) (g : gzst) (buf len : Z) (src : list Z) (lo B : Z) (m1 : mem) (j : word).
  Hypothesis HENT : ENTRY m st d LB LBL ra sp tp fc lo B m1.
  Hypothesis HINV1 : INVW d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1 m1 st d LBL fc g.
  Hypothesis HWH1 : WH m1 d LBL p g.
  Hypothesis HWB : @WriteSpecU.wr_buf_stmt rc.
  Hypothesis HWD : @WriteSpecU.wr_dir_stmt rc.
  Hypothesis HP0 : 0 < p.
  Hypothesis HP8 : p mod 8 = 0.
  Hypothesis HPH : p + 248 <= 2 ^ 64.
  Hypothesis HL : 0 < len < 2 ^ 31.
  Hypothesis HB0 : 0 < buf.
  Hypothesis HB1 : buf + len < 2 ^ 63.
  Hypothesis HLS : len <= Z.of_nat (length src).
  Hypothesis HSRC : Forall (fun b => 0 <= b < 256) src.
  Hypothesis HBY : bytes_at PS m buf (zbytes src).
  Hypothesis HKEPT : GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB sp tp buf len.
  Hypothesis HWIN : forall x, buf <= x < buf + len -> ~ gzfp (Lof d LBL) p g x.
  Hypothesis HPOS : gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX.
  Hypothesis HSP : 16704 <= bv_unsigned sp < 2 ^ 64.
  Hypothesis HLO : lo <= bv_unsigned sp - 16704.
  Hypothesis HBUD : DState.d_alloc_n d + 24 < 2 ^ 31.
  Hypothesis HAN : 0 <= DState.d_alloc_n d.

  #[local] Abbreviation INV := (INVW d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation WQ := (WPOST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d).

  Lemma wh_mem : forall m' st' d' LBL' fc' g', INV m' st' d' LBL' fc' g' -> DState.d_alloc_n d' < 2 ^ 31 ->
    mem_inv PS m' /\ stk PS m' lo (bv_unsigned sp + -64) /\ CC.gzc_RHEAPU st' (LB ++ LBL') m' /\ ATOP <= lo
    /\ 0 <= DState.d_alloc_n d' /\ List.NoDup (map fst (DState.d_blocks d'))
    /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d') (DState.d_blocks d')
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d')).
  Proof.
    intros m' st' d' LBL' fc' g' INV' HA.
    pose proof wh_vals as (EWD & _).
    pose proof (HI_PRE d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g' 0 0 (wz 0) INV'
                  ltac:(lia) ltac:(rewrite EWD; lia) ltac:(lia) ltac:(lia)
                  ltac:(rewrite unsigned_lit by lia; reflexivity)) as PRE0.
    destruct (wh_pre 0 0 m' st' d' LB LBL' (wz 0) (HN.gzw_spk sp) tp fc' lo B PRE0)
      as (MI & ST & _ & RH & HAT & AN & _ & ND & FA & SW & _).
    unfold HN.gzw_spk in ST. rewrite unsigned_lit in ST by lia.
    split; [exact MI|]. split; [exact ST|]. split; [exact RH|]. split; [exact HAT|]. split; [exact AN|].
    split; [exact ND|]. split; [exact FA | exact SW].
  Qed.

  Lemma wh_win : forall m' st' d' LBL' fc' g', INV m' st' d' LBL' fc' g' -> WH m' d' LBL' p g' ->
    DState.d_alloc_n d' < 2 ^ 31 ->
    forall x, buf <= x < buf + len -> ~ gzfp (Lof d' LBL') p g' x.
  Proof.
    intros m' st' d' LBL' fc' g' INV' HW' HA x Hx Hfp.
    pose proof INV' as (_ & _ & _ & _ & IFP & _ & IST & _).
    destruct (wh_mem m' st' d' LBL' fc' g' INV' HA) as (_ & _ & RH & HAT & _).
    destruct (IFP x Hfp) as [HXe | HN0]; [exact (HWIN x Hx HXe)|].
    assert (HIN1 : exists k, In k LBL' /\ blk_addr k <= x < blk_addr k + blk_size k).
    { destruct Hfp as [Hst | (b & k & Hb & _ & Ek & Hk)]; [exact (IST x Hst)|].
      destruct HW' as (_ & _ & _ & _ & (_ & HIN & _)).
      destruct (HIN b Hb) as (k' & Ek' & Ik'). rewrite Ek in Ek'. injection Ek' as <-.
      exists k. split; [exact Ik' | exact Hk]. }
    destruct HIN1 as (k & Ik & Hk).
    assert (IkA : In k (LB ++ LBL')) by (apply in_or_app; right; exact Ik).
    destruct (CC.gzc_rheap_belowU st' (LB ++ LBL') m' k RH IkA) as (_ & _ & Hbel).
    assert (Hlt : x < bv_unsigned sp) by lia.
    assert (HnLB : ~ GzCallP.gz_in_blks LB x).
    { intros (k2 & Ik2 & Hk2). apply HN0. exists k2. split; [apply in_or_app; left; exact Ik2 | exact Hk2]. }
    exact (GzRpresFreshU.gz_rclient_freshU st' LB (LB ++ LBL') m' (bv_unsigned sp) x RH
             (ex_intro _ k (conj IkA Hk)) HnLB Hlt (proj1 (HKEPT x Hx))).
  Qed.

  Lemma wh_mk_inv : forall m' st' d' LBL' fc' g', INV m' st' d' LBL' fc' g' -> WH m' d' LBL' p g' -> gz_size g' <> 0 ->
    DState.d_alloc_n d' <= DState.d_alloc_n d + 16 ->
    gz_pos g' + gz_skip g' + gz_have g' + len <= GZ_OFF_MAX ->
    WriteSpecU.wr_inv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B
      m' st' d' LBL' g' fc' j.
  Proof.
    intros m' st' d' LBL' fc' g' INV' HW' NZ HA PB.
    pose proof wh_vals as (_ & _ & _ & _ & _ & _ & ER).
    assert (HA' : DState.d_alloc_n d' < 2 ^ 31) by lia.
    assert (HA2 : DState.d_alloc_n d' <= DState.d_alloc_n d + 2 * GzWriteDS.GZ_RUN_TICKS_D) by (rewrite ER; lia).
    destruct (wh_mem m' st' d' LBL' fc' g' INV' HA') as (MI & ST & _).
    pose proof INV' as (_ & _ & BK & LK & _ & FR & _ & AN).
    assert (ST' : stk PS m' lo (bv_unsigned sp - 64))
      by (replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) by lia; exact ST).
    assert (FR' : rw_cells PS m' (bv_unsigned sp - 64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      by (replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) by lia; exact FR).
    assert (CP : CPOST sp tp LB LBL (gzfp (Lof d LBL) p g) lo m st' d' m' LBL' fc' B)
      by exact (HI_CPE HLAWS m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g' HENT INV').
    assert (BY : bytes_at PS m' buf (zbytes (GzWrite_m.zfirst len src))).
    { unfold GzWrite_m.zfirst, zbytes. rewrite <- firstn_map.
      pose proof HBY as B0. rewrite <- (firstn_skipn (Z.to_nat len) (zbytes src)) in B0.
      apply bytes_at_app in B0 as [B0 _].
      eapply (HI_BYTES HLAWS m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g' buf _ HENT INV' B0).
      all: rewrite length_firstn, wh_zbytes_len, Nat.min_l by lia; rewrite Z2Nat.id by lia; assumption. }
    pose proof (wh_win m' st' d' LBL' fc' g' INV' HW' HA') as WIN.
    exact (conj (proj1 HENT) (conj MI (conj ST' (conj FR' (conj CP (conj BK (conj LK (conj HW' (conj NZ
             (conj (conj AN HA2) (conj HL (conj HB0 (conj HB1 (conj HLS (conj HSRC (conj BY (conj HBY (conj HKEPT (conj WIN (conj HWIN
             (conj PB (ex_intro _ m1 (conj HENT INV'))))))))))))))))))))))).
  Qed.

  Lemma wh_low m' d' LBL' g' : WH m' d' LBL' p g' -> GzBoundS.gz_lowU g'.
  Proof.
    intros (_ & (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                _ & _ & _ & _ & _ & _ & Hr0 & _) & _).
    destruct Hr0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Low _]).
    exact Low.
  Qed.

  Lemma wh_at60 : forall (r : Z) m' st' d' LBL' fc' g'
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F' : bvmap 5 word),
    INV m' st' d' LBL' fc' g' -> WH m' d' LBL' p g' -> gz_size g' <> 0 -> r <> -1 ->
    DState.d_alloc_n d' <= DState.d_alloc_n d + 16 ->
    gz_pos g' + gz_skip g' + gz_have g' + len <= GZ_OFF_MAX ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 buf src len (r, g') hk) d') st' WQ
      (MS (mkR x1 (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf) s3
               s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F' (wz WB.GWR_6c) fc' None m' (seg_rom PS)).
  Proof.
    intros r m' st' d' LBL' fc' g' x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' INV' HW' NZ Hr HA PB.
    pose proof (wh_mk_inv m' st' d' LBL' fc' g' INV' HW' NZ HA PB) as WI.
    pose proof HW' as (_ & Hrep & _).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      _ & Hc & _ & _ & _ & _ & Hr0 & _).
    destruct (wh_cells_ss m' p g' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CS & _).
    assert (SR : 0 <= gz_size g' < 2 ^ 32) by (destruct Hr0 as (_ & _ & _ & _ & U & _); exact U).
    assert (Esp : wz (bv_unsigned sp + -64) = wz (bv_unsigned sp - 64)) by (f_equal; lia).
    destruct (Z_lt_ge_dec len (gz_size g')) as [Hlt|Hge].
    - apply (wh_k2_buf buf src len r g' d' st' WQ _ Hr Hlt).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (WB.wr_buf _ p len (gz_size g')); [exact HP0 | exact HPH | exact SR | lia | exact Hlt | exact CS |].
      apply evt_done. rewrite Esp.
      exact (HWB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B m' st' d' LBL' g' fc'
               j x1 x5 x6 x7 (wz (gz_size g')) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' WI (conj HP0 HP8) (wh_low _ _ _ _ HW') Hlt).
    - apply (wh_k2_dir buf src len r g' d' st' WQ _ Hr ltac:(lia)).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (WB.wr_dir _ p len (gz_size g')); [exact HP0 | exact HPH | exact SR | lia | lia | exact CS |].
      apply evt_done. rewrite Esp.
      exact (HWD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B m' st' d' LBL' g' fc'
               j x1 x5 x6 x7 (wz (gz_size g')) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' WI (conj HP0 HP8) (wh_low _ _ _ _ HW') ltac:(lia)).
  Qed.

  Lemma wh_after_zero : forall m' st' d' LBL' fc' g' (r2 : Z) g2 es d2 st2 ms2,
    INV m' st' d' LBL' fc' g' -> WH m' d' LBL' p g' -> gz_size g' <> 0 ->
    DState.d_alloc_n d' <= DState.d_alloc_n d + 8 ->
    gz_pos g' + gz_skip g' + gz_have g' + len <= GZ_OFF_MAX ->
    GzCompRunPf.zrel_pb g' (gz_blks g') (r2, g2) (GzRunS.gz_kept (gz_blks g') es) ->
    Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz (r2, g2) -> wh_exit d' (gz_blks g') es d2 ->
    WPOST (wz WB.GWR_64) (wz (bv_unsigned sp + -64)) gp tp (wz len) (wz p) (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11
      LB LBL' lo B p m' g' d' ((r2, g2), d2) st2 ms2 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k2 buf src len (r2, g2) hk) d2) st2 WQ ms2.
  Proof.
    intros m' st' d' LBL' fc' g' r2 g2 es d2 st2 ms2 INV' HW' NZ HA PB Hz Ent EX HQ1.
    destruct (wh_mem m' st' d' LBL' fc' g' INV' ltac:(lia)) as (_ & _ & _ & _ & AN & _).
    destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2
                     & Ems & CP & BK & LK & HW2).
    subst ms2.
    destruct Hz as ((WW2 & PERM & Eself & Esz & _ & _ & D1) & PBz & _). cbn [fst snd] in WW2, PERM, Eself, Esz, D1, PBz.
    destruct EX as (EV & OK & Ean & Esc & Ecf & SW2).
    assert (Hnt : Z.of_nat (GzRunS.gz_ntick es) <= 1) by (pose proof (GzCompRunPf.ntz_le1 (r2, g2)); lia).
    assert (BREL : forall b0, In b0 (gz_blks g2) -> In b0 (gz_blks g') \/ DState.d_alloc_n d' <= Z.of_N b0).
    { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
      exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d') (gz_blks g') b0 AN ltac:(lia) EV Hb0). }
    assert (AM : DState.d_alloc_n d' <= DState.d_alloc_n d2 <= DState.d_alloc_n d' + 1).
    { rewrite Ean. unfold GzRunFacts.gz_tick_end.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    pose proof (HI_POST HLAWS m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g'
                  m2 st2 d2 LBL2 fc2 g2 HENT INV' (wh_wc _ _ _ _ _ HW') CP BK LK OK (wh_wc _ _ _ _ _ HW2) Eself BREL
                  Esc Ecf (proj1 AM)) as INV2.
    assert (PB2 : gz_pos g2 + gz_skip g2 + gz_have g2 + len <= GZ_OFF_MAX).
    { pose proof HW' as (_ & Hrep & _).
      destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        _ & _ & _ & _ & _ & _ & Hr0 & _).
      destruct Hr0 as (U & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PBg).
      destruct (PBz PBg U) as (_ & _ & Es). unfold GzBoundS.gz_sum in Es. lia. }
    rewrite wh_ret58.
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    destruct D1 as [(E0 & _) | (E1 & _)]; subst r2.
    - eapply (WB.wr_zok _ 0); [lia | lia |].
      apply evt_done.
      exact (wh_at60 0 m2 st2 d2 LBL2 fc2 g2 (wz WB.GWR_64) u0 u1 u2 (wz 0) (wz (-1)) ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F2
               INV2 HW2 ltac:(rewrite Esz; exact NZ) ltac:(lia) ltac:(lia) PB2).
    - eapply WB.wr_zerr.
      eapply evt_mono;
        [exact (wh_exit_1b4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 j m2 st2 d2 LBL2
                  fc2 g2 (wz WB.GWR_64) u0 u1 u2 (wz p) (wz (-1)) (wz (-1)) ua2 ua3 ua4 ua5 ua6 ua7 (wz buf) s3 s4 s5
                  u3 u4 u5 u6 F2 HENT INV2 HW2 ltac:(lia) ltac:(lia)) |].
      intros ms3 H3. exact (wh_k2_fail buf src len g2 d2 st2 WQ ms3 H3).
  Qed.

  Lemma wh_at48 : forall (r : Z) m' st' d' LBL' fc' g'
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F' : bvmap 5 word),
    INV m' st' d' LBL' fc' g' -> WH m' d' LBL' p g' -> gz_size g' <> 0 -> r <> -1 ->
    DState.d_alloc_n d' <= DState.d_alloc_n d + 8 ->
    gz_pos g' + gz_skip g' + gz_have g' + len <= GZ_OFF_MAX ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 buf src len (r, g') hk) d') st' WQ
      (MS (mkR x1 (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf) s3
               s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F' (wz WB.GWR_54) fc' None m' (seg_rom PS)).
  Proof.
    intros r m' st' d' LBL' fc' g' x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' INV' HW' NZ Hr HA PB.
    pose proof wh_vals as (EWD & _ & EZD & _ & EZT & _).
    destruct (wh_mem m' st' d' LBL' fc' g' INV' ltac:(lia)) as (_ & _ & _ & _ & AN & ND & FA & SW).
    pose proof HW' as (_ & Hrep & _ & (WW & _) & _).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      _ & Hc & _ & _ & _ & _ & Hr0 & _).
    destruct (wh_cells_ss m' p g' pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (_ & CK).
    destruct Hr0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S64 & _ & _ & _ & _ & ((SK0 & _) & _)).
    destruct (GzZrC9hU.zwh_blks m' d' LBL' p g' HW') as (NDg & INCg).
    destruct (Z.eq_dec (gz_skip g') 0) as [Hs0 | Hsn].
    - apply (wh_skip0 buf src len r g' d' st' WQ _ Hr Hs0).
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      rewrite Hs0 in CK.
      eapply (WB.wr_sk0 _ p); [exact HP0 | exact HPH | exact CK |].
      apply evt_done.
      exact (wh_at60 0 m' st' d' LBL' fc' g' x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' INV' HW' NZ
               ltac:(lia) ltac:(lia) PB).
    - assert (PREZ : CPRE GzWriteDSU.GZZERO_DEPTH_U 15 m' st' d' LB LBL' (wz WB.GWR_64)
                       (HN.gzw_spk sp) tp fc' lo B).
      { apply (HI_PRE d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1 m' st' d' LBL' fc' g' _ _ (wz WB.GWR_64) INV');
          [rewrite EZD; lia | rewrite EZD, EWD; lia | lia | lia | exact wh_ra58]. }
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply (WB.wr_sknz _ p (gz_skip g')); [exact HP0 | exact HPH | exact S64 | exact Hsn | exact CK |].
      apply evt_done.
      apply (wh_zero_seq buf src len r g' d' st' WQ _
               (WPOST (wz WB.GWR_64) (wz (bv_unsigned sp + -64)) gp tp (wz len) (wz p) (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11
                  LB LBL' lo B p m' g' d')
               Hr WW NZ Hsn HL HLS HSRC SW).
      + split; [exact NDg|]. split; [exact INCg|]. split; [exact ND|]. split; [exact FA|]. split; [exact AN | lia].
      + exact (HZERO (wz WB.GWR_64) (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 (wz len) (wz p) (wz p) x11 x12 x13 x14
                 x15 x16 x17 (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 F' fc' m' st' d' LB LBL' p g' lo B
                 ltac:(apply unsigned_lit; lia) HW' ltac:(lia) PREZ).
      + intros r2 g2 es d2 st2 ms2 Hz Ent EX HQ1.
        exact (wh_after_zero m' st' d' LBL' fc' g' r2 g2 es d2 st2 ms2 INV' HW' NZ HA PB Hz Ent EX HQ1).
  Qed.

  Lemma wh_after_init : forall (r : Z) g1 es d1 st1 ms1,
    GzCompRunPf.irel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) -> Z.of_nat (GzRunS.gz_ntick es) <= 7 ->
    wh_exit d (gz_blks g) es d1 ->
    WPOST (wz WB.GWR_4c) (wz (bv_unsigned sp + -64)) gp tp (wz len) (wz p) (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11
      LB LBL lo B p m1 g d ((r, g1), d1) st1 ms1 ->
    implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wh_k1 buf src len (r, g1) hk) d1) st1 WQ ms1.
  Proof.
    intros r g1 es d1 st1 ms1 IR Ent EX HQ1.
    destruct HQ1 as (u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & LBL2
                     & Ems & CP & BK & LK & HW2).
    subst ms1.
    destruct IR as ((WW1 & PERM & Eself & _) & RS & Ek & Ep & Eh). cbn [fst snd] in WW1, PERM, Eself, RS, Ek, Ep, Eh.
    destruct EX as (EV & OK & Ean & Esc & Ecf & SW1).
    assert (BREL : forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b0).
    { intros b0 Hb0. apply (Permutation_in _ PERM) in Hb0.
      exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d) (gz_blks g) b0 HAN ltac:(lia) EV Hb0). }
    assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 7).
    { rewrite Ean. unfold GzRunFacts.gz_tick_end.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
    pose proof (HI_POST HLAWS m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 m1 m1 st d LBL fc g
                  m2 st1 d1 LBL2 fc2 g1 HENT HINV1 (wh_wc _ _ _ _ _ HWH1) CP BK LK OK (wh_wc _ _ _ _ _ HW2) Eself BREL
                  Esc Ecf (proj1 AM)) as INV2.
    rewrite wh_ret40.
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    destruct RS as [(E1 & _) | (E0 & NZ1)]; subst r.
    - eapply WB.wr_ierr.
      eapply evt_mono;
        [exact (wh_exit_1b4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 j m2 st1 d1 LBL2
                  fc2 g1 (wz WB.GWR_4c) u0 u1 u2 (wz p) (wz (-1)) (wz (-1)) ua2 ua3 ua4 ua5 ua6 ua7 (wz buf) s3 s4 s5
                  u3 u4 u5 u6 F2 HENT INV2 HW2 ltac:(lia) ltac:(lia)) |].
      intros ms3 H3. exact (wh_k1_fail buf src len g1 d1 st1 WQ ms3 H3).
    - eapply (WB.wr_iok _ 0); [lia | lia |].
      apply evt_done.
      exact (wh_at48 0 m2 st1 d1 LBL2 fc2 g1 (wz WB.GWR_4c) u0 u1 u2 (wz 0) (wz (-1)) ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F2
               INV2 HW2 NZ1 ltac:(lia) ltac:(lia) ltac:(rewrite Ep, Ek, Eh; exact HPOS)).
  Qed.

  Lemma wh_at_init : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F' : bvmap 5 word),
    gz_size g = 0 ->
    implM PS (GzWriteS.gz_write_z g buf src len d) st WQ
      (MS (mkR (wz WB.GWR_4c) (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 (wz len) (wz p) (wz p) x11 x12 x13 x14 x15 x16 x17
               (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F' (wz AddrUS.f_gz_init) fc None m1 (seg_rom PS)).
  Proof.
    intros x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F' Hs0.
    pose proof wh_vals as (EWD & EID & _ & EIT & _).
    destruct (wh_mem m1 st d LBL fc g HINV1 ltac:(lia)) as (_ & _ & _ & _ & _ & ND & FA & SW).
    pose proof HWH1 as (_ & _ & _ & (WW & _) & _).
    destruct (GzZrC9hU.zwh_blks m1 d LBL p g HWH1) as (NDg & INCg).
    assert (PREI : CPRE GzWriteDSU.GZINIT_DEPTH_U GzWriteDS.GZINIT_TICKS_D m1 st d LB LBL (wz WB.GWR_4c) (HN.gzw_spk sp) tp
                     fc lo B).
    { apply (HI_PRE d LB LBL sp tp lo B p g ra s0 s1 s2 s3 s4 s5 s6 m1 m1 st d LBL fc g _ _ (wz WB.GWR_4c) HINV1);
        [rewrite EID; lia | rewrite EID, EWD; lia | rewrite EIT; lia | rewrite EIT; lia | exact wh_ra40]. }
    apply (wh_init_seq g buf src len d st WQ _
             (WPOST (wz WB.GWR_4c) (wz (bv_unsigned sp + -64)) gp tp (wz len) (wz p) (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11
                LB LBL lo B p m1 g d)
             WW Hs0 HL HLS HSRC SW).
    - split; [exact NDg|]. split; [exact INCg|]. split; [exact ND|]. split; [exact FA|]. split; [exact HAN | lia].
    - exact (HINIT (wz WB.GWR_4c) (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 (wz len) (wz p) (wz p) x11 x12 x13 x14 x15 x16
               x17 (wz buf) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 F' fc m1 st d LB LBL p g lo B
               ltac:(apply unsigned_lit; lia) (conj HP0 HP8) HWH1 Hs0 PREI).
    - intros r g1 es d1 st1 ms1 IR Ent EX HQ1. exact (wh_after_init r g1 es d1 st1 ms1 IR Ent EX HQ1).
  Qed.

  Lemma wh_at20 : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    implM PS (GzWriteS.gz_write_z g buf src len d) st WQ
      (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz WB.GWR_24) fc None m1 (seg_rom PS)).
  Proof.
    intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F.
    pose proof HWH1 as (_ & Hrep & _ & (WW & _) & _).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      _ & Hc & _ & _ & _ & _ & Hr0 & _).
    destruct (wh_cells_ss m1 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc) as (CS & _).
    assert (SR : 0 <= gz_size g < 2 ^ 31).
    { pose proof (GzZrC8m.wok_want g (proj1 WW)) as (W2 & W8).
      pose proof (proj1 WW) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZN).
      destruct Hr0 as (_ & _ & _ & _ & U & _). unfold gz_u32 in U.
      destruct (Z.eq_dec (gz_size g) 0) as [E|E]; [lia|]. destruct (ZN E) as (Esw & _). lia. }
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (WB.wr_ptr _ p len (gz_size g)); [exact HP0 | exact HPH | exact HP8 | lia | lia | exact CS |].
    destruct (Z.eq_dec (gz_size g) 0) as [Hs0 | Hsn].
    - rewrite Hs0.
      eapply WB.wr_sz0.
      apply evt_done.
      exact (wh_at_init t0 t1 t2 (wz buf) (wz len) a3 a4 a5 a6 a7 t3 t4 t5 t6 F Hs0).
    - eapply (WB.wr_sznz _ (gz_size g)); [lia | exact Hsn |].
      apply evt_done.
      apply (wh_noinit g buf src len d st WQ _ ltac:(lia) Hsn).
      exact (wh_at48 0 m1 st d LBL fc g ra t0 t1 t2 (wz (gz_size g)) (wz buf) (wz len) a3 a4 a5 a6 a7 t3 t4 t5 t6 F
               HINV1 HWH1 Hsn ltac:(lia) ltac:(lia) HPOS).
  Qed.
  End Walk.

  Theorem gz_write_headU : @WriteSpecU.wr_head_stmt rc.
  Proof.
    intros HWB HWD. unfold GzWriteSUc.gz_write_stmtU.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g buf len src lo B Ha0 [HPTR HP8] Ha1 Ha2 HL HWH HLOW HPOS HBF HBY HLS HSRC HKEPT HWIN PRE.
    assert (E0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    assert (E1 : a1 = wz buf) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned). subst a1.
    assert (E2 : a2 = wz len) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned). subst a2.
    pose proof wh_vals as (EWD & _ & _ & _ & _ & EWT & _).
    destruct (wh_pre _ _ m st d LB LBL ra sp tp fc lo B PRE) as (HMI & HSTK & HLOD & HR & HAT & HAN & HBUD & _ & _ & _ & _).
    rewrite EWD in HLOD. rewrite EWT in HBUD.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPR : 0 <= bv_unsigned sp < 2 ^ 64)
      by (pose proof (bv_unsigned_in_range _ sp) as R; unfold bv_modulus in R; exact R).

    pose proof HWH as (_ & Hrep & _ & _ & HIH).
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k' & Ek' & Ik').
    rewrite Ek in Ek'. injection Ek' as <-.
    pose proof (CC.gzc_rheap_posU st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Ik')) as Hpos.
    destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Ik')) as (_ & _ & Hbel).
    assert (HP0 : 0 < p) by lia.
    assert (HPH : p + 248 <= 2 ^ 64) by lia.
    assert (HSP : 16704 <= bv_unsigned sp < 2 ^ 64) by lia.

    match goal with |- implM _ _ _ ?QQ _ => set (Q := QQ) end.
    replace sp with (wz (bv_unsigned sp)) at 1 by apply Z_to_bv_bv_unsigned.
    refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (WB.wr_pro _ (bv_unsigned sp) lo m F fc ra gp tp t0 t1 t2 s0 s1 (wz p) (wz buf) (wz len) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HMI HSTK ltac:(lia)).
    intros m1 MU WM MI1 ST1 RW1.
    apply evt_done.
    assert (HENT : ENTRY m st d LB LBL ra sp tp fc lo B m1)
      by (split; [exact PRE|]; split; [exact MU|]; split; [exact WM|]; split; [exact MI1 | exact ST1]).
    destruct (HI_INIT HLAWS m st d LB LBL ra sp tp fc lo B p g s0 s1 s2 s3 s4 s5 s6 m1 HENT HWH RW1) as (INV1 & HW1).
    destruct (Z.eq_dec len 0) as [Hl0 | Hln].
    - subst len.
      refine (implM_evt PS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      eapply WB.wr_len0.
      eapply evt_mono;
        [exact (wh_exit_1b4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B m1 s6 m1 st d LBL fc g
                  ra t0 t1 t2 s1 (wz p) (wz buf) (wz 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 F HENT INV1 HW1
                  ltac:(lia) ltac:(lia)) |].
      intros ms3 H3. exact (wh_len0 g buf src d st Q ms3 H3).
    - destruct (HBF ltac:(lia)) as [HB0 HB1].
      assert (HLp : 0 < len < 2 ^ 31) by lia.
      eapply wh_at20; try eassumption; lia.
  Qed.
End WriteHeadU.
