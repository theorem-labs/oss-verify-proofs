(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC4cU GzZrC5U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC3 GzZrC4.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Local Ltac sb H := apply GzZrC3.sbind_mret in H; let x := fresh "x" in let y := fresh "gh" in let E := fresh "E" in
  destruct H as (x & y & E & H); cbv beta in H.

 
Definition F2G_stmt : Prop :=
  forall g gh a gh', GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
    gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g ZW_NO_FLUSH gh = Prog.MRet (a, gh') ->
    fst a = 0 -> gz_avail_in (snd a) = 0.

Lemma f2g_f2 : F2G_stmt -> GzZrC0U.F2_stmt.
Proof. intros H g gh a gh' WW Hs _ _ E H0. exact (H g gh a gh' WW Hs E H0). Qed.

Lemma wok_want : forall g, gz_wok g -> 2 <= gz_want g /\ 2 * gz_want g <= 8388640.
Proof. intros g W. unfold gz_wok in W. destruct W as (_ & W1 & W2 & _). split; [lia| exact W2]. Qed.

 
Lemma gz_init_res0 : forall {G} (hk : ZHooksS.gzhooks G) gzerr (g : gzst) (gh : G) (a : Z * gzst) (gh' : G),
  gz_init_m hk gzerr g gh = Prog.MRet (a, gh') -> fst a = 0 ->
  gz_size (snd a) = gz_want g /\ gz_skip (snd a) = gz_skip g.
Proof.
  intros G hk gzerr g gh a gh' H H0. unfold gz_init_m in H. cbv zeta in H.
  sb H. destruct x as [[bi fi]|].
  - destruct (negb (gz_direct g =? 0)).
    + apply GzZrC3.sret_mret in H. destruct H as [-> _]. split; reflexivity.
    + sb H. destruct x as [[bo fo]|].
      * sb H. destruct x as [od zr]. destruct od as [ds|].
        -- lazymatch type of H with context [if ?c then _ else _] => destruct c end.
           ++ apply GzZrC3.sret_mret in H. destruct H as [-> _]. split; reflexivity.
           ++ sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
        -- sb H. sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
      * sb H. sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
  - sb H. apply GzZrC3.sret_mret in H. destruct H as [-> _]. cbn in H0. discriminate.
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
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzZrC4.zero_loop_lfr].
Qed.

Lemma zk2_lfr : forall garb g1, GzRunFacts.gz_lfr garb (fun hk => zk2 g1 hk).
Proof.
  intros garb g1. unfold zk2.
  apply (GzRunFacts.gz_lfr_bind garb
           (fun hk => if gz_avail_in g1 =? 0 then ZIface.sret (0, g1)
                      else gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 ZW_NO_FLUSH)
           (fun rg hk => zk3 rg hk)).
  - destruct (gz_avail_in g1 =? 0); [apply GzRunFacts.gz_lfr_ret| apply GzZrC4.comp_lfr].
  - intros rg. apply zk3_lfr.
Qed.

Lemma zk1_lfr : forall garb rg, GzRunFacts.gz_lfr garb (fun hk => zk1 rg hk).
Proof.
  intros garb [r g1]. unfold zk1. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply zk2_lfr].
Qed.

Lemma zk3_run : GzZrC0U.CNZ_stmt -> forall rg (gh : ZHooksS.zgS), GzWriteRun.gz_wokw (snd rg) ->
  gz_size (snd rg) <> 0 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zk3 rg HK gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.
Proof.
  intros CNZ [r g2] gh WW Hs SW. cbn [snd] in WW, Hs. unfold zk3. cbv beta iota zeta.
  destruct (r =? -1); [eexists; eexists; split; [reflexivity| auto]|].
  destruct (GzZrC4cU.zero_loop_run CNZ (S (Z.to_nat (gz_skip g2))) true g2 gh WW Hs SW) as (a & gh' & E & Sx & Cx & _).
  exists a, gh'. auto.
Qed.

Lemma zk2_run : GzZrC0U.CNZ_stmt -> forall g1 (gh : ZHooksS.zgS), GzWriteRun.gz_wokw g1 -> gz_size g1 <> 0 ->
  SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zk2 g1 HK gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.
Proof.
  intros CNZ g1 gh WW Hs SW. unfold zk2.
  destruct (gz_avail_in g1 =? 0).
  - exact (zk3_run CNZ (0, g1) gh WW Hs SW).
  - destruct (CNZ g1 ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) Hs (Permutation_refl _) gh SW)
      as ([r g2] & gh1 & es & Erun & _ & Esch & Ecfg & _ & Etk & Ent & _ & _ & SW1 & Hcm).
    destruct Hcm as (WW2 & _ & (_ & Es2 & _) & _). cbn [snd] in WW2, Es2.
    destruct (zk3_run CNZ (r, g2) gh1 WW2 ltac:(cbn [snd]; rewrite Es2; exact Hs) SW1) as (a & gh' & E & Sx & Cx).
    exists a, gh'. split; [| split; [rewrite Sx; exact Esch| rewrite Cx; exact Ecfg]].
    unfold ZIface.sbind. rewrite Erun. cbn [Prog.mbind]. exact E.
Qed.

Lemma zk1_run : GzZrC0U.CNZ_stmt -> forall rg (gh : ZHooksS.zgS), GzWriteRun.gz_wokw (snd rg) ->
  (fst rg <> -1 -> gz_size (snd rg) <> 0) -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', zk1 rg HK gh = Prog.MRet (a, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.
Proof.
  intros CNZ [r g1] gh WW Hs SW. cbn [fst snd] in WW, Hs. unfold zk1. cbv beta iota zeta.
  destruct (Z.eqb_spec r (-1)) as [E|E]; [eexists; eexists; split; [reflexivity| auto]|].
  exact (zk2_run CNZ g1 gh WW (Hs E) SW).
Qed.

 
Lemma zero_noinit : forall g d st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms, gz_size g <> 0 ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => zk2 g hk) d) st Q ms ->
  implM PS (GzWriteS.gz_zero_z g d) st Q ms.
Proof.
  intros g d st Q ms Hs H. unfold GzWriteS.gz_zero_z.
  refine (GzZrC5U.zliftS_run_eq _ (fun hk => zk2 g hk) d st Q ms _ H).
  cbv beta. rewrite zero_m_eq. rewrite (proj2 (Z.eqb_neq _ _) Hs). reflexivity.
Qed.

 
Lemma zk2_avail0 : forall g1 d st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms, gz_avail_in g1 = 0 ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
              (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1)
              d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => zk2 g1 hk) d) st Q ms.
Proof.
  intros g1 d st Q ms Hav H. refine (GzZrC5U.zliftS_run_eq _ _ d st Q ms _ H).
  cbv beta. unfold zk2. rewrite Hav. reflexivity.
Qed.

 
Lemma zk3_ok : forall r g2 d st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms, r <> -1 ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
              (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g2))) true g2)
              d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => zk3 (r, g2) hk) d) st Q ms.
Proof.
  intros r g2 d st Q ms Hr H. refine (GzZrC5U.zliftS_run_eq _ _ d st Q ms _ H).
  cbv beta. unfold zk3. cbv iota zeta. rewrite (proj2 (Z.eqb_neq _ _) Hr). reflexivity.
Qed.

 
Lemma zero_init_seq : GzZrC0U.CNZ_stmt -> forall g d st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g -> gz_size g = 0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  implM PS (GzWriteS.gz_init_z g d) st Q1 ms ->
  (forall r g1 es d1 st1 ms1,
     GzWriteRun.wrel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) -> (r = 0 \/ r = -1) ->
     (r = 0 -> gz_size g1 = gz_want g /\ gz_skip g1 = gz_skip g) ->
     Z.of_nat (GzRunS.gz_ntick es) <= 7 ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g1), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => zk1 (r, g1) hk) d1) st1 Q ms1) ->
  implM PS (GzWriteS.gz_zero_z g d) st Q ms.
Proof.
  intros CNZ g d st Q ms Q1 WW Hs0 SW Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (GzWriteRunPf.gz_init_runL g WW Hs0 (ZHooksS.gs0 d) SW0)
    as ([r g1] & gh1 & es & Erun & _ & Esch & Ecfg & _ & Etk & Ent & _ & _ & SW1 & Hw).
  pose proof (GzZrC3.gz_init_res _ _ g _ _ _ Erun) as R01. cbn [fst] in R01.
  pose proof (gz_init_res0 _ _ g _ _ _ Erun) as R0. cbn [fst snd] in R0.
  pose proof (wok_want g (proj1 WW)) as HWt.
  unfold GzWriteS.gz_zero_z.
  refine (GzZrC5U.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => zk1 rg hk)) d st Q ms _ _).
  { cbv beta. rewrite zero_m_eq. rewrite Hs0. reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, zk1 (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hw as (WW1 & _ & _). cbn [snd] in WW1.
    destruct (zk1_run CNZ (r, g1) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) WW1
                ltac:(cbn [fst snd]; intros Hr; destruct R01 as [E0|E0];
                      [rewrite (proj1 (R0 E0)); lia| exact (False_ind _ (Hr E0))]) SW1)
      as (a' & gh' & E' & S' & C').
    exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, zk1 (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (zk1_lfr ZHooksD.G0 (r, g1) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
           (fun rg hk => zk1 rg hk)
           d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms Erun E2l Hi).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC r g1 es d1 st1 ms1 Hw R01 R0 Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.

 
Lemma zero_comp0_seq : GzZrC0U.CNZ_stmt -> F2G_stmt -> forall g1 d st
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g1 -> gz_size g1 <> 0 -> gz_avail_in g1 <> 0 ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  implM PS (GzWriteS.gz_comp_z g1 [] ZW_NO_FLUSH d) st Q1 ms ->
  (forall r g2 ext' es d1 st1 ms1,
     GzZrC0U.cm_rel g1 (gz_blks g1) (r, g2) (GzRunS.gz_kept (gz_blks g1) es) ->
     Z.of_nat (GzRunS.gz_ntick es) <= GzZrC0U.ntz (r, g2) ->
     (r = 0 -> gz_avail_in g2 = 0) ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g2, ext'), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => zk3 (r, g2) hk) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => zk2 g1 hk) d) st Q ms.
Proof.
  intros CNZ F2G g1 d st Q ms Q1 WW Hs Hav SW Hc HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (CNZ g1 ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) Hs (Permutation_refl _)
              (ZHooksS.gs0 d) SW0)
    as ([r g2] & gh1 & es & Erun & _ & Esch & Ecfg & _ & Etk & Ent & _ & _ & SW1 & Hcm).
  assert (DR : r = 0 -> gz_avail_in g2 = 0).
  { intros Hr0. exact (F2G g1 (ZHooksS.gs0 d) (r, g2) gh1 WW Hs Erun Hr0). }
  unfold gz_comp_m in Erun. apply GzZrC3.sbind_mret in Erun. destruct Erun as (x & ghx & Ex & Eret).
  destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply GzZrC3.sret_mret in Eret. destruct Eret as [Erg Egh].
  injection Erg as <- <-. subst ghx.
  refine (GzZrC5U.zliftS_run_eq _
            (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH)
                         (fun x => let '(r0, g0, _) := x in zk3 (r0, g0) hk)) d st Q ms _ _).
  { cbv beta. unfold zk2. rewrite (proj2 (Z.eqb_neq _ _) Hav). cbv iota.
    unfold gz_comp_m, ZIface.sbind. rewrite Ex. reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  assert (R2 : exists a2 gh2, zk3 (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { pose proof Hcm as (WW2 & _ & (_ & Es2 & _) & _). cbn [snd] in WW2, Es2.
    destruct (zk3_run CNZ (r, g2) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) WW2
                ltac:(cbn [snd]; rewrite Es2; exact Hs) SW1) as (a' & gh' & E' & S' & C').
    exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, zk3 (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (zk3_lfr ZHooksD.G0 (r, g2) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH)
           (fun x hk => let '(r0, g0, _) := x in zk3 (r0, g0) hk)
           d (r, g2, e') t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms Ex E2l Hc).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC r g2 e' es d1 st1 ms1 Hcm Ent DR).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
Qed.
