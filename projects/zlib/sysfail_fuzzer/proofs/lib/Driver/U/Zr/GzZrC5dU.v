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
  GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC4cU GzZrC5U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC3.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.

Lemma pass_seq3 : GzZrC0U.CNZ_stmt -> GzZrC0U.F2_stmt -> forall (f : nat) (first : bool) (g : gzst) (d : DS) (st : PState)
    (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state)
    (Q1 : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop),
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 < gz_size g -> 0 < gz_skip g ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  implM PS (GzWriteS.gz_comp_z (GzZrC4cU.zpass_in first g) [] ZW_NO_FLUSH d) st Q1 ms ->
  (forall r g2 ext' es d1 st1 ms1,
     GzZrC0U.cm_rel (GzZrC4cU.zpass_in first g) (gz_blks (GzZrC4cU.zpass_in first g)) (r, g2)
       (GzRunS.gz_kept (gz_blks (GzZrC4cU.zpass_in first g)) es) ->
     GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks (GzZrC4cU.zpass_in first g)) [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= GzZrC0U.ntz (r, g2) ->
     (r = 0 -> gz_avail_in g2 = 0) ->
     DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     Q1 ((r, g2, ext'), d1) st1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzZrC5U.zcont f g (r, g2) hk) d1) st1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
              (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) first g) d) st Q ms.
Proof.
  intros CNZ F2 f first g d st Q ms Q1 WW Hs Hs0 Hsk SW Hc HC.
  destruct (GzZrC4cU.zpass_in_ok first g WW Hs) as (WWc & Esc & _ & Eac0).
  set (gc := GzZrC4cU.zpass_in first g) in *.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (CNZ gc ZW_NO_FLUSH (gz_blks gc) WWc ltac:(cbv; split; discriminate) ltac:(rewrite Esc; exact Hs)
              (Permutation_refl _) (ZHooksS.gs0 d) SW0)
    as ([r g2] & gh1 & es & Erun & _ & Esch & Ecfg & EV & Etk & Ent & _ & _ & SW1 & Hcm).
  assert (DR : r = 0 -> gz_avail_in g2 = 0).
  { intros Hr0. apply (F2 gc (ZHooksS.gs0 d) (r, g2) gh1 WWc ltac:(rewrite Esc; exact Hs) eq_refl); [|exact Erun| exact Hr0].
    rewrite Eac0. destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia. }
  unfold gz_comp_m in Erun. apply GzZrC3.sbind_mret in Erun. destruct Erun as (x & ghx & Ex & Eret).
  destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply GzZrC3.sret_mret in Eret. destruct Eret as [Erg Egh].
  injection Erg as <- <-. subst ghx.
  apply (GzZrC5U.zliftS_run_eq _
           (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc [] ZW_NO_FLUSH)
                        (fun x => let '(r0, g0, _) := x in GzZrC5U.zcont f g (r0, g0) hk)) d st Q ms).
  { cbv beta. rewrite (GzZrC5U.pass_run_eq HK f first g _ _ _ Ex). unfold ZIface.sbind. rewrite Ex.
    cbn [Prog.mbind fst snd]. reflexivity. }
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EV.
  subst sch1 cfg1.
   
  assert (R2 : exists a2 gh2, GzZrC5U.zcont f g (r, g2) HK
                                (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                              = Prog.MRet (a2, gh2)
                 /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
  { destruct Hcm as (WW2 & _ & (_ & Es2 & _ & _ & Ek2 & _ & Ea2 & _) & _). cbn [snd] in WW2, Es2, Ek2, Ea2.
    destruct (GzZrC4cU.zpass_in_ok first g WW Hs) as (_ & _ & Ekc & Eac). fold gc in Ekc, Eac.
    unfold GzZrC5U.zcont. cbv zeta.
    destruct (r =? -1); [eexists; eexists; split; [reflexivity| auto]|].
    match goal with |- context [if ?c then _ else _] => destruct c end;
      [eexists; eexists; split; [reflexivity| auto]|].
    lazymatch goal with |- context [zero_loop _ _ _ f false ?G3 ?GH] => set (g3 := G3); set (gh0 := GH) end.
    assert (W3 : GzWriteRun.gz_wokw g3).
    { destruct WW2 as [W2 WX2]. split.
      - apply (GzZrC2fU.wok_zupd g2 _ W2). rewrite Ek2, Ekc. rewrite Eac in Ea2.
        destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia.
      - exact (GzZrC2fU.wokx_frame g2 _ eq_refl eq_refl eq_refl eq_refl WX2). }
    assert (Hs3 : gz_size g3 <> 0) by (unfold g3; cbn [gz_set_skip gz_set_pos gz_size]; rewrite Es2, Esc; exact Hs).
    destruct (GzZrC4cU.zero_loop_run CNZ f false g3 gh0 W3 Hs3 SW1) as (a' & gh' & E' & S' & C' & _).
    exists a', gh'. split; [exact E'|]. rewrite S', C'. unfold gh0. cbn. auto. }
  destruct R2 as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, GzZrC5U.zcont f g (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (GzZrC5U.zcont_lfr ZHooksD.G0 f g (r, g2) _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free PS _ _ ZHooksD.G0
           (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc [] ZW_NO_FLUSH)
           (fun x hk => let '(r0, g0, _) := x in GzZrC5U.zcont f g (r0, g0) hk)
           d (r, g2, e') t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms Ex E2l Hc).
  intros d1 st1 ms1 HQ1 Ean Esc1 Ecf1 Edt _.
  apply (HC r g2 e' es d1 st1 ms1 Hcm EV Ent DR).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact HQ1.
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
