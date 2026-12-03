(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf GzCompRunCDr DeflMuFuelC DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRepsC GzWriteDSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require ClosedArmsU238.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS GzKeepSeqP ZliftSKitP ZliftSeqDP GzZrC3 GzZrC5d.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require WriteStateU WriteDirectStateU WriteLawsU WriteHandleU WriteSpecU Gz_writeWalkSU.
Import ListNotations.
Open Scope Z_scope.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteStateU.
Module W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_writeWalkSU.
Module HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteHandleU.
Module DP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteDirectStateU.
Module LP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteLawsU.
Module Q2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.GzWdir_q2.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Local Notation wz z := (Z_to_bv 64 z).

Lemma run_eq : forall {A} (m m' : GH -> SMG A) (d : DS) st (Q : A * DS -> PState -> machine_state -> Prop) ms,
  m HK (ZHooksS.gs0 d) = m' HK (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H.
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m d).
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m' d) in H.
  rewrite E. exact H.
Qed.

Lemma lift_ret : forall (A : Type) (x : A) (d : DS) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) ms,
  Q (x, d) st ms -> implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret x) d) st Q ms.
Proof.
  intros A x d st Q ms H.
  apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS A ZHooksD.G0 x d st Q ms)).
  apply implM_ret. apply evt_done. exact H.
Qed.

Lemma lift_ret_evt : forall (A : Type) (x : A) (d : DS) (st : PState) (Q : A * DS -> PState -> machine_state -> Prop) ms,
  evt psegsUS (Q (x, d) st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret x) d) st Q ms.
Proof.
  intros A x d st Q ms H.
  apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS A ZHooksD.G0 x d st Q ms)).
  apply implM_ret. exact H.
Qed.

Lemma bmap_dom : forall bl LBL b k, LibBlkMap.bmap bl LBL b = Some k -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|k0 LBL] b k H; cbn in H; try discriminate H.
  destruct (N.eqb_spec b' b) as [->|_]; [left; reflexivity| right; exact (IH _ _ _ H)].
Qed.

Definition KR_ok {A} (k : GH -> SMG A) (gh : ZHooksS.zgS) : Prop :=
  exists b gh', k HK gh = Prog.MRet (b, gh') /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh
    /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh.

Ltac kret := eexists; eexists; split; [reflexivity| split; reflexivity].

Lemma runLd_at : forall {A} (nt : A -> Z) j (m : GH -> SMG A) own R (d : DS),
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

Definition wk_ids_ok (d : DS) (own : list N) (n : Z) : Prop :=
  List.NoDup own /\ incl own (map fst (DState.d_blocks d)) /\ List.NoDup (map fst (DState.d_blocks d))
  /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
  /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + n <= 2 ^ 32.

Definition wexit (d : DS) (own : list N) (es : list ZHooksD.zev) (d1 : DS) : Prop :=
  GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es /\ GzKeepSeqP.gz_oldkeep d d1
  /\ DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
  /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
  /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)).

Lemma seq_core : forall {A} (m1 : GH -> SMG A) (k : A -> GH -> SMG (Z * gzst)) (n : Z) (own : list N)
    (P : A -> list ZHooksD.zev -> Prop) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : A * DS -> PState -> machine_state -> Prop),
  (exists a gh1 es, m1 HK (ZHooksS.gs0 d) = Prog.MRet (a, gh1) /\ ZHooksS.gs_log gh1 = rev es
     /\ ZHooksS.gs_sched32 gh1 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh1 = DState.d_cfg d
     /\ GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es
     /\ ZHooksS.gs_tick gh1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
     /\ Z.of_nat (GzRunS.gz_ntick es) <= n /\ SysState.sys_wf (ZHooksS.gs_sys gh1) /\ P a es) ->
  (forall a es, P a es -> forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) -> KR_ok (k a) gh) ->
  (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
  wk_ids_ok d own n ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1, P a es -> wexit d own es d1 -> Q1 (a, d1) st1 ms1 ->
     implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k a) d1) st1 Q ms1) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => k a hk)) d)
    st Q ms.
Proof.
  intros A m1 k n own P d st Q ms Q1 R1 KR KL IDS Hi HC.
  destruct R1 as (a & gh1 & es & E1 & EL & Esch & Ecfg & EV & Etk & Ent & SW1 & HP0).
  destruct IDS as (NDO & INC & ND & LT & T0 & TR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 m1 n d own st Q1 ms a gh1 es
                E1 EL EV Ent NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  destruct (KR a es HP0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) SW1) as (b & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, k a HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (b, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (KL a _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0 m1 k d a t1 s1 e1 l1 b t2 s2 e2 l2 st _ Q ms
           E1 E2l Hi').
  intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
  apply (HC a es d1 st1 ms1 HP0); [| exact HQ1].
  split; [exact EV|]. split; [exact OK|]. split; [rewrite Ean; exact Etk|].
  split; [exact Esc1|]. split; [exact Ecf1|]. rewrite Edt. exact SW1.
Qed.

Lemma size8 : forall g, gz_wok g -> gz_size g <> 0 -> 8 <= gz_size g.
Proof. intros g W NZ. pose proof W as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. Qed.

Definition cP (g : gzst) (x : Z * gzst * list Z) (es : list ZHooksD.zev) : Prop :=
  GzCompRunPf.cm_rel g (gz_blks g) (fst (fst x), snd (fst x)) (GzRunS.gz_kept (gz_blks g) es)
  /\ Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz (fst (fst x), snd (fst x))
  /\ (fst (fst x) = 0 -> gz_avail_in (snd (fst x)) = 0).

Lemma comp_at : forall g (d : DS), GzWriteRun.gz_wokw g -> 8 <= gz_size g ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  exists x gh1 es,
    gz_comp_x HK (GzErrorS.gz_error_h HK) StrError.strerror_m g [] ZW_NO_FLUSH (ZHooksS.gs0 d) = Prog.MRet (x, gh1)
    /\ ZHooksS.gs_log gh1 = rev es
    /\ ZHooksS.gs_sched32 gh1 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh1 = DState.d_cfg d
    /\ GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es
    /\ ZHooksS.gs_tick gh1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
    /\ Z.of_nat (GzRunS.gz_ntick es) <= 1 /\ SysState.sys_wf (ZHooksS.gs_sys gh1) /\ cP g x es.
Proof.
  intros g d WW S8 SW.
  destruct (runLd_at _ _ _ _ _ d (GzCompRunPf.comp_m_drain DeflMuFuel.dloop_fuel g (gz_blks g) WW S8
                                     (Permutation_refl _)) SW)
    as ([r g2] & gh1 & es & E & EL & Es & Ec & EV & Et & En & SW1 & (Hcm & DR)).
  unfold gz_comp_m in E. apply GzZrC3.sbind_mret in E. destruct E as (x & ghx & Ex & Eret).
  destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply GzZrC3.sret_mret in Eret. destruct Eret as [Erg Egh].
  injection Erg as <- <-. subst ghx.
  pose proof (GzCompRunPf.ntz_le1 (r, g2)) as N1.
  exists (r, g2, e'), gh1, es. split; [exact Ex|]. split; [exact EL|]. split; [exact Es|]. split; [exact Ec|].
  split; [exact EV|]. split; [exact Et|]. split; [lia|]. split; [exact SW1|].
  split; [exact Hcm|]. split; [exact En | exact DR].
Qed.

Definition sP (g : gzst) (ext : list Z) (x : Z * gzst * list Z) (es : list ZHooksD.zev) : Prop :=
  GzCompRunCDr.dre_d g ext (gz_blks g) x (GzRunS.gz_kept (gz_blks g) es)
  /\ Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntk x.

Lemma slice_at : forall g ext (d : DS), Q2.dwok g ext -> 8 <= gz_size g ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  exists x gh1 es,
    gz_comp_x HK (GzErrorS.gz_error_h HK) StrError.strerror_m g ext ZW_NO_FLUSH (ZHooksS.gs0 d) = Prog.MRet (x, gh1)
    /\ ZHooksS.gs_log gh1 = rev es
    /\ ZHooksS.gs_sched32 gh1 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh1 = DState.d_cfg d
    /\ GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es
    /\ ZHooksS.gs_tick gh1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
    /\ Z.of_nat (GzRunS.gz_ntick es) <= 1 /\ SysState.sys_wf (ZHooksS.gs_sys gh1) /\ sP g ext x es.
Proof.
  intros g ext d DW S8 SW.
  destruct (runLd_at _ _ _ _ _ d (GzCompRunCDr.comp_x_drain_d DeflMuFuelC.dloop_fuel_c g ext (gz_blks g) DW S8
                                     (Permutation_refl _)) SW)
    as (x & gh1 & es & E & EL & Es & Ec & EV & Et & En & SW1 & HR).
  pose proof (GzCompRunPf.ntk_le1 x) as N1.
  exists x, gh1, es. split; [exact E|]. split; [exact EL|]. split; [exact Es|]. split; [exact Ec|].
  split; [exact EV|]. split; [exact Et|]. split; [lia|]. split; [exact SW1|].
  split; [exact HR | exact En].
Qed.

Definition wdk (f : nat) (len put n : Z) (x : Z * gzst * list Z) (hk : GH) : SMG (Z * gzst) :=
  let '(r, g, src) := x in
  let k := n - gz_avail_in g in
  let g := gz_set_pos (SysState.s64 (gz_pos g + k)) g in
  let len := len - k in
  if r =? -1 then ZIface.sret (if gz_again g =? 0 then 0 else put - len, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g))
  else if len =? 0 then ZIface.sret (put, gz_set_next_in (GpBuf 0) g)
  else wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g src len put.

Lemma wdir_S_eq : forall (hk : GH) f g src len put,
  wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put
  = ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (gz_set_avail_in (Z.min UINT_MAX len) g) src
                    ZW_NO_FLUSH)
      (fun x => wdk f len put (Z.min UINT_MAX len) x hk).
Proof. intros. reflexivity. Qed.

Lemma wdk_lfr : forall f len put n x, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wdk f len put n x hk).
Proof.
  intros f len put n [[r g] src]. unfold wdk. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
  destruct (_ =? 0); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_wdir_loop].
Qed.

Lemma wdk_run : forall f len put x gh, fst (fst x) = 0 \/ fst (fst x) = -1 ->
  (fst (fst x) = 0 -> gz_avail_in (snd (fst x)) = 0) ->
  KR_ok (fun hk => wdk f len put len x hk) gh.
Proof.
  intros f len put [[r g] src] gh RR DR. cbn [fst snd] in RR, DR. unfold KR_ok, wdk. cbv beta iota zeta.
  destruct RR as [-> | ->].
  - rewrite (DR eq_refl). cbn [Z.eqb Pos.eqb]. replace (len - (len - 0)) with 0 by lia. cbn [Z.eqb]. kret.
  - cbn [Z.eqb Pos.eqb]. kret.
Qed.

Lemma wdk_fail : forall f len put n g2 src' (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  Q ((if gz_again g2 =? 0 then 0 else put - (len - (n - gz_avail_in g2)),
      gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2))), d)
    st ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wdk f len put n (-1, g2, src') hk) d) st Q ms.
Proof.
  intros f len put n g2 src' d st Q ms H.
  apply (run_eq _ (fun _ => ZIface.sret (if gz_again g2 =? 0 then 0 else put - (len - (n - gz_avail_in g2)),
      gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2))))
           d st Q ms); [reflexivity| exact (lift_ret _ _ d st Q ms H)].
Qed.

Lemma wdk_fail_evt : forall f len put n g2 src' (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  evt psegsUS (Q ((if gz_again g2 =? 0 then 0 else put - (len - (n - gz_avail_in g2)),
      gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2))), d)
    st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wdk f len put n (-1, g2, src') hk) d) st Q ms.
Proof.
  intros f len put n g2 src' d st Q ms H.
  apply (run_eq _ (fun _ => ZIface.sret (if gz_again g2 =? 0 then 0 else put - (len - (n - gz_avail_in g2)),
      gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2))))
           d st Q ms); [reflexivity| exact (lift_ret_evt _ _ d st Q ms H)].
Qed.

Lemma wdk_done_evt : forall f len put n r g2 src' (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  r <> -1 -> len - (n - gz_avail_in g2) = 0 ->
  evt psegsUS (Q ((put, gz_set_next_in (GpBuf 0) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)), d)
    st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wdk f len put n (r, g2, src') hk) d) st Q ms.
Proof.
  intros f len put n r g2 src' d st Q ms Hr H0 H.
  apply (run_eq _ (fun _ => ZIface.sret (put, gz_set_next_in (GpBuf 0)
                                                (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)))
           d st Q ms); [| exact (lift_ret_evt _ _ d st Q ms H)].
  cbv beta. unfold wdk. cbv beta iota zeta. rewrite (proj2 (Z.eqb_neq _ _) Hr), H0. reflexivity.
Qed.

Lemma wdk_done : forall f len put n r g2 src' (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  r <> -1 -> len - (n - gz_avail_in g2) = 0 ->
  Q ((put, gz_set_next_in (GpBuf 0) (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)), d) st ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wdk f len put n (r, g2, src') hk) d) st Q ms.
Proof.
  intros f len put n r g2 src' d st Q ms Hr H0 H.
  apply (run_eq _ (fun _ => ZIface.sret (put, gz_set_next_in (GpBuf 0)
                                                (gz_set_pos (SysState.s64 (gz_pos g2 + (n - gz_avail_in g2))) g2)))
           d st Q ms); [| exact (lift_ret _ _ d st Q ms H)].
  cbv beta. unfold wdk. cbv beta iota zeta. rewrite (proj2 (Z.eqb_neq _ _) Hr), H0. reflexivity.
Qed.

Definition wk3 (a : Z) (src : list Z) (len : Z) (x : Z * gzst * list Z) (hk : GH) : SMG (Z * gzst) :=
  let '(r2, g, _) := x in
  if r2 =? -1 then ZIface.sret (0, g)
  else wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len.

Lemma dir_m_a0 : forall (hk : GH) g a src len, gz_avail_in g = 0 -> forall gh,
  WriteSpecU.wr_dir_m hk g a src len gh
  = wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len gh.
Proof.
  intros hk g a src len A0 gh. unfold WriteSpecU.wr_dir_m. rewrite A0. cbn [Z.eqb].
  unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind]. reflexivity.
Qed.

Lemma dir_m_nz : forall (hk : GH) g a src len gh x gh', gz_avail_in g <> 0 ->
  gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH gh = Prog.MRet (x, gh') ->
  WriteSpecU.wr_dir_m hk g a src len gh
  = ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH)
      (fun x => wk3 a src len x hk) gh.
Proof.
  intros hk g a src len gh x gh' A0 E. unfold WriteSpecU.wr_dir_m. rewrite (proj2 (Z.eqb_neq _ _) A0).
  unfold gz_comp_m, ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd].
  destruct x as [[r g2] e2]. unfold ZIface.sret. cbn [Prog.mbind fst snd]. reflexivity.
Qed.

Lemma wk3_lfr : forall a src len x, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wk3 a src len x hk).
Proof.
  intros a src len [[r g] e]. unfold wk3. cbv beta iota.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_wdir_loop].
Qed.

Lemma wk3_run : forall a src len x gh, GzWriteRun.gz_wokw (snd (fst x)) -> gz_size (snd (fst x)) <> 0 ->
  0 < len < 2 ^ 31 -> len <= zlen src -> byte_list src -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  KR_ok (fun hk => wk3 a src len x hk) gh.
Proof.
  intros a src len [[r g] e] gh WW NZ L LS BS SW. cbn [fst snd] in WW, NZ. unfold KR_ok, wk3. cbv beta iota.
  destruct (r =? -1); [kret|].
  destruct WW as (WK & WX).
  destruct (GzWritePf.GzWdir_q3.wdir_runLd (S (Z.to_nat len)) (gz_set_next_in (GpAt a) g) src len len (gz_blks g)
              (Q2.wokr_of_wok g WK) WX (ex_intro _ a eq_refl) L ltac:(lia) LS BS NZ (Permutation_refl _) gh SW)
    as (x' & gh' & es & E & _ & Es & Ec & _).
  exists x', gh'. split; [exact E| split; assumption].
Qed.

Lemma ticks_le1 : forall (n : nat) (t : Z), 0 <= t -> t + 1 < 2 ^ 32 -> Z.of_nat n <= 1 ->
  t <= DslSpec.ZLiftFacts.ticks n t <= t + 1.
Proof.
  intros n t T0 T1 Hn. rewrite DslSpec.ZLiftFacts.ticks_eq by lia. lia.
Qed.

Lemma ret1b4 : ret_pc (wz W.GWR_1b4) = wz W.GWR_1b4.
Proof.
  apply ret_pc_even; unfold W.GWR_1b4; vm_compute;
    repeat match goal with |- _ /\ _ => split end; first [discriminate | reflexivity].
Qed.

Lemma ret180 : ret_pc (wz W.GWR_180) = wz W.GWR_180.
Proof.
  apply ret_pc_even; unfold W.GWR_180; vm_compute;
    repeat match goal with |- _ /\ _ => split end; first [discriminate | reflexivity].
Qed.

Lemma spk_eq : forall sp : word, I.Hnd.gzw_spk sp = wz (bv_unsigned sp - 64).
Proof. intros sp. unfold I.Hnd.gzw_spk. f_equal; lia. Qed.

Section WriteDirectU.
  Context {rc : runConstT}.

  #[local] Abbreviation WH := (GzWriteS.gz_whandle psegsUS CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
  #[local] Abbreviation WHC := (GzWriteS.gz_whandle_c psegsUS CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC).
  #[local] Abbreviation WPOST := (GzWriteS.gz_w_post psegsUS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU
                                    CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU WH).
  #[local] Abbreviation CPRE := (@GzCallP.gz_call_pre rc psegsUS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_lbl_relU
                                   CC.gzc_sched_repU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U).
  #[local] Abbreviation INVW := (I.Hnd.INVW CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                                   CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU).
  #[local] Abbreviation ENTRY := (I.Hnd.gzw_entry CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU CC.gzc_rauxv_okU
                                    CC.gzc_RATPU CC.gzc_prelro0U).

  Local Definition HCOMP := @ClosedArmsU238.comp_U rc.

  Lemma HLAWS : I.Hnd.GZW_LAWS CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                  CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (@LP.gzw_laws_c rc). Qed.
  Lemma HPRE : I.Hnd.gzw_inv_pre_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                 CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU.
  Proof. exact (@HP.gzw_inv_pre rc _ _ _ _ _ _ _ _ _ _). Qed.
  Lemma HSTORE : I.Hnd.gzw_inv_store_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                   CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (@HP.gzw_inv_store rc _ _ _ _ _ _ _ _ _ _ _ _). Qed.
  Lemma HPOST : I.Hnd.gzw_inv_post_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                  CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (@HP.gzw_inv_post rc _ _ _ _ _ _ _ _ _ _ _ _). Qed.
  Lemma HBYTES : I.Hnd.gzw_inv_bytes_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                   CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (@HP.gzw_inv_bytes rc _ _ _ _ _ _ _ _ _ _ _ _). Qed.
  Lemma HEXIT : I.Hnd.gzw_inv_exit_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                  CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (@HP.gzw_inv_exit rc _ _ _ _ _ _ _ _ _ _ _ _). Qed.
  Lemma HCPS : I.Hnd.gzw_comp_pre_strict_stmt CC.gzc_bmapU CC.gzc_sched_fpU CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Proof. exact (HP.gzw_comp_pre_strict _ _ _ _ _). Qed.

  Section DirPath.

    Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp tp : word) (fc0 : bv 32) (lo B : Z)
              (m1 : mem) (p : Z) (g0 : gzst) (sv0 sv1 sv2 sv3 sv4 sv5 : word)
              (gp s6 s7 s8 s9 s10 s11 : word).
    Hypothesis HENTRY : ENTRY m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1.
    #[local] Abbreviation Q := (WPOST ra sp gp tp sv0 sv1 sv2 sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 LB LBL0 lo B p m0 g0 d0).
    #[local] Abbreviation INV := (INVW d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1).

    Lemma sp_hi : ATOP + 64 <= bv_unsigned sp /\ bv_unsigned sp < 2 ^ 64 /\ 0 <= ATOP.
    Proof using HENTRY.
      destruct HENTRY as (((_ & _ & _ & _ & _ & (_ & _ & HLO & _) & _ & _ & HAT & _) & _) & _).
      pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
      pose proof (@ATOP_lo rc) as AL.
      rewrite HP.depth_val in HLO. lia.
    Qed.

    Lemma dir_exit : forall (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
        (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word),
      INV mF stF dF LBLF fcF gF -> WH mF dF LBLF p gF -> DState.d_alloc_n dF < 2 ^ 31 ->
      evt psegsUS (Q ((r, gF), dF) stF)
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz r) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz W.GWR_21c) fcF None mF (seg_rom psegsUS)).
    Proof using HENTRY.
      intros until F. intros HI HW HAL.
      pose proof sp_hi as (SPL & SPR & AT0).
      pose proof (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 mF stF dF LBLF fcF gF 0 0 (wz 0) HI
                    ltac:(lia) ltac:(rewrite HP.depth_val; lia) ltac:(lia) ltac:(lia)
                    ltac:(rewrite unsigned_lit by lia; reflexivity)) as CP.
      destruct CP as ((_ & _ & _ & _ & _ & (_ & HSTK & HLO & HMI & _) & _) & _).
      unfold I.Hnd.gzw_spk in HSTK, HLO. rewrite unsigned_lit in HSTK, HLO by (clear - SPL SPR AT0; lia).
      pose proof HI as (_ & _ & _ & _ & _ & HFR & _). unfold I.Hnd.gzw_frame in HFR.
      replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) by lia.
      apply (W.wr_epi _ (bv_unsigned sp) lo ra sv0 sv1 sv2 sv3 sv4 sv5 s6 mF F fcF); [exact HMI | exact HSTK | lia | exact HFR |].
      intros _. apply evt_done. rewrite (Z_to_bv_bv_unsigned sp).
      eapply (HEXIT HLAWS); [exact HENTRY | exact HI | exact HW].
    Qed.

    Lemma inv_cpre : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
      INV m st d LBL fc g -> DState.d_alloc_n d < 2 ^ 31 ->
      CC.gzc_RHEAPU st (LB ++ LBL) m /\ mem_inv psegsUS m /\ stk psegsUS m lo (bv_unsigned sp - 64)
      /\ lo <= bv_unsigned sp - 64 /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
      /\ List.NoDup (map fst (DState.d_blocks d)) /\ GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d)
      /\ 0 <= DState.d_alloc_n d.
    Proof using HENTRY.
      intros m st d LBL fc g HI HAL.
      pose proof sp_hi as (SPL & SPR & AT0).
      pose proof (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m st d LBL fc g 0 0 (wz 0) HI
                    ltac:(lia) ltac:(rewrite HP.depth_val; lia) ltac:(lia) ltac:(lia)
                    ltac:(rewrite unsigned_lit by lia; reflexivity)) as CP.
      destruct CP as ((HR & _ & HND & _ & _ & (HSC & HSTK & HLO & HMI & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HA0 & _
                      & _ & HIDS)).
      unfold I.Hnd.gzw_spk in HSTK, HLO. rewrite unsigned_lit in HSTK, HLO by (clear - SPL SPR AT0; lia).
      replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) in HSTK by lia.
      split; [exact HR |]. split; [exact HMI |]. split; [exact HSTK |]. split; [lia |].
      split; [exact (sys_cells_wf _ _ _ _ HSC) |]. split; [exact HND |]. split; [exact HIDS | exact HA0].
    Qed.

    Lemma zinbuf_full : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
        (buf : Z) (src : list Z),
      INV m st d LBL fc g -> gz_next_in g = GpAt buf -> 0 < gz_avail_in g <= zlen src ->
      0 < buf -> gz_avail_in g < 2 ^ 31 -> buf + gz_avail_in g < 2 ^ 63 -> byte_list src ->
      bytes_at psegsUS m0 buf (zbytes src) ->
      GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB sp tp buf (gz_avail_in g) ->
      (forall x, buf <= x < buf + gz_avail_in g -> ~ gzfp (CC.gzc_bmapU (DState.d_blocks d0) LBL0) p g0 x) ->
      forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
        0 < a /\ gz_avail_in g < 2^31 /\ a + gz_avail_in g < 2^63
        /\ bytes_at psegsUS m a (zbytes (zfirst (gz_avail_in g) src))
        /\ byte_list src /\ gz_avail_in g <= Z.of_nat (length src)
        /\ GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB (I.Hnd.gzw_spk sp) tp a (gz_avail_in g)
        /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfp (CC.gzc_bmapU (DState.d_blocks d) LBL) p g x).
    Proof using HENTRY.
      intros m st d LBL fc g buf src HI Ea Hav Hb0 Ha31 Ha63 BS BY KEPT NX.
      pose proof (HP.spk_val CC.gzc_RHEAPU CC.gzc_lbl_relU CC.gzc_sched_repU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U
                    m0 st0 d0 LB LBL0 ra sp tp fc0 lo B m1 HENTRY) as SK.
      assert (LZ : length (zbytes src) = length src) by (unfold zbytes; apply List.length_map).
      intros a' Ea' _. rewrite Ea in Ea'. injection Ea' as <-.
      split; [exact Hb0 |]. split; [exact Ha31 |]. split; [exact Ha63 |]. split.
      { pose proof BY as PFX.
        rewrite <- (firstn_skipn (Z.to_nat (gz_avail_in g)) (zbytes src)) in PFX.
        apply bytes_at_app in PFX. destruct PFX as (PFX & _).
        unfold zfirst, zbytes. rewrite <- firstn_map.
        eapply (HBYTES HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m st d LBL fc g buf
          _ HENTRY HI PFX).
        all: rewrite length_firstn, LZ, Nat.min_l by (unfold zlen in Hav; lia); rewrite Z2Nat.id by lia; assumption. }
      split; [exact BS |]. split; [unfold zlen in Hav; lia |]. split.
      - intros x Hx. destruct (KEPT x Hx) as (RC & NXS). split; [| exact NXS].
        apply (HP.L_RCLIENT_MONO CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
                 CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC HLAWS
                 LB LB (bv_unsigned sp) (bv_unsigned (I.Hnd.gzw_spk sp)) x RC); [lia| exact (fun H => H)].
      - intros x Hx Hf. destruct (KEPT x Hx) as (RC & _).
        exact (HP.fp_not_kept CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
                 CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC HLAWS
                 m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 HENTRY m st d LBL fc g x HI Hf RC
                 (NX x Hx)).
    Qed.

    Lemma p_pos : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
      INV m st d LBL fc g -> DState.d_alloc_n d < 2 ^ 31 -> 0 < p.
    Proof using HENTRY.
      intros m st d LBL fc g HI HAL.
      destruct (inv_cpre m st d LBL fc g HI HAL) as (HR & _).
      destruct HI as (_ & _ & _ & _ & _ & _ & SB & _).
      destruct (SB p ltac:(lia)) as (k & Hk & Hka).
      pose proof (CC.gzc_rheap_posU st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Hk))) as KP. lia.
    Qed.

    Lemma ids_of : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst),
      INV m st d LBL fc g -> WHC m d LBL p g -> DState.d_alloc_n d + 1 < 2 ^ 31 -> wk_ids_ok d (gz_blks g) 1.
    Proof using HENTRY.
      intros m st d LBL fc g HI HW HAL.
      destruct (inv_cpre m st d LBL fc g HI ltac:(lia)) as (_ & _ & _ & _ & _ & ND & (LT & _) & A0).
      destruct HW as (_ & _ & _ & _ & (NDb & HIN & _)).
      split; [exact (proj1 (NoDup_ListNoDup _) NDb)|]. split.
      { intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exact (bmap_dom _ _ _ _ Hk). }
      split; [exact ND|]. split; [exact LT|]. split; [exact A0| lia].
    Qed.

    Lemma fp_out : forall (st : PState) (m m' : mem) (d : DS) (LBL : list block) (g : gzst) (W : list ivl) (lo1 hi1 : Z),
      CC.gzc_RHEAPU st (LB ++ LBL) m -> 0 < p -> p + 248 <= 2 ^ 64 -> munch W m m' ->
      (forall a, ~ (lo1 <= a < hi1) -> outside W a) ->
      forall a, (p <= a < p + 248 \/ gz_blks_fp (CC.gzc_bmapU (DState.d_blocks d) LBL) (gz_owned g) a) ->
        ~ (lo1 <= a < hi1) -> m' (wa a) = m (wa a).
    Proof.
      intros st m m' d LBL g W lo1 hi1 HR P0 PB MU HW a Ha Hn.
      assert (AR : 0 <= a < 2 ^ 64).
      { destruct Ha as [Ha | (b2 & k2 & Ib2 & Lk2 & Ka2)]; [clear - Ha P0 PB; lia |].
        destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k2 HR
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk2)))) as (K0 & K1 & K2).
        pose proof (@ATOP_hi rc) as AH. clear - K0 K1 K2 Ka2 AH. lia. }
      apply MU. rewrite wa_unsigned by exact AR. exact (HW a Hn).
    Qed.

    Lemma cells_keep : forall (m m' : mem) (W : list ivl) (A : Z) (cs : list cell),
      rw_cells psegsUS m A cs -> munch W m m' -> wmono psegsUS m m' -> 0 <= A -> A + Z.of_nat (cells_size cs) <= 2 ^ 64 ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> outside W a) -> rw_cells psegsUS m' A cs.
    Proof.
      intros m m' W A cs C MU WM A0 A1 HW. apply (rw_cells_agree psegsUS m m' A cs C WM).
      intros a Ha. apply MU. rewrite wa_unsigned by lia. exact (HW a Ha).
    Qed.

    Lemma inv_keep : forall (m m' : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g g' : gzst)
        (W : list ivl),
      INV m st d LBL fc g -> munch W m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      (forall a, ~ (p <= a < p + 248) -> outside W a) -> gz_self g' = gz_self g -> gz_blks g' = gz_blks g ->
      INV m' st d LBL fc g'.
    Proof using HENTRY.
      intros m m' st d LBL fc g g' W HI MU WM MI HW Es Eb.
      apply (HSTORE HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m m' st d LBL fc g g'
               HENTRY HI WM MI); [| exact Es | exact Eb].
      intros x Hx. apply MU. exact (HW _ Hx).
    Qed.

    Lemma slice_entry : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
        (buf len : Z) (Pc : machine_state -> Prop)
        (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word),
      INV m st d LBL fc g -> WHC m d LBL p g -> gz_size g <> 0 ->
      0 < len < 2 ^ 31 -> 0 < buf < 2 ^ 63 -> DState.d_alloc_n d < 2 ^ 31 ->
      (forall m2 : mem,
         INV m2 st d LBL fc (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) ->
         WHC m2 d LBL p (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) ->
         Pc (MS (mkR (wz W.GWR_1b4) (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17
                     (wz len) (wz (-1)) (wz (2 ^ 32 - 1)) (wz len) s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                F (wz AddrUS.f_gz_comp) fc None m2 (seg_rom psegsUS))) ->
      evt psegsUS Pc (MS (mkR x1 (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf)
                         x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz W.GWR_188) fc None m (seg_rom psegsUS)).
    Proof using HENTRY.
      intros m st d LBL fc g buf len Pc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 F
             HI HW NZ HL HB HAL K.
      destruct (inv_cpre m st d LBL fc g HI HAL) as (HR & MI & _).
      destruct (DP.gwc_cells_rd CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m d LBL p g HW)
        as (PB & C16 & C40 & C76 & C112 & C144 & (w136 & C136) & (ia & C48 & INA)).
      pose proof (p_pos m st d LBL fc g HI HAL) as P0.
      pose proof (HP.L_DEFREP_HF CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
                    CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC HLAWS)
        as FDH.
      pose proof (HP.L_INFREP_HF CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
                    CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC HLAWS)
        as FIH.
      eapply W.wr_dset; [exact P0 | exact PB | exact MI | exact C136 |].
      intros m' MU1 WM1 MI1 C136'.
      assert (C144' : rw_cells psegsUS m' (p + 144) [C4 (wz (gz_avail_in g))]).
      { apply (cells_keep m m' [(p + 136, p + 144)] (p + 144) _ C144 MU1 WM1); [lia | cbn [cells_size csize]; lia |].
        intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. split; [lia | exact I]. }
      eapply (W.wr_dsl _ p len (wz (gz_avail_in g)) m'); [exact P0 | exact PB | lia | exact MI1 | exact C144' |].
      intros m'' MU2 WM2 MI2 C144''.
      replace (Z.min len (2 ^ 32 - 1)) with len in * by lia.
      assert (HW1 : WHC m' d LBL p (gz_set_next_in (GpAt buf) g)).
      { apply (DP.gwd_set_ni CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m' d LBL p g buf FDH FIH HW NZ
                 ltac:(lia)); [| exact WM1 | exact C136'].
        apply (fp_out st m m' d LBL g [(p + 136, p + 144)] (p + 136) (p + 144) HR P0 PB MU1).
        intros a Ha. cbn [outside]. split; [exact Ha | exact I]. }
      assert (HI1 : INV m' st d LBL fc (gz_set_next_in (GpAt buf) g)).
      { apply (inv_keep m m' st d LBL fc g _ [(p + 136, p + 144)] HI MU1 WM1 MI1); [| reflexivity | reflexivity].
        intros a Ha. cbn [outside]. split; [lia | exact I]. }
      destruct (inv_cpre m' st d LBL fc _ HI1 HAL) as (HR1 & _).
      assert (HW2 : WHC m'' d LBL p (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))).
      { apply (DP.gwd_set_ai CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' m'' d LBL p
                 (gz_set_next_in (GpAt buf) g) buf len FDH FIH HW1 NZ eq_refl ltac:(lia)); [| exact WM2 | exact C144''].
        apply (fp_out st m' m'' d LBL _ [(p + 144, p + 148)] (p + 144) (p + 148) HR1 P0 PB MU2).
        intros a Ha. cbn [outside]. split; [exact Ha | exact I]. }
      assert (HI2 : INV m'' st d LBL fc (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))).
      { apply (inv_keep m' m'' st d LBL fc _ _ [(p + 144, p + 148)] HI1 MU2 WM2 MI2); [| reflexivity | reflexivity].
        intros a Ha. cbn [outside]. split; [lia | exact I]. }
      apply evt_done. exact (K m'' HI2 HW2).
    Qed.

    Lemma slice_back : forall (m2 : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
        (buf len : Z) (src : list Z) (x : Z * gzst * list Z) (es : list ZHooksD.zev) (d1 : DS) (st1 : PState)
        (ms1 : machine_state),
      INV m2 st d LBL fc (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) ->
      WHC m2 d LBL p (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) -> gz_size g <> 0 ->
      0 < len < 2 ^ 31 -> gz_pos g + gz_skip g + len <= GZ_OFF_MAX -> DState.d_alloc_n d + 1 < 2 ^ 31 ->
      sP (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) src x es -> wexit d (gz_blks g) es d1 ->
      GzWriteS.gz_c_post_c psegsUS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
        CC.gzc_sched_fpU CC.gzc_rauxv_okU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC (wz W.GWR_1b4) (I.Hnd.gzw_spk sp) gp tp
        (wz len) (wz p) (wz len) (wz (-1)) (wz (2 ^ 32 - 1)) (wz len) s6 s7 s8 s9 s10 s11 LB LBL lo B p m2
        (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) d (x, d1) st1 ms1 ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wdk (Z.to_nat len) len len len x hk) d1)
        st1 Q ms1.
    Proof using HENTRY.
      intros m2 st d LBL fc g buf len src [[r g4] src'] es d1 st1 ms1 HI2 HW2 NZ HL POS HAL HSP WEX HPC.
      destruct HSP as (((DW4 & PERM & CR & EXT & RR) & DR & _) & NT).
      cbn [fst snd] in DW4, PERM, CR, EXT, RR, DR, NT.
      destruct WEX as (EV & OK & ETK & ESCH & ECFG & SW1).
      cbv beta iota in HPC. unfold GzWriteS.gz_w_post in HPC. cbv beta iota in HPC.
      destruct HPC as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m3 & LBL'
                       & EMS & CP & BK & LK & (HW3 & _ & _ & AVLE & _ & _)).
      subst ms1. rewrite ret1b4.
      pose proof sp_hi as (SPL & SPR & AT0).
      destruct (inv_cpre m2 st d LBL fc _ HI2 ltac:(lia)) as (_ & _ & _ & _ & _ & _ & _ & A0d).
      assert (N1 : Z.of_nat (GzRunS.gz_ntick es) <= 1).
      { unfold GzCompRunPf.ntk in NT. cbn [fst] in NT. destruct (r =? -1); lia. }
      assert (TK : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite ETK. unfold GzRunFacts.gz_tick_end.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
      assert (TK0 : DState.d_alloc_n d <= DState.d_alloc_n d1) by lia.

      assert (HI3 : INV m3 st1 d1 LBL' fc' g4).
      { apply (HPOST HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m2 st d LBL fc _ m3 st1 d1
                 LBL' fc' g4 HENTRY HI2 HW2 CP BK LK OK HW3).
        - exact (proj1 CR).
        - intros b Hb. apply (Permutation_in _ PERM) in Hb.
          destruct (GzZrC5d.kept_fresh es (DState.d_alloc_n d) _ b A0d ltac:(lia) EV Hb) as [Ho|Hf];
            [left; exact Ho| right; exact Hf].
        - exact ESCH.
        - exact ECFG.
        - exact TK0. }
      destruct (inv_cpre m3 st1 d1 LBL' fc' g4 HI3 ltac:(lia)) as (HR3 & MI3 & _).
      destruct (DP.gwc_cells_rd CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 d1 LBL' p g4 HW3)
        as (PB & C16 & _ & _ & _ & C144 & _).
      destruct (DP.gwc_bounds CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 d1 LBL' p g4 HW3)
        as (_ & AVR & SKR & POR & _ & _ & _).
      pose proof (p_pos m3 st1 d1 LBL' fc' g4 HI3 ltac:(lia)) as P0.
      pose proof (HP.L_DEFREP_HF CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
                    CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC HLAWS)
        as FDH.
      pose proof (HP.L_INFREP_HF CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU CC.gzc_sched_fpU
                    CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC HLAWS)
        as FIH.
      destruct CR as (ES & ESZ & _ & _ & ESK & _ & AV & _ & _ & EPOS & _).
      change (gz_pos (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with (gz_pos g) in EPOS.
      change (gz_skip (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with (gz_skip g) in ESK.
      change (gz_size (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with (gz_size g) in ESZ.
      change (gz_avail_in (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with len in AV.
      assert (NZ4 : gz_size g4 <> 0) by (rewrite ESZ; exact NZ).
      unfold GZ_OFF_MAX in POS.

      destruct RR as [(R0 & _) | (R1 & _)].
      - subst r. pose proof (DR eq_refl) as A40.
        apply wdk_done_evt; [lia | lia |].
        eapply (W.wr_dupd _ p len (gz_avail_in g4) (gz_pos g4) len m3 F' fc');
          [exact P0 | exact PB | lia | lia | lia | lia | lia | exact MI3 | exact C144 | exact C16 |].
        intros m4 y11 y12 y13 y14 MU4 WM4 MI4 C16'.
        assert (HW5 : WHC m4 d1 LBL' p (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)).
        { apply (DP.gwd_set_pos CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 m4 d1 LBL' p g4
                   (len - gz_avail_in g4) FDH FIH HW3 ltac:(lia) ltac:(unfold GZ_OFF_MAX; lia)); [| exact WM4 | exact C16'].
          apply (fp_out st1 m3 m4 d1 LBL' g4 [(p + 16, p + 24)] (p + 16) (p + 24) HR3 P0 PB MU4).
          intros a Ha. cbn [outside]. split; [exact Ha | exact I]. }
        assert (HI4 : INV m4 st1 d1 LBL' fc' (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)).
        { apply (inv_keep m3 m4 st1 d1 LBL' fc' g4 _ [(p + 16, p + 24)] HI3 MU4 WM4 MI4); [| reflexivity | reflexivity].
          intros a Ha. cbn [outside]. split; [lia | exact I]. }
        destruct (inv_cpre m4 st1 d1 LBL' fc' _ HI4 ltac:(lia)) as (HR4 & _).
        destruct (DP.gwc_cells_rd CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 d1 LBL' p _ HW5)
          as (_ & _ & _ & _ & _ & _ & (w136 & C136) & (ia & C48 & INA)).
        replace (len - (len - gz_avail_in g4)) with 0 by lia.
        eapply (W.wr_ddone _ p 0 ia w136 m4 F' fc'); [exact P0 | exact PB | lia | lia | exact MI4 | exact C48 | exact C136 |].
        intros m5 y10 MU5 WM5 MI5 C136'.
        assert (HW6 : WH m5 d1 LBL' p (gz_set_next_in (GpBuf 0)
                                          (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4))).
        { apply (DP.gwd_exit_ok CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 m5 d1 LBL' p _ ia FDH FIH HW5 NZ4 A40
                   (INA NZ4)); [| exact WM5 | exact C136'].
          apply (fp_out st1 m4 m5 d1 LBL' _ [(p + 136, p + 144)] (p + 136) (p + 144) HR4 P0 PB MU5).
          intros a Ha. cbn [outside]. split; [exact Ha | exact I]. }
        assert (HI6 : INV m5 st1 d1 LBL' fc' (gz_set_next_in (GpBuf 0)
                                                (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4))).
        { apply (inv_keep m4 m5 st1 d1 LBL' fc' _ _ [(p + 136, p + 144)] HI4 MU5 WM5 MI5); [| reflexivity | reflexivity].
          intros a Ha. cbn [outside]. split; [lia | exact I]. }
        rewrite spk_eq.
        eapply dir_exit; [exact HI6 | exact HW6 | lia].
      - subst r.
        apply wdk_fail_evt.
        eapply (W.wr_dupd _ p len (gz_avail_in g4) (gz_pos g4) len m3 F' fc');
          [exact P0 | exact PB | lia | lia | lia | lia | lia | exact MI3 | exact C144 | exact C16 |].
        intros m4 y11 y12 y13 y14 MU4 WM4 MI4 C16'.
        assert (HW5 : WHC m4 d1 LBL' p (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)).
        { apply (DP.gwd_set_pos CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 m4 d1 LBL' p g4
                   (len - gz_avail_in g4) FDH FIH HW3 ltac:(lia) ltac:(unfold GZ_OFF_MAX; lia)); [| exact WM4 | exact C16'].
          apply (fp_out st1 m3 m4 d1 LBL' g4 [(p + 16, p + 24)] (p + 16) (p + 24) HR3 P0 PB MU4).
          intros a Ha. cbn [outside]. split; [exact Ha | exact I]. }
        assert (HI4 : INV m4 st1 d1 LBL' fc' (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)).
        { apply (inv_keep m3 m4 st1 d1 LBL' fc' g4 _ [(p + 16, p + 24)] HI3 MU4 WM4 MI4); [| reflexivity | reflexivity].
          intros a Ha. cbn [outside]. split; [lia | exact I]. }
        destruct (inv_cpre m4 st1 d1 LBL' fc' _ HI4 ltac:(lia)) as (HR4 & _).
        destruct (DP.gwc_cells_rd CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 d1 LBL' p _ HW5)
          as (_ & _ & _ & C76 & _ & C144' & (w136 & C136) & (ia & C48 & INA)).
        destruct (DP.gwc_bounds CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 d1 LBL' p _ HW5)
          as (_ & _ & _ & _ & AGR & _ & _).
        change (gz_again (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)) with (gz_again g4) in AGR.
        eapply (W.wr_derr _ p len (len - (len - gz_avail_in g4)) (gz_again g4) ia w136 _ m4 F' fc');
          [exact P0 | exact PB | lia | lia | lia | exact MI4 | exact C48 | exact C76
          | exact C136 | exact C144' |].
        intros m5 y10 y11' MU5 WM5 MI5 C136' C144''.
        assert (HW6 : WH m5 d1 LBL' p (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0
                                          (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)))).
        { apply (DP.gwd_exit_err CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m4 m5 d1 LBL' p _ ia FDH FIH HW5 NZ4
                   (INA NZ4)); [| exact WM5 | exact C136' | exact C144''].
          apply (fp_out st1 m4 m5 d1 LBL' _ [(p + 136, p + 144); (p + 144, p + 148)] (p + 136) (p + 148) HR4 P0 PB MU5).
          intros a Ha. cbn [outside]. split; [lia | split; [lia | exact I]]. }
        assert (HI6 : INV m5 st1 d1 LBL' fc' (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0
                                                (gz_set_pos (SysState.s64 (gz_pos g4 + (len - gz_avail_in g4))) g4)))).
        { apply (inv_keep m4 m5 st1 d1 LBL' fc' _ _ [(p + 136, p + 144); (p + 144, p + 148)] HI4 MU5 WM5 MI5);
            [| reflexivity | reflexivity].
          intros a Ha. cbn [outside]. split; [lia | split; [lia | exact I]]. }
        rewrite spk_eq.
        eapply dir_exit; [exact HI6 | exact HW6 | lia].
    Qed.

    Lemma dir_slice : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
        (buf len : Z) (src : list Z)
        (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word),
      INV m st d LBL fc g -> WH m d LBL p g -> gz_size g <> 0 ->
      0 < len < 2 ^ 31 -> 0 < buf -> buf + len < 2 ^ 63 -> len <= zlen src -> byte_list src ->
      bytes_at psegsUS m0 buf (zbytes src) ->
      GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB sp tp buf len ->
      (forall x, buf <= x < buf + len -> ~ gzfp (CC.gzc_bmapU (DState.d_blocks d0) LBL0) p g0 x) ->
      gz_pos g + gz_skip g + len <= GZ_OFF_MAX ->
      DState.d_alloc_n d + GzWriteDS.GZCOMP_TICKS_D < 2 ^ 31 ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                      (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len))
                                   (gz_set_next_in (GpAt buf) g) src len len) d) st Q
        (MS (mkR x1 (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf)
                 x19 x20 x21 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz W.GWR_188) fc None m (seg_rom psegsUS)).
    Proof using HENTRY.
      intros m st d LBL fc g buf len src x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 F
             HI HW NZ HL Hb0 Hb63 LS BS BY KEPT NX POS HAL.
      change GzWriteDS.GZCOMP_TICKS_D with 8 in HAL.
      apply (run_eq _ (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                                 (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) src ZW_NO_FLUSH)
                                   (fun x => wdk (Z.to_nat len) len len len x hk)) d st Q _).
      { cbv beta. rewrite wdir_S_eq. replace (Z.min UINT_MAX len) with len by (unfold UINT_MAX; lia). reflexivity. }
      pose proof (GzWriteS.gz_whandle_whandle_c psegsUS CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m d LBL p g HW)
        as HWC.
      destruct (inv_cpre m st d LBL fc g HI ltac:(lia)) as (HR & MI & _ & _ & SW & _).
      destruct (DP.gwc_cells_rd CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m d LBL p g HWC) as (PB & _).
      pose proof (p_pos m st d LBL fc g HI ltac:(lia)) as P0.
      assert (WW : GzWriteRun.gz_wokw g) by (destruct HW as (_ & _ & _ & (WWg & _) & _); exact WWg).
      assert (DW3 : Q2.dwok (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) src).
      { destruct WW as (WK & WX). split; [exact (Q2.wokr_of_wok g WK)|]. split; [exact WX|].
        split; [exists buf; reflexivity|].
        change (gz_avail_in (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with len. split; [lia|].
        split; [lia| exact BS]. }
      assert (S8 : 8 <= gz_size (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) by exact (size8 g (proj1 WW) NZ).
      pose proof (HP.gzw_depths) as (_ & _ & _ & _ & DC0 & DC64 & _).
      pose (Q1 := fun (res : (Z * gzst * list Z) * DS) (st' : PState) (ms' : machine_state) =>
        exists m2 : mem, INV m2 st d LBL fc (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))
          /\ WHC m2 d LBL p (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))
          /\ GzWriteS.gz_c_post_c psegsUS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
               CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC (wz W.GWR_1b4)
               (I.Hnd.gzw_spk sp) gp tp (wz len) (wz p) (wz len) (wz (-1)) (wz (2 ^ 32 - 1)) (wz len) s6 s7 s8 s9 s10 s11
               LB LBL lo B p m2 (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) d res st' ms').
      apply (seq_core (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                   (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) src ZW_NO_FLUSH)
               (fun x hk => wdk (Z.to_nat len) len len len x hk) 1 (gz_blks g)
               (sP (gz_set_avail_in len (gz_set_next_in (GpAt buf) g)) src) d st Q _ Q1).
      - destruct (slice_at _ src d DW3 S8 SW) as (x & gh1 & es & E & R). exists x, gh1, es. split; [exact E | exact R].
      - intros x es (((_ & _ & _ & _ & RR) & DR & _) & _) gh _.
        apply wdk_run; [destruct RR as [(R0 & _)|(R1 & _)]; [left|right]; assumption | exact DR].
      - intros x. apply wdk_lfr.
      - exact (ids_of m st d LBL fc g HI HWC ltac:(lia)).
      - apply (implM_evt psegsUS _ st Q1 (fun ms' => exists m2 : mem,
                  INV m2 st d LBL fc (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))
                  /\ WHC m2 d LBL p (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))
                  /\ ms' = MS (mkR (wz W.GWR_1b4) (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) (wz p) (wz 0) x12 x13
                                   x14 x15 x16 x17 (wz len) (wz (-1)) (wz (2 ^ 32 - 1)) (wz len) s6 s7 s8 s9 s10 s11 x28
                                   x29 x30 x31) F (wz AddrUS.f_gz_comp) fc None m2 (seg_rom psegsUS))).
        + apply (slice_entry m st d LBL fc g buf len _ x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30
                   x31 F HI HWC NZ HL ltac:(lia) ltac:(lia)).
          intros m2 HI2 HW2. exists m2. split; [exact HI2|]. split; [exact HW2| reflexivity].
        + intros ms' (m2 & HI2 & HW2 & ->).
          eapply implM_mono.
          { apply (HCOMP (wz W.GWR_1b4) (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) (wz p) (wz 0) x12 x13 x14 x15
                     x16 x17 (wz len) (wz (-1)) (wz (2 ^ 32 - 1)) (wz len) s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 F fc m2 st d
                     LB LBL p _ 0 src lo B).
            - rewrite unsigned_lit; [reflexivity| lia].
            - reflexivity.
            - lia.
            - exact HW2.
            - apply (zinbuf_full m2 st d LBL fc _ buf src HI2 eq_refl); cbn [gz_avail_in gz_set_avail_in];
                first [lia | exact BS | exact BY | exact KEPT | exact NX].
            - intros _ a _ Av. change (gz_avail_in (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with len in Av.
              lia.
            - intros [Hn|Av]; [exfalso; exact (Hn buf eq_refl)|].
              change (gz_avail_in (gz_set_avail_in len (gz_set_next_in (GpAt buf) g))) with len in Av. lia.
            - apply (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m2 st d LBL fc _
                       GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D (wz W.GWR_1b4) HI2 DC0 DC64);
                [change GzWriteDS.GZCOMP_TICKS_D with 8; lia | change GzWriteDS.GZCOMP_TICKS_D with 8; lia |].
              unfold W.GWR_1b4. vm_compute. reflexivity. }
          intros res st' ms'' HPC. exists m2. split; [exact HI2|]. split; [exact HW2| exact HPC].
      - intros x es d1 st1 ms1 HSP WEX (m2 & HI2 & HW2 & HPC).
        exact (slice_back m2 st d LBL fc g buf len src x es d1 st1 ms1 HI2 HW2 NZ HL POS ltac:(lia) HSP WEX HPC).
    Qed.

    Lemma dir_entry : forall (mc : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
        (buf len : Z) (src : list Z)
        (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word),
      INV mc st d LBL fc g -> WH mc d LBL p g -> gz_size g <> 0 ->
      0 < len < 2 ^ 31 -> 0 < buf -> buf + len < 2 ^ 63 -> len <= zlen src -> byte_list src ->
      bytes_at psegsUS m0 buf (zbytes src) ->
      GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB sp tp buf len ->
      (forall x, buf <= x < buf + len -> ~ gzfp (CC.gzc_bmapU (DState.d_blocks d0) LBL0) p g0 x) ->
      gz_pos g + gz_skip g + len <= GZ_OFF_MAX ->
      DState.d_alloc_n d + GzWriteDS.GZCOMP_TICKS_D < 2 ^ 31 ->
      implM psegsUS (WriteSpecU.wr_dir_z g buf src len d) st Q
        (MS (mkR x1 (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) x10 x11 x12 x13 x14 x15 x16 x17 (wz buf)
                 sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz WriteSpecU.GWR_16c) fc None mc (seg_rom psegsUS)).
    Proof using HENTRY.
      intros mc st d LBL fc g buf len src x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F
             HI HW NZ HL Hb0 Hb63 LS BS BY KEPT NX POS HAL.
      change GzWriteDS.GZCOMP_TICKS_D with 8 in HAL.
      pose proof (GzWriteS.gz_whandle_whandle_c psegsUS CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC mc d LBL p g HW)
        as HWC.
      destruct (inv_cpre mc st d LBL fc g HI ltac:(lia)) as (HR & MI & _ & _ & SW & _ & _ & A0d).
      destruct (DP.gwc_cells_rd CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC mc d LBL p g HWC)
        as (PB & _ & _ & _ & _ & C144 & _).
      destruct (DP.gwc_bounds CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC mc d LBL p g HWC) as (SZR & AVR & _).
      pose proof (DP.gwc_wbounds CC.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC mc d LBL p g HW) as AVS.
      pose proof (p_pos mc st d LBL fc g HI ltac:(lia)) as P0.
      assert (WW : GzWriteRun.gz_wokw g) by (destruct HW as (_ & _ & _ & (WWg & _) & _); exact WWg).
      pose proof (HP.gzw_depths) as (_ & _ & _ & _ & DC0 & DC64 & _).
      change (wz WriteSpecU.GWR_16c) with (wz W.GWR_16c).
      unfold WriteSpecU.wr_dir_z.
      destruct (Z.eqb_spec (gz_avail_in g) 0) as [A0|A0].
      -
        apply (run_eq _ (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len))
                                     (gz_set_next_in (GpAt buf) g) src len len) d st Q _).
        { exact (dir_m_a0 HK g buf src len A0 (ZHooksS.gs0 d)). }
        rewrite A0 in C144.
        apply (implM_evt psegsUS _ st Q (fun ms' => ms' = MS (mkR x1 (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) (wz 0)
                  x11 x12 x13 x14 x15 x16 x17 (wz buf) sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                  F (wz W.GWR_188) fc None mc (seg_rom psegsUS))).
        + eapply W.wr_d0; [exact P0 | exact PB | exact C144 | apply evt_done; reflexivity].
        + intros ms' ->.
          exact (dir_slice mc st d LBL fc g buf len src x1 x5 x6 x7 (wz 0) x11 x12 x13 x14 x15 x16 x17 sv3 sv4 sv5 x28 x29
                   x30 x31 F HI HW NZ HL Hb0 Hb63 LS BS BY KEPT NX POS ltac:(change GzWriteDS.GZCOMP_TICKS_D with 8; lia)).
      -
        destruct (comp_at g d WW (size8 g (proj1 WW) NZ) SW) as (x & gh1 & es & Ex & REST).
        apply (run_eq _ (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g []
                                                   ZW_NO_FLUSH) (fun y => wk3 buf src len y hk)) d st Q _).
        { exact (dir_m_nz HK g buf src len (ZHooksS.gs0 d) x gh1 A0 Ex). }
        pose (Q1 := GzWriteS.gz_c_post_c psegsUS CC.gzc_SYS_BU CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
                      CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC (wz W.GWR_180)
                      (I.Hnd.gzw_spk sp) gp tp (wz len) (wz p) (wz buf) sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 LB LBL lo B p mc g d).
        apply (seq_core (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] ZW_NO_FLUSH)
                 (fun y hk => wk3 buf src len y hk) 1 (gz_blks g) (cP g) d st Q _ Q1).
        + exists x, gh1, es. split; [exact Ex | exact REST].
        + intros [[r2 g2] e2] es' ((WW2 & _ & CR2 & _) & _) gh SWg. cbn [fst snd] in WW2, CR2.
          apply wk3_run; [exact WW2 | cbn [fst snd]; rewrite (proj1 (proj2 CR2)); exact NZ | lia | exact LS | exact BS
                         | exact SWg].
        + intros y. apply wk3_lfr.
        + exact (ids_of mc st d LBL fc g HI HWC ltac:(lia)).
        + apply (implM_evt psegsUS _ st Q1 (fun ms' => ms' = MS (mkR (wz W.GWR_180) (I.Hnd.gzw_spk sp) gp tp x5 x6 x7
                    (wz len) (wz p) (wz p) (wz 0) x12 x13 x14 x15 x16 x17 (wz buf) sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 x28 x29 x30
                    x31) F (wz AddrUS.f_gz_comp) fc None mc (seg_rom psegsUS))).
          * eapply (W.wr_d1 _ p (gz_avail_in g) mc F fc); [exact P0 | exact PB | lia | exact A0 | exact C144 |].
            apply evt_done. reflexivity.
          * intros ms' ->.
            apply (HCOMP (wz W.GWR_180) (I.Hnd.gzw_spk sp) gp tp x5 x6 x7 (wz len) (wz p) (wz p) (wz 0) x12 x13 x14 x15
                     x16 x17 (wz buf) sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 F fc mc st d LB LBL p g 0 [] lo B).
            -- rewrite unsigned_lit; [reflexivity| lia].
            -- reflexivity.
            -- lia.
            -- exact HWC.
            -- intros a Ea Av. exfalso.
               destruct (HCPS mc d LBL p g LB (I.Hnd.gzw_spk sp) tp HW) as (_ & HG).
               destruct (HG a Ea Av) as (_ & _ & _ & _ & _ & Hle & _). cbn [length Z.of_nat] in Hle. lia.
            -- intros _ a _ Av. exfalso. exact (A0 Av).
            -- intros _. reflexivity.
            -- apply (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 mc st d LBL fc g
                         GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D (wz W.GWR_180) HI DC0 DC64);
                 [change GzWriteDS.GZCOMP_TICKS_D with 8; lia | change GzWriteDS.GZCOMP_TICKS_D with 8; lia |].
               unfold W.GWR_180. vm_compute. reflexivity.
        +
          intros [[r2 g2] e2] es' d1 st1 ms1 HCP WEX HPC.
          destruct HCP as ((WW2 & PERM & CR & RR) & NT & DR). cbn [fst snd] in WW2, PERM, CR, RR, NT, DR.
          destruct WEX as (EV & OK & ETK & ESCH & ECFG & SW1).
          unfold Q1, GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HPC. cbv beta iota in HPC.
          destruct HPC as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m' & LBL'
                           & EMS & CP & BK & LK & (HW2c & _ & HWS & _ & _ & _)).
          subst ms1. rewrite ret180.
          assert (N1 : Z.of_nat (GzRunS.gz_ntick es') <= 1).
          { unfold GzCompRunPf.ntz in NT. cbn [fst] in NT. destruct (r2 =? -1); lia. }
          assert (TK : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es')).
          { rewrite ETK. unfold GzRunFacts.gz_tick_end.
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; lia. }
          assert (HI2 : INV m' st1 d1 LBL' fc' g2).
          { apply (HPOST HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 mc st d LBL fc g m'
                     st1 d1 LBL' fc' g2 HENTRY HI HWC CP BK LK OK HW2c).
            - exact (proj1 CR).
            - intros b Hb. apply (Permutation_in _ PERM) in Hb.
              destruct (GzZrC5d.kept_fresh es' (DState.d_alloc_n d) _ b A0d ltac:(lia) EV Hb) as [Ho|Hf];
                [left; exact Ho| right; exact Hf].
            - exact ESCH.
            - exact ECFG.
            - lia. }
          pose proof (HWS HW) as HW2.
          destruct CR as (_ & ESZ & _ & _ & ESK & _ & _ & _ & _ & EPOS & _).
          destruct RR as [(R0 & _) | (R1 & _)].
          * subst r2.
            apply (run_eq _ (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat len))
                                         (gz_set_next_in (GpAt buf) g2) src len len) d1 st1 Q _); [reflexivity|].
            apply (implM_evt psegsUS _ st1 Q (fun ms' => ms' = MS (mkR (wz W.GWR_180) (I.Hnd.gzw_spk sp) gp tp t0 t1 t2
                      (wz len) (wz p) (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 (wz buf) sv3 sv4 sv5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F' (wz W.GWR_188) fc' None m' (seg_rom psegsUS))).
            -- eapply W.wr_d1ok; [lia | lia | apply evt_done; reflexivity].
            -- intros ms' ->. unfold GzCompRunPf.ntz in NT. cbn [fst Z.eqb Pos.eqb] in NT.
               exact (dir_slice m' st1 d1 LBL' fc' g2 buf len src (wz W.GWR_180) t0 t1 t2 (wz 0) (wz (-1)) a2 a3 a4 a5 a6
                        a7 sv3 sv4 sv5 t3 t4 t5 t6 F' HI2 HW2 ltac:(rewrite ESZ; exact NZ) HL Hb0 Hb63 LS BS BY KEPT NX
                        ltac:(rewrite EPOS, ESK; exact POS) ltac:(change GzWriteDS.GZCOMP_TICKS_D with 8; lia)).
          * subst r2.
            apply (run_eq _ (fun _ => ZIface.sret (0, g2)) d1 st1 Q _); [reflexivity|].
            apply lift_ret_evt.
            eapply W.wr_d1err.
            rewrite spk_eq. eapply dir_exit; [exact HI2 | exact HW2 | lia].
    Qed.

  End DirPath.

  Theorem gz_write_dirU : @WriteSpecU.wr_dir_stmt rc.
  Proof.
    unfold WriteSpecU.wr_dir_stmt, WriteSpecU.wr_inv.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B m1 st1 d1 LBL1 g1 fc1 j
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F1
           (CPRE0 & MI1 & STK1 & FR1 & CP1 & BK1 & LK1 & WH1 & NZ1 & AL1 & HL & Hb0 & Hb63 & LS & BS & BY1 & BY0 & KEPT
            & NX1 & NX0 & POS & (mp & ENT & INV1)) PTR LOW SZ.
    pose proof CPRE0 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & HANT & _)).
    rewrite <- spk_eq.
    apply (dir_entry m st d LB LBL ra sp tp fc lo B mp p g s0 s1 s2 s3 s4 s5 gp s6 s7 s8 s9 s10 s11 ENT m1 st1 d1 LBL1
             fc1 g1 buf len src x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F1 INV1 WH1 NZ1 HL Hb0 Hb63 LS
             BS BY0).
    - intros x range. apply KEPT. lia.
    - intros x range. apply NX0. lia.
    - destruct WH1 as (_ & _ & HV & _). rewrite HV in POS. lia.
    - change GzWriteDS.GZCOMP_TICKS_D with 8. change GzWriteDS.GZ_RUN_TICKS_D with 8 in AL1.
      change GzWriteDS.GZWRITE_TICKS_D with 24 in HANT. lia.
  Qed.
End WriteDirectU.
