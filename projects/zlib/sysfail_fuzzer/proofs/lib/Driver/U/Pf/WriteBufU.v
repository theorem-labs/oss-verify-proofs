(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate WriteBufU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Common/DrvAgree.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require ClosedArmsU238.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteDSU.
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts GzRunS
  GzWriteRun GzWriteRunPf GzCompRunPf GzWritePf DeflMuFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzCallConcU GzRepsC GzCompAtCU F_memcpy GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzWriteS GzWriteDS GzKeepSeqP ZliftSKitP ZliftSeqDP GzZrC3 GzZrC5d.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require WriteStateU WriteSpecU Gz_writeWalkSU WriteBufStateU WriteLawsU WriteHandleU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_in_appendU.
Import ListNotations.
Open Scope Z_scope.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.WriteStateU.
Module W := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_writeWalkSU.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
Local Notation wz z := (Z_to_bv 64 z).

Definition wbk (f : nat) (src : list Z) (len put : Z) (rg : Z * gzst) (hk : GH) : SMG (Z * gzst) :=
  let '(r, g) := rg in
  if r =? -1 then ZIface.sret (if gz_again g =? 0 then 0 else put - len, g)
  else wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g src len put.

Definition wk_ids_ok (d : DS) (own : list N) (n : Z) : Prop :=
  List.NoDup own /\ incl own (map fst (DState.d_blocks d)) /\ List.NoDup (map fst (DState.d_blocks d))
  /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
  /\ 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + n <= 2 ^ 32.

Definition wexit (d : DS) (own : list N) (es : list ZHooksD.zev) (d1 : DS) : Prop :=
  GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es /\ GzKeepSeqP.gz_oldkeep d d1
  /\ DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es
  /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
  /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)).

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
  destruct R1 as (a & gh1 & es & E1 & EL & Esch & Ecfg & EV & Etk & Ent & SW1 & HP).
  destruct IDS as (NDO & INC & ND & LT & T0 & TR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 m1 n d own st Q1 ms a gh1 es
                E1 EL EV Ent NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys] in Esch, Ecfg, Etk, SW1.
  subst sch1 cfg1.
  destruct (KR a es HP (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) SW1) as (b & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, k a HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (b, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (KL a _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0 m1 k d a t1 s1 e1 l1 b t2 s2 e2 l2 st _ Q ms
           E1 E2l Hi').
  intros d1 st1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
  apply (HC a es d1 st1 ms1 HP); [| exact HQ1].
  split; [exact EV|]. split; [exact OK|]. split; [rewrite Ean; exact Etk|].
  split; [exact Esc1|]. split; [exact Ecf1|]. rewrite Edt. exact SW1.
Qed.

Lemma size8 : forall g, gz_wok g -> gz_size g <> 0 -> 8 <= gz_size g.
Proof. intros g W NZ. pose proof W as (_ & W1 & _ & _ & _ & _ & _ & _ & _ & ZN). destruct (ZN NZ) as (SZ & _). lia. Qed.

Lemma wb_copy : forall g len, gz_wok g -> gz_size g <> 0 -> 0 <= len ->
  0 <= I.Hnd.gzw_have g <= gz_size g /\ I.Hnd.gzw_copy g len = Z.min (gz_size g - I.Hnd.gzw_have g) len
  /\ (gz_avail_in g = 0 -> I.Hnd.gzw_have g = 0).
Proof.
  intros g len W NZ L0. pose proof W as (_ & W1 & W2 & _ & _ & _ & _ & _ & _ & ZN).
  destruct (ZN NZ) as (SZ & _ & INC & _).
  unfold I.Hnd.gzw_copy, I.Hnd.gzw_have, I.Hnd.gzw_g1.
  destruct (Z.eqb_spec (gz_avail_in g) 0) as [A0|A0].
  - cbn [gz_next_in gz_set_next_in gz_avail_in gz_size ptr_off]. rewrite A0.
    rewrite Z.mod_small by (unfold UINT_MAX; lia). split; [lia|]. split; [reflexivity| lia].
  - destruct INC as [(A & _)|(q & EN & Q0 & AP & QA)]; [exfalso; exact (A0 A)|].
    rewrite EN. cbn [ptr_off].
    rewrite Z.mod_small by (unfold UINT_MAX; lia). split; [lia|]. split; [reflexivity| lia].
Qed.

Lemma wb_facts : forall g src len, GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 < len -> len <= zlen src ->
  byte_list src ->
  GzWriteRun.gz_wokw (I.Hnd.gzw_bstep g src len) /\ gz_blks (I.Hnd.gzw_bstep g src len) = gz_blks g
  /\ gz_size (I.Hnd.gzw_bstep g src len) = gz_size g /\ 0 <= I.Hnd.gzw_copy g len <= len.
Proof.
  intros g src len WW NZ L LS BS.
  destruct (GzWritePf.GzWbuf_p2.wbuf_step g src len (I.Hnd.gzw_g1 g) (I.Hnd.gzw_have g) (I.Hnd.gzw_copy g len) _
              (I.Hnd.gzw_bstep g src len) WW NZ L LS BS eq_refl eq_refl eq_refl eq_refl eq_refl) as (W & B & _ & S & C & _).
  split; [exact W|]. split; [exact B|]. split; [exact S | exact C].
Qed.

Lemma wbk_lfr : forall f src len put rg, GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => wbk f src len put rg hk).
Proof.
  intros f src len put [r g]. unfold wbk. cbv beta iota.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret| apply GzWriteRunPf.lfr_wbuf_loop].
Qed.

Lemma wbk_run : forall f src len put rg gh, GzWriteRun.gz_wokw (snd rg) -> gz_size (snd rg) <> 0 ->
  0 < len <= put -> len <= zlen src -> byte_list src -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  KR_ok (fun hk => wbk f src len put rg hk) gh.
Proof.
  intros f src len put [r g] gh WW NZ L LS BS SW. cbn [snd] in WW, NZ. unfold KR_ok, wbk. cbv beta iota.
  destruct (r =? -1); [kret|].
  destruct (GzWritePf.GzWbuf_p3.wbuf_runLd3 f g src len put (gz_blks g) WW NZ (Permutation_refl _) L LS BS gh SW)
    as (x & gh' & es & E & _ & Es & Ec & _).
  exists x, gh'. split; [exact E| split; assumption].
Qed.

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

Lemma wbuf_S_eq : forall (hk : GH) f g src len put,
  wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put
  = if len - I.Hnd.gzw_copy g len =? 0 then ZIface.sret (put, I.Hnd.gzw_bstep g src len)
    else ZIface.sbind (gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m (I.Hnd.gzw_bstep g src len) ZW_NO_FLUSH)
           (fun rg => wbk f (zskip (I.Hnd.gzw_copy g len) src) (len - I.Hnd.gzw_copy g len) put rg hk).
Proof. intros. reflexivity. Qed.

Lemma wbuf_done : forall f g src len put (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  len - I.Hnd.gzw_copy g len = 0 -> Q ((put, I.Hnd.gzw_bstep g src len), d) st ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put) d) st Q ms.
Proof.
  intros f g src len put d st Q ms H0 HQ.
  apply (run_eq _ (fun _ => ZIface.sret (put, I.Hnd.gzw_bstep g src len)) d st Q ms); [| exact (lift_ret _ _ d st Q ms HQ)].
  cbv beta. rewrite wbuf_S_eq, (proj2 (Z.eqb_eq _ 0) H0). reflexivity.
Qed.

Lemma wbuf_pass_seq : forall f g src len put (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
    (Q1 : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop),
  len - I.Hnd.gzw_copy g len <> 0 ->
  GzWriteRun.gz_wokw g -> gz_size g <> 0 -> 0 < len <= put -> len <= zlen src -> byte_list src ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> wk_ids_ok d (gz_blks (I.Hnd.gzw_bstep g src len)) 1 ->
  implM psegsUS (GzWriteS.gz_comp_z (I.Hnd.gzw_bstep g src len) [] ZW_NO_FLUSH d) st Q1 ms ->
  (forall r g2 ext' es d1 st1 ms1,
     GzCompRunPf.cm_rel (I.Hnd.gzw_bstep g src len) (gz_blks (I.Hnd.gzw_bstep g src len)) (r, g2)
       (GzRunS.gz_kept (gz_blks (I.Hnd.gzw_bstep g src len)) es) ->
     Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz (r, g2) -> (r = 0 -> gz_avail_in g2 = 0) ->
     wexit d (gz_blks (I.Hnd.gzw_bstep g src len)) es d1 -> Q1 ((r, g2, ext'), d1) st1 ms1 ->
     implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => wbk f (zskip (I.Hnd.gzw_copy g len) src) (len - I.Hnd.gzw_copy g len) put (r, g2) hk) d1)
       st1 Q ms1) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) g src len put) d) st Q ms.
Proof.
  intros f g src len put d st Q ms Q1 Hne WW NZ LP LS BS SW IDS Hi HC.
  destruct (wb_facts g src len WW NZ ltac:(lia) LS BS) as (WW1 & _ & S1 & C1).
  assert (NZ1 : gz_size (I.Hnd.gzw_bstep g src len) <> 0) by (rewrite S1; exact NZ).
  destruct (comp_at (I.Hnd.gzw_bstep g src len) d WW1 (size8 _ (proj1 WW1) NZ1) SW) as (x & gh1 & es & Ex & R).
  apply (run_eq _ (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m
                                             (I.Hnd.gzw_bstep g src len) [] ZW_NO_FLUSH)
                               (fun x => let '(r0, g0, _) := x in
                                         wbk f (zskip (I.Hnd.gzw_copy g len) src) (len - I.Hnd.gzw_copy g len) put
                                           (r0, g0) hk))
           d st Q ms).
  { cbv beta. rewrite wbuf_S_eq, (proj2 (Z.eqb_neq _ 0) Hne). unfold gz_comp_m, ZIface.sbind. rewrite Ex.
    cbn [Prog.mbind fst snd].
    destruct x as [[r0 g0] e0]. unfold ZIface.sret. cbn [Prog.mbind fst snd]. reflexivity. }
  apply (seq_core (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (I.Hnd.gzw_bstep g src len) []
                               ZW_NO_FLUSH)
           (fun x hk => let '(r0, g0, _) := x in
                        wbk f (zskip (I.Hnd.gzw_copy g len) src) (len - I.Hnd.gzw_copy g len) put (r0, g0) hk)
           1 (gz_blks (I.Hnd.gzw_bstep g src len)) (cP (I.Hnd.gzw_bstep g src len)) d st Q ms Q1).
  - exists x, gh1, es. split; [exact Ex| exact R].
  - intros [[r g2] e'] es' ((WW2 & _ & (_ & Es2 & _) & _) & _) gh SW'. cbn [fst snd] in WW2, Es2. cbv beta iota.
    apply wbk_run; [exact WW2| cbn [snd]; rewrite Es2, S1; exact NZ| lia| |
                    apply GzWritePf.GzWdir_q2.byte_list_zskip; exact BS| exact SW'].
    rewrite GzWritePf.GzWdir_q2.zlen_zskip_d by lia. lia.
  - intros [[r g2] e']. cbv beta iota. apply wbk_lfr.
  - exact IDS.
  - exact Hi.
  - intros [[r g2] e'] es' d1 st1 ms1 (Hcm & Ent & DR) EX HQ1. exact (HC r g2 e' es' d1 st1 ms1 Hcm Ent DR EX HQ1).
Qed.

Lemma wbk_fail : forall f src len put g2 (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  Q ((if gz_again g2 =? 0 then 0 else put - len, g2), d) st ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wbk f src len put (-1, g2) hk) d) st Q ms.
Proof.
  intros f src len put g2 d st Q ms H.
  apply (run_eq _ (fun _ => ZIface.sret (if gz_again g2 =? 0 then 0 else put - len, g2)) d st Q ms);
    [reflexivity| exact (lift_ret _ _ d st Q ms H)].
Qed.

Lemma wbk_ok : forall f src len put r g2 (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  r <> -1 ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g2 src len put) d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => wbk f src len put (r, g2) hk) d) st Q ms.
Proof.
  intros f src len put r g2 d st Q ms Hr H.
  apply (run_eq _ (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g2 src len put) d st Q ms);
    [| exact H].
  cbv beta. unfold wbk. cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) Hr). reflexivity.
Qed.

Lemma wok_ni0 : forall g, gz_wok g -> gz_avail_in g = 0 -> gz_wok (gz_set_next_in (GpBuf 0) g).
Proof.
  intros g W A0. pose proof W as (_ & W8 & _ & _ & _ & WAG & WRS & WFN & _ & _).
  apply (GzCompRunPf.wok_frame g (gz_set_next_in (GpBuf 0) g));
    [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | reflexivity | reflexivity | intros q _ H; exact H | exact WAG | exact WRS | exact WFN | | | exact W].
  - intros _. left. split; [exact A0 | right; exists 0; split; [reflexivity |]].
    cbn [gz_want gz_set_next_in]. clear - W8. lia.
  - intros _. exact A0.
Qed.

Lemma gzrest_ni0 : forall (m : mem) L p0 g pa ma ia oa, gz_avail_in g = 0 ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p0 g pa ma ia oa ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p0 (gz_set_next_in (GpBuf 0) g) pa ma ia oa.
Proof.
  intros m L p0 g pa ma ia oa A0 H.
  assert (LV : gz_in_live (gz_set_next_in (GpBuf 0) g) = gz_in_live g).
  { unfold gz_in_live. cbn [gz_next_in gz_avail_in gz_set_next_in]. rewrite A0. destruct (gz_next_in g); reflexivity. }
  unfold gzrest in *. rewrite LV. exact H.
Qed.

Lemma zbytes_length : forall l, length (zbytes l) = length l.
Proof. intros l. unfold zbytes. apply List.length_map. Qed.

Lemma zbytes_firstn : forall k l, firstn k (zbytes l) = zbytes (firstn k l).
Proof. intros k l. unfold zbytes. apply List.firstn_map. Qed.

Lemma zfirst_len : forall c l, 0 <= c <= zlen l -> zlen (zfirst c l) = c.
Proof.
  intros c l Hc. unfold zlen, zfirst in *. rewrite List.length_firstn.
  rewrite Nat.min_l by lia. lia.
Qed.

Lemma zfirst_nil : forall c l, 0 < c <= zlen l -> zfirst c l <> [].
Proof.
  intros c l Hc E. pose proof (zfirst_len c l ltac:(lia)) as L. rewrite E in L. unfold zlen in L. cbn in L. lia.
Qed.

Lemma byte_list_zfirst : forall c l, byte_list l -> byte_list (zfirst c l).
Proof.
  intros c l H. unfold byte_list, zfirst in *. rewrite <- (firstn_skipn (Z.to_nat c) l) in H.
  apply Forall_app in H. exact (proj1 H).
Qed.

Lemma byte_list_zskip : forall c l, byte_list l -> byte_list (zskip c l).
Proof.
  intros c l H. unfold byte_list, zskip in *. rewrite <- (firstn_skipn (Z.to_nat c) l) in H.
  apply Forall_app in H. exact (proj2 H).
Qed.

Lemma zlen_zskip : forall c l, 0 <= c <= zlen l -> zlen (zskip c l) = zlen l - c.
Proof. intros c l Hc. unfold zlen, zskip in *. rewrite List.length_skipn. lia. Qed.

Lemma splice_nil : forall l off, 0 <= off <= zlen l -> splice l off [] = l.
Proof.
  intros l off H. unfold splice, zfirst, zskip, zlen in *. cbn [length app]. rewrite Z.add_0_r.
  apply firstn_skipn.
Qed.

Lemma bmap_key : forall bl LBL b blk, LibBlkMap.bmap bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (N.eqb_spec b' b) as [E|E]; [left; exact E | right; eapply IH; exact H].
Qed.

Lemma zbytes_skipn : forall k l, skipn k (zbytes l) = zbytes (skipn k l).
Proof.
  intros k l. unfold zbytes. revert l. induction k as [|k IH]; intros [|x l]; cbn; try reflexivity. apply IH.
Qed.

Lemma bytes_skip : forall (m : mem) a bs k, bytes_at psegsUS m a bs -> (k <= length bs)%nat ->
  bytes_at psegsUS m (a + Z.of_nat k) (skipn k bs).
Proof.
  intros m a bs k H Hk. rewrite <- (firstn_skipn k bs) in H.
  apply (proj1 (bytes_at_app psegsUS m a _ _)) in H. destruct H as [_ H2].
  rewrite List.length_firstn, Nat.min_l in H2 by exact Hk. exact H2.
Qed.

Lemma bstep_append_eq : forall g src len, 0 <= I.Hnd.gzw_copy g len <= zlen src ->
  I.Hnd.gzw_bstep g src len =
  gz_set_pos (SysState.s64 (gz_pos g + zlen (zfirst (I.Hnd.gzw_copy g len) src)))
    (gz_set_avail_in (gz_avail_in g + zlen (zfirst (I.Hnd.gzw_copy g len) src))
       (gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) (I.Hnd.gzw_have g) (zfirst (I.Hnd.gzw_copy g len) src)))
          (gz_set_next_in (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g) g))).
Proof.
  intros g src len HC. rewrite zfirst_len by exact HC.
  unfold I.Hnd.gzw_bstep. cbv zeta. unfold I.Hnd.gzw_g1.
  destruct (gz_avail_in g =? 0); reflexivity.
Qed.

Lemma bstep_zero : forall g src len, I.Hnd.gzw_copy g len = 0 -> gz_avail_in g <> 0 ->
  0 <= I.Hnd.gzw_have g <= zlen (buf_bytes (gz_in g)) -> -2^63 <= gz_pos g < 2^63 ->
  I.Hnd.gzw_bstep g src len = g.
Proof.
  intros g src len C0 A0 HB PS.
  unfold I.Hnd.gzw_bstep. cbv zeta. rewrite C0.
  unfold I.Hnd.gzw_g1. rewrite (proj2 (Z.eqb_neq _ _) A0). cbv beta iota.
  change (zfirst 0 src) with (@nil Z). rewrite splice_nil by exact HB.
  assert (EB : buf_set (gz_in g) (buf_bytes (gz_in g)) = gz_in g) by (destruct (gz_in g) as [[b s]|]; reflexivity).
  rewrite EB. cbn [gz_pos gz_avail_in gz_set_in]. rewrite !Z.add_0_r.
  rewrite G_in_appendU.s64_id by exact PS.
  destruct g. reflexivity.
Qed.

Section WriteBufU.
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

  Let HLAWS : I.Hnd.GZW_LAWS CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC := WriteLawsU.gzw_laws_c.
  Let HPRE : I.Hnd.gzw_inv_pre_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
               CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU :=
    WriteHandleU.gzw_inv_pre CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
      CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU.
  Let HSTORE_IN : I.Hnd.gzw_inv_store_in_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
                    CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC :=
    WriteHandleU.gzw_inv_store_in CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
      CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Let HPOST : I.Hnd.gzw_inv_post_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC :=
    WriteHandleU.gzw_inv_post CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
      CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Let HBYTES : I.Hnd.gzw_inv_bytes_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                 CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC :=
    WriteHandleU.gzw_inv_bytes CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
      CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Let HMEMCPY : I.Hnd.gzw_memcpy_pre_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU
                  CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC :=
    WriteHandleU.gzw_memcpy_pre CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
      CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Let HEXIT : I.Hnd.gzw_inv_exit_stmt CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
                CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC :=
    WriteHandleU.gzw_inv_exit CC.gzc_RHEAPU CC.gzc_rpresU CC.gzc_lbl_relU CC.gzc_bmapU CC.gzc_sched_repU
      CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U CC.gzc_rclientU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.

  Let HGET : I.Buf.gwf_cells_get_stmt := WriteBufStateU.gwf_cells_get.
  Let HLA0 : I.Buf.gwf_cells_la0_stmt := WriteBufStateU.gwf_cells_la0.
  Let HLCU : I.Buf.gwf_cells_lcu_stmt := WriteBufStateU.gwf_cells_lcu.
  Let HINADDR : I.Buf.gwf_in_addr_stmt := WriteBufStateU.gwf_in_addr.
  Let HHEAD : I.Buf.gwf_head_bounds_stmt := WriteBufStateU.gwf_head_bounds.
  Let HUPD : I.Buf.gwf_upd_bounds_stmt := WriteBufStateU.gwf_upd_bounds.

  Local Definition HCOMP := @ClosedArmsU238.comp_U rc.

  Section BufLoop.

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
      change GzWriteDSU.GZWRITE_DEPTH_U with 16704 in HLO. lia.
    Qed.

    Lemma buf_exit : forall (r : Z) (gF : gzst) (mF : mem) (stF : PState) (dF : DS) (LBLF : list block) (fcF : bv 32)
        (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word),
      INV mF stF dF LBLF fcF gF -> WH mF dF LBLF p gF -> DState.d_alloc_n dF < 2 ^ 31 ->
      evt psegsUS (Q ((r, gF), dF) stF)
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz r) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz W.GWR_21c) fcF None mF (seg_rom psegsUS)).
    Proof using HENTRY HEXIT HLAWS HPRE.
      intros until F. intros HI HW HAL.
      pose proof sp_hi as (SPL & SPR & AT0).
      pose proof (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 mF stF dF LBLF fcF gF 0 0 (wz 0) HI
                    ltac:(lia) ltac:(change GzWriteDSU.GZWRITE_DEPTH_U with 16704; lia) ltac:(lia) ltac:(lia)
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
    Proof using HENTRY HPRE.
      intros m st d LBL fc g HI HAL.
      pose proof sp_hi as (SPL & SPR & AT0).
      pose proof (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m st d LBL fc g 0 0 (wz 0) HI
                    ltac:(lia) ltac:(change GzWriteDSU.GZWRITE_DEPTH_U with 16704; lia) ltac:(lia) ltac:(lia)
                    ltac:(rewrite unsigned_lit by lia; reflexivity)) as CP.
      destruct CP as ((HR & _ & HND & _ & _ & (HSC & HSTK & HLO & HMI & _) & _) & (_ & _ & _ & _ & _ & _ & _ & _ & HA0 & _
                      & _ & HIDS)).
      unfold I.Hnd.gzw_spk in HSTK, HLO. rewrite unsigned_lit in HSTK, HLO by (clear - SPL SPR AT0; lia).
      replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) in HSTK by lia.
      split; [exact HR |]. split; [exact HMI |]. split; [exact HSTK |]. split; [lia |].
      split; [exact (sys_cells_wf _ _ _ _ HSC) |]. split; [exact HND |]. split; [exact HIDS | exact HA0].
    Qed.

    Lemma rest_la0 : forall (st : PState) (m m' : mem) (d : DS) (LBL : list block) (g : gzst) (pa ma ia oa : Z),
      CC.gzc_RHEAPU st (LB ++ LBL) m -> gz_avail_in g = 0 -> 0 <= p -> p + 248 <= 2 ^ 64 ->
      gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (CC.gzc_bmapU (DState.d_blocks d) LBL) p g pa ma ia oa ->
      gz_apart (CC.gzc_bmapU (DState.d_blocks d) LBL) g p ->
      munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' ->
      gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (CC.gzc_bmapU (DState.d_blocks d) LBL) p
        (gz_set_next_in (GpBuf 0) g) pa ma ia oa.
    Proof.
      intros st m m' d LBL g pa ma ia oa HR A0 HP0 HP1 HRST HAP MU WM.
      apply gzrest_ni0; [exact A0 |].
      apply (gzrest_munch psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m' _ p g pa ma ia oa
               GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame HRST HAP WM).
      intros a Ha NS. apply MU. cbn [outside].
      assert (AR : 0 <= a < 2 ^ 64).
      { destruct Ha as [Ha | (b2 & k2 & Ib2 & Lk2 & Ka2)]; [clear - Ha HP0 HP1; lia |].
        destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k2 HR
                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk2)))) as (K0 & K1 & K2).
        pose proof (@ATOP_hi rc) as AH. clear - K0 K1 K2 Ka2 AH. lia. }
      rewrite Mem.wa_unsigned by exact AR. unfold gz_state_w in NS. split; [clear - NS; lia | exact I].
    Qed.

    Lemma in_blk : forall (st : PState) (m : mem) (d : DS) (LBL : list block) (g : gzst) (pa ma ia oa : Z) b s k,
      CC.gzc_RHEAPU st (LB ++ LBL) m -> gz_size g <> 0 -> gz_wok g -> gz_in g = Some (b, s) ->
      CC.gzc_bmapU (DState.d_blocks d) LBL b = Some k ->
      gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (CC.gzc_bmapU (DState.d_blocks d) LBL) p g pa ma ia oa ->
      gz_apart (CC.gzc_bmapU (DState.d_blocks d) LBL) g p ->
      blk_addr k = ia /\ Z.of_nat (length s) <= blk_size k /\ Z.of_nat (length s) = 2 * gz_want g
      /\ (blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) /\ 0 < blk_addr k /\ blk_addr k + blk_size k <= ATOP
      /\ In k LBL /\ In b (gz_owned g).
    Proof.
      intros st m d LBL g pa ma ia oa b s k HR NZ W Hin Lk HRST HAP.
      assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact NZ).
      pose proof HRST as (_ & _ & _ & HBUF & _).
      destruct (HBUF BT) as (HBIN & _). unfold buf_ok in HBIN. rewrite Hin in HBIN.
      destruct HBIN as ((k2 & Lk2 & Ak2 & Sk2) & _). rewrite Lk in Lk2. injection Lk2 as <-.
      pose proof W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & WNZ). destruct (WNZ NZ) as (_ & (b' & bs & Hin' & ZL & _) & _).
      rewrite Hin in Hin'. injection Hin' as <- <-.
      assert (OWb : In b (gz_owned g)) by (unfold gz_owned, gz_blks; rewrite Hin; cbn [tl app]; right; left; reflexivity).
      assert (IkL : In k LBL) by exact (LibBlkMap.bmap_In _ _ _ _ Lk).
      pose proof (CC.gzc_rheap_posU st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror IkL))) as KP.
      destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror IkL))) as (_ & _ & KB).
      split; [exact Ak2 |]. split; [exact Sk2 |]. split; [unfold zlen in ZL; exact ZL |].
      split; [exact (HAP b k OWb Lk) |]. split; [exact KP |]. split; [exact KB |]. split; [exact IkL | exact OWb].
    Qed.

    Lemma wh_la0 : forall (st : PState) (m m' : mem) (d : DS) (LBL : list block) (g : gzst) (ia : Z),
      CC.gzc_RHEAPU st (LB ++ LBL) m ->
      WH m d LBL p g -> gz_size g <> 0 -> gz_avail_in g = 0 ->
      munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' ->
      rw_cells psegsUS m' (p + 136) [C8 (wz ia)] ->
      (forall b s k, gz_in g = Some (b, s) -> CC.gzc_bmapU (DState.d_blocks d) LBL b = Some k -> blk_addr k = ia) ->
      WH m' d LBL p (gz_set_next_in (GpBuf 0) g).
    Proof using HLA0.
      intros st m m' d LBL g ia HR HW NZ A0 MU WM C136 IA.
      destruct HW as (HM & (pa & ma & ia0 & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & HBI & Hc & LP1 & LP2 & LZ1 & LZ2 & HRG & HRST & HBF & HMD & HAP) & HHV & (HWW & HWI) & HIH).
      destruct (HWI NZ) as (b & s & k & Hin & Lk & _).
      assert (EIA : ia0 = ia).
      { pose proof HRST as (_ & _ & _ & HBUF & _).
        assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact NZ).
        destruct (HBUF BT) as (HBIN & _). unfold buf_ok in HBIN. rewrite Hin in HBIN.
        destruct HBIN as ((k' & Lk' & Ak' & _) & _).
        rewrite Lk in Lk'. injection Lk' as <-. rewrite <- (IA b s k Hin Lk). symmetry. exact Ak'. }
      subst ia0.
      pose proof (rw_cells_bound psegsUS _ _ _ Hc) as (HP0 & HP1). cbn [gz_cells cells_size csize c4 c8] in HP1.
      split; [exact HM |]. split.
      - exists pa, ma, ia, oa, nx, sx, jk, hw, ef, rs, fn, ia, no, ao, pad1, pad2, zr1, zr2.
        split; [exact HBI |]. split.
        { exact (HLA0 m m' p g pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 A0 Hc MU WM C136). }
        split; [exact LP1 |]. split; [exact LP2 |]. split; [exact LZ1 |]. split; [exact LZ2 |].
        split; [exact HRG |].
        split; [exact (rest_la0 st m m' d LBL g pa ma ia oa HR A0 HP0 HP1 HRST HAP MU WM) |].
        split; [exact HBF |]. split; [exact HMD | exact HAP].
      - split; [exact HHV |]. split; [| exact HIH].
        split.
        + split; [exact (wok_ni0 g (proj1 HWW) A0) |].
          exact (GzCompRunPf.wokx_frame g _ eq_refl eq_refl eq_refl eq_refl (proj2 HWW)).
        + intros _. exists b, s, k. split; [exact Hin |]. split; [exact Lk |].
          cbn [gz_next_in gz_set_next_in gz_ptr_val]. rewrite (IA b s k Hin Lk), Z.add_0_r. exact C136.
    Qed.

    Lemma pass_head : forall (Qm : machine_state -> Prop) (g : gzst) (n cur put : Z) (m : mem) (st : PState) (d : DS)
        (LBL : list block) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x28 x29 x30 x31 : word)
        (F : bvmap 5 word),
      INV m st d LBL fc g -> WH m d LBL p g -> gz_size g <> 0 -> DState.d_alloc_n d < 2 ^ 31 ->
      0 < n < 2 ^ 63 -> 0 <= cur < 2 ^ 64 ->
      (forall (m' : mem) (pa ma ia oa nx sx jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
         rw_cells psegsUS m p (gz_cells g pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
         gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (CC.gzc_bmapU (DState.d_blocks d) LBL) p g pa ma ia oa ->
         length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
         munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
         INV m' st d LBL fc (I.Hnd.gzw_g1 g) -> WH m' d LBL p (I.Hnd.gzw_g1 g) ->
         rw_cells psegsUS m' p (gz_cells (I.Hnd.gzw_g1 g) pa ma ia oa nx sx jk hw ef rs fn
                                 (if gz_avail_in g =? 0 then ia else ni) no ao pad1 pad2 zr1 zr2) ->
         gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (CC.gzc_bmapU (DState.d_blocks d) LBL) p (I.Hnd.gzw_g1 g)
           pa ma ia oa ->
         0 < p -> p + 248 <= ATOP -> 0 < ia -> ia + 2 * gz_want g <= 2 ^ 64 ->
         0 <= I.Hnd.gzw_have g <= gz_size g -> gz_size g < 2 ^ 31 -> ia + I.Hnd.gzw_have g < 2 ^ 64 ->
         evt psegsUS Qm (MS (mkR (wz W.GWR_104) (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz put) (wz p)
                               (wz (ia + I.Hnd.gzw_have g)) (wz cur) (wz (I.Hnd.gzw_copy g n))
                               (wz 0) x14 x15 x16 x17 (wz cur) (wz (I.Hnd.gzw_copy g n))
                               (wz n) (wz (-1)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                     F (wz AddrUS.f_memcpy) fc None m' (seg_rom psegsUS))) ->
      evt psegsUS Qm (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz put) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
                            (wz cur) x19 (wz n) (wz (-1)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                F (wz W.GWR_7c) fc None m (seg_rom psegsUS)).
    Proof using HENTRY HPRE HSTORE_IN HLAWS HGET HLA0 HINADDR HHEAD.
      intros until F. intros HI HW NZ HAL NR CR K.
      destruct (inv_cpre m st d LBL fc g HI HAL) as (HR & HMI & _).
      pose proof HW as (HM & (pa & ma & ia & oa & nx & sx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                              & zr2 & HBI & Hc & LP1 & LP2 & LZ1 & LZ2 & HRG & HRST & _ & _ & HAP) & HHV & (HWW & HWI)
                        & HIH).

      pose proof HBI as (kS & LkS & AkS & SkS).
      assert (IkS : In kS (LB ++ LBL)) by exact (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ LkS))).
      pose proof (CC.gzc_rheap_posU st (LB ++ LBL) m kS HR IkS) as KP.
      destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m kS HR IkS) as (_ & _ & KB2).
      pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
      assert (P0 : 0 < p) by (clear - KP AkS; lia).
      assert (PB : p + 248 <= ATOP) by (clear - KB2 AkS SkS; lia).

      destruct (HINADDR OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (CC.gzc_bmapU (DState.d_blocks d) LBL) p g pa ma ia oa HRST
                  (proj1 HWW) NZ) as (IA0 & IA1).
      { intros b s k _ Lk. exact (CC.gzc_rheap_posU st (LB ++ LBL) m k HR
                                    (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk)))). }

      destruct (HGET m p g pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc)
        as (_ & PB64 & CAV & CNI & CIN & CSZ & _ & _).
      pose proof (proj1 HWW) as WK. pose proof WK as (_ & W8 & W8b & _ & _ & _ & _ & _ & _ & WNZ).
      destruct (WNZ NZ) as (SZW & _ & _).
      assert (SZ : 0 <= gz_size g < 2 ^ 31) by (clear - SZW W8 W8b; lia).
      pose proof HRG as RG. unfold gz_ranges, gz_u32 in RG.
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAV & _ & _ & _).
      pose proof (rw_cells_bound psegsUS _ _ _ Hc) as (HP0 & HP1). cbn [gz_cells cells_size csize c4 c8] in HP1.

      destruct (HWI NZ) as (b & s & k & Hin & Lk & _).
      assert (IA : forall b' s' k', gz_in g = Some (b', s') -> CC.gzc_bmapU (DState.d_blocks d) LBL b' = Some k' ->
                                    blk_addr k' = ia).
      { intros b' s' k' Hin' Lk'. pose proof HRST as (_ & _ & _ & HBUF & _).
        assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact NZ).
        destruct (HBUF BT) as (HBIN & _). unfold buf_ok in HBIN. rewrite Hin' in HBIN.
        destruct HBIN as ((k2 & Lk2 & Ak2 & _) & _). rewrite Lk' in Lk2. injection Lk2 as <-. exact Ak2. }
      destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A0].
      -
        assert (EG1 : I.Hnd.gzw_g1 g = gz_set_next_in (GpBuf 0) g) by (unfold I.Hnd.gzw_g1; rewrite A0; reflexivity).
        pose proof (HHEAD g ia ia ia n WK NZ IA0 IA1 ltac:(lia) (fun H => False_ind _ (H A0))
                      (fun _ => conj eq_refl eq_refl)) as HB.
        cbv zeta in HB. destruct HB as (_ & IAR & _ & _ & HVB & _ & HVS & HVE & HCP).
        rewrite A0 in CAV.
        apply (W.wr_la0 _ p ia (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))) m F fc);
          [exact P0 | exact PB64 | lia | exact HMI | exact CAV | exact CNI | exact CIN |].
        intros m' MU WM MI' C136.
        assert (WH1 : WH m' d LBL p (I.Hnd.gzw_g1 g))
          by (rewrite EG1; exact (wh_la0 st m m' d LBL g ia HR HW NZ A0 MU WM C136 IA)).
        assert (INV1 : INV m' st d LBL fc (I.Hnd.gzw_g1 g)).
        { apply (HSTORE_IN HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m m' st d LBL fc g
                   (I.Hnd.gzw_g1 g) b s k HENTRY HI (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW) Hin Lk WM MI').
          - intros x Hx _. apply MU. cbn [outside]. split; [clear - Hx; lia | exact I].
          - rewrite EG1. reflexivity.
          - rewrite EG1. reflexivity. }
        assert (C1 : rw_cells psegsUS m' p (gz_cells (I.Hnd.gzw_g1 g) pa ma ia oa nx sx jk hw ef rs fn
                                            (if gz_avail_in g =? 0 then ia else ni) no ao pad1 pad2 zr1 zr2)).
        { rewrite EG1, A0.
          exact (HLA0 m m' p g pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 A0 Hc MU WM C136). }
        assert (R1 : gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (CC.gzc_bmapU (DState.d_blocks d) LBL) p
                       (I.Hnd.gzw_g1 g) pa ma ia oa)
          by (rewrite EG1; exact (rest_la0 st m m' d LBL g pa ma ia oa HR A0 HP0 HP1 HRST HAP MU WM)).
        assert (CSZ' : rw_cells psegsUS m' (p + 40) [C4 (Z_to_bv 64 (gz_size g))]).
        { apply (rw_cells_transport psegsUS _ m m' _ _ CSZ MU WM). cbn [disjoint_from cells_size csize].
          split; [clear; lia | exact I]. }
        assert (HV : (ia - ia) mod 2 ^ 32 = I.Hnd.gzw_have g) by exact HVE.
        assert (CP : Z.min n (gz_size g - (ia - ia) mod 2 ^ 32) = I.Hnd.gzw_copy g n) by exact HCP.
        assert (CIN' : rw_cells psegsUS m' (p + 48) [C8 (wz ia)]).
        { apply (rw_cells_transport psegsUS _ m m' _ _ CIN MU WM). cbn [disjoint_from cells_size csize].
          split; [lia | exact I]. }
        apply (W.wr_lcp _ p ia (gz_size g) ia ia n cur m' F fc);
          [exact P0 | exact PB64 | lia | lia | exact IA0 | exact HVB | exact SZ | exact HVS | lia | exact CIN' | exact CSZ' |].
        rewrite CP, HV.
        apply (K m' pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc HRST LP1 LP2 LZ1 LZ2 MU WM MI' INV1 WH1
                 C1 R1 P0 PB
                 IA0 IA1); [rewrite <- HV; lia | lia | rewrite <- HV; exact HVB].
      -
        assert (EG1 : I.Hnd.gzw_g1 g = g)
          by (unfold I.Hnd.gzw_g1; rewrite (proj2 (Z.eqb_neq _ _) A0); reflexivity).
        pose proof (HHEAD g ia (gz_ptr_val ia (gz_next_in g)) (gz_ptr_val ia (gz_next_in g) + gz_avail_in g) n WK NZ IA0 IA1
                      ltac:(lia) (fun _ => conj eq_refl eq_refl) (fun H => False_ind _ (A0 H))) as HB.
        cbv zeta in HB. destruct HB as (HAV & IAR & BSR & TR & HVB & _ & HVS & HVE & HCP).
        destruct (HAV A0) as (AVR & BS0 & BS1).
        rewrite (proj2 (Z.eqb_neq _ _) A0) in CNI.
        assert (HV : (gz_ptr_val ia (gz_next_in g) + gz_avail_in g - ia) mod 2 ^ 32 = I.Hnd.gzw_have g) by exact HVE.
        assert (CP : Z.min n (gz_size g - (gz_ptr_val ia (gz_next_in g) + gz_avail_in g - ia) mod 2 ^ 32)
                     = I.Hnd.gzw_copy g n) by exact HCP.
        assert (HV0 : 0 <= I.Hnd.gzw_have g) by (rewrite <- HV; apply Z.mod_pos_bound; lia).
        apply (W.wr_lav _ p (gz_avail_in g) (gz_ptr_val ia (gz_next_in g)) m F fc);
          [exact P0 | exact PB64 | lia | lia | lia | exact CAV | exact CNI |].
        apply (W.wr_lcp _ p ia (gz_size g) (gz_ptr_val ia (gz_next_in g) + gz_avail_in g) (gz_ptr_val ia (gz_next_in g)) n cur m F fc);
          [exact P0 | exact PB64 | lia | lia | exact IA0 | exact HVB | exact SZ | exact HVS | lia | exact CIN | exact CSZ |].
        rewrite CP, HV.
        apply (K m pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc HRST LP1 LP2 LZ1 LZ2 (munch_refl _ m)
                 (wmono_refl psegsUS m) HMI); rewrite ?EG1;
          [exact HI | exact HW | rewrite (proj2 (Z.eqb_neq _ _) A0); exact Hc | exact HRST | exact P0 | exact PB | exact IA0
          | exact IA1 | rewrite <- HV; lia | lia | rewrite <- HV; exact HVB].
    Qed.

    Lemma pass_mid : forall (Qm : machine_state -> Prop) (g : gzst) (src : list Z) (n cur put : Z) (m m' : mem)
        (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
        (pa ma ia oa nx sx jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
        (x5 x6 x7 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word),
      INV m st d LBL fc g -> WH m d LBL p g -> gz_size g <> 0 -> DState.d_alloc_n d < 2 ^ 31 ->
      rw_cells psegsUS m p (gz_cells g pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (CC.gzc_bmapU (DState.d_blocks d) LBL) p g pa ma ia oa ->
      length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
      munch [(p + 136, p + 144)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      INV m' st d LBL fc (I.Hnd.gzw_g1 g) -> WH m' d LBL p (I.Hnd.gzw_g1 g) ->
      rw_cells psegsUS m' p (gz_cells (I.Hnd.gzw_g1 g) pa ma ia oa nx sx jk hw ef rs fn
                              (if gz_avail_in g =? 0 then ia else ni) no ao pad1 pad2 zr1 zr2) ->
      gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (CC.gzc_bmapU (DState.d_blocks d) LBL) p (I.Hnd.gzw_g1 g)
        pa ma ia oa ->
      0 < p -> p + 248 <= ATOP -> 0 < ia -> ia + 2 * gz_want g <= 2 ^ 64 ->
      0 <= I.Hnd.gzw_have g <= gz_size g -> gz_size g < 2 ^ 31 -> ia + I.Hnd.gzw_have g < 2 ^ 64 ->
      0 < n <= put -> put < 2 ^ 31 -> n <= zlen src -> byte_list src -> 0 < cur -> cur + n < 2 ^ 63 ->
      bytes_at psegsUS m0 cur (zbytes (zfirst n src)) ->
      GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB sp tp cur n ->
      (forall x, cur <= x < cur + n -> ~ I.Hnd.gzw_Xe CC.gzc_bmapU d0 LBL0 p g0 x) ->
      gz_pos g + gz_skip g + n <= GZ_OFF_MAX ->
      (forall (m3 : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         wmono psegsUS m m3 -> mem_inv psegsUS m3 ->
         INV m3 st d LBL fc (I.Hnd.gzw_bstep g src n) -> WH m3 d LBL p (I.Hnd.gzw_bstep g src n) ->
         (exists q, gz_next_in (I.Hnd.gzw_bstep g src n) = GpBuf q) -> 0 <= I.Hnd.gzw_copy g n <= n ->
         gz_pos (I.Hnd.gzw_bstep g src n) + gz_skip (I.Hnd.gzw_bstep g src n) + (n - I.Hnd.gzw_copy g n) <= GZ_OFF_MAX ->
         (gz_avail_in g = 0 -> 0 < I.Hnd.gzw_copy g n) ->
         evt psegsUS Qm (MS (mkR (wz W.GWR_104) (wz (bv_unsigned sp - 64)) gp tp y5 y6 y7 (wz put) (wz p) y10 y11 y12 y13
                               y14 y15 y16 y17 (wz cur) (wz (I.Hnd.gzw_copy g n)) (wz n)
                               (wz (-1)) (wz (cur + I.Hnd.gzw_copy g n)) s7 s8 s9 s10 s11 y28 y29 y30 y31)
                     F (wz W.GWR_140) fc None m3 (seg_rom psegsUS))) ->
      evt psegsUS Qm (MS (mkR (wz W.GWR_104) (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz put) (wz p)
                            (wz (ia + I.Hnd.gzw_have g)) (wz cur) (wz (I.Hnd.gzw_copy g n))
                            (wz 0) x14 x15 x16 x17 (wz cur) (wz (I.Hnd.gzw_copy g n))
                            (wz n) (wz (-1)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
                F (wz AddrUS.f_memcpy) fc None m' (seg_rom psegsUS)).
    Proof using HENTRY HPRE HSTORE_IN HBYTES HMEMCPY HLAWS HGET HLCU HUPD.
      intros until F. intros HI HW NZ HAL Hc HRST LP1 LP2 LZ1 LZ2 MU WM MI' INV1 WH1 C1 R1 P0 PB IA0 IA1 HVR SZ HVB NP PUT
        NLS BS CR0
        CR1 HBY KEPT APART POS K.
      unfold zlen in NLS.
      destruct (inv_cpre m st d LBL fc g HI HAL) as (HR & HMI & _).
      pose proof HW as (HM & HREP & HHV & (HWW & HWI) & HIH).
      pose proof HWW as (WK & WX).
      destruct (HWI NZ) as (b & s & k & Hin & Lk & C136m).
      pose proof HREP as (pa' & ma' & ia' & oa' & nx' & sx' & jk' & hw' & ef' & rs' & fn' & ni' & no' & ao' & pad1' & pad2'
                          & zr1' & zr2' & HBI' & _ & _ & _ & _ & _ & HRG & _ & HBF' & HMD' & HAP).
      destruct (in_blk st m d LBL g pa ma ia oa b s k HR NZ WK Hin Lk HRST HAP)
        as (AK & SKS & LS & KAP & KP & KB & IkL & OWb).
      pose proof (rw_cells_bound psegsUS _ _ _ Hc) as (HP0 & HP1). cbn [gz_cells cells_size csize c4 c8] in HP1.
      pose proof HRG as RG. unfold gz_ranges in RG.
      destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PBD).
      pose proof PBD as ((SK0 & _) & _).
      pose proof WK as (_ & W8 & W8b & _ & _ & _ & _ & _ & _ & WNZ). destruct (WNZ NZ) as (SZW & _ & _).
      pose proof (@ATOP_hi rc) as AH.

      pose proof (HUPD g (I.Hnd.gzw_copy g n) n cur WK NZ PBD HHV ltac:(lia) ltac:(lia) CR0 ltac:(lia) eq_refl) as HU.
      cbv zeta in HU.
      change (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g) with (I.Hnd.gzw_g1 g) in HU.
      destruct HU as (AV1 & CPR & AVC & PS0 & PSC & CRC & AV0Q & AVQ).
      destruct (wb_copy g n WK NZ ltac:(lia)) as (_ & ECP & _).
      assert (EAV1 : gz_avail_in (I.Hnd.gzw_g1 g) = gz_avail_in g)
        by (unfold I.Hnd.gzw_g1; destruct (gz_avail_in g =? 0); reflexivity).
      assert (EPS1 : gz_pos (I.Hnd.gzw_g1 g) = gz_pos g)
        by (unfold I.Hnd.gzw_g1; destruct (gz_avail_in g =? 0); reflexivity).
      assert (ESZ1 : gz_size (I.Hnd.gzw_g1 g) = gz_size g)
        by (unfold I.Hnd.gzw_g1; destruct (gz_avail_in g =? 0); reflexivity).
      assert (NQ : exists q, gz_next_in (I.Hnd.gzw_g1 g) = GpBuf q /\ 0 <= q).
      { destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A0].
        - exists 0. unfold I.Hnd.gzw_g1. rewrite A0. cbn. split; [reflexivity | lia].
        - rewrite EAV1 in AVQ. exact (AVQ A0). }
      destruct NQ as (q & NQ1 & Q0).
      assert (HVQ : I.Hnd.gzw_have g = q + gz_avail_in (I.Hnd.gzw_g1 g))
        by (unfold I.Hnd.gzw_have; rewrite NQ1; reflexivity).

      assert (NL : Z.of_nat (length (zfirst n src)) = n).
      { apply zfirst_len. unfold zlen. lia. }
      assert (HBY1 : bytes_at psegsUS m' cur (zbytes (zfirst n src))).
      { apply (HBYTES HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m' st d LBL fc
                 (I.Hnd.gzw_g1 g) cur (zbytes (zfirst n src)) HENTRY INV1 HBY).
        - rewrite zbytes_length, NL. exact KEPT.
        - intros x Hx. rewrite zbytes_length, NL in Hx. exact (APART x Hx). }
      destruct (HMEMCPY HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m' st d LBL fc
                  (I.Hnd.gzw_g1 g) pa ma ia oa q (I.Hnd.gzw_copy g n) cur (zfirst n src) HENTRY INV1 WH1
                  ltac:(rewrite ESZ1; exact NZ) R1 NQ1 ltac:(lia) ltac:(rewrite ESZ1; lia) HBY1 ltac:(lia))
        as ((junk & JNK) & BYC & LNC & SEP & _ & DST & _).
      { intros x Hx. apply KEPT. lia. }
      { intros x Hx. apply APART. lia. }
      unfold zfirst in BYC, LNC. rewrite <- zbytes_firstn, firstn_firstn, Nat.min_l in BYC, LNC by lia.
      assert (ECC : 0 <= W.GWR_104 < 2 ^ 64) by (unfold W.GWR_104; vm_compute; split; congruence).
      assert (ECC2 : W.GWR_104 mod 2 = 0) by (unfold W.GWR_104; vm_compute; reflexivity).
      assert (RIA : 0 <= ia + I.Hnd.gzw_have g < 2 ^ 64) by (clear - IA0 HVB HVR; lia).
      assert (RCU : 0 <= cur < 2 ^ 64) by (clear - CR0 CR1 NP; lia).
      assert (RCP : 0 <= I.Hnd.gzw_copy g n < 2 ^ 64) by (clear - CPR NP PUT; lia).
      eapply evt_cut.
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_memcpy.memcpy_spec (wz W.GWR_104) (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz put) (wz p)
                 (wz (ia + I.Hnd.gzw_have g)) (wz cur) (wz (I.Hnd.gzw_copy g n)) (wz 0)
                 x14 x15 x16 x17 (wz cur) (wz (I.Hnd.gzw_copy g n)) (wz n) (wz (-1)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31
                 F fc m' (firstn (Z.to_nat (I.Hnd.gzw_copy g n)) (zbytes src)) junk).
        - rewrite (unsigned_lit _ RCU). exact BYC.
        - rewrite (unsigned_lit _ RCP). exact LNC.
        - rewrite (unsigned_lit _ RIA), (unsigned_lit _ RCP). rewrite HVQ, Z.add_assoc. exact JNK.
        - rewrite (unsigned_lit _ RCU), (unsigned_lit _ RIA), (unsigned_lit _ RCP). rewrite HVQ. clear - SEP. lia.
        - exact MI'. }
      intros ms2 (t0 & t1 & t2 & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2
                  & CB2 & BY2).
      rewrite (MState.ret_pc_even W.GWR_104 ECC ECC2).
      rewrite (unsigned_lit _ RIA), (unsigned_lit _ RCP) in MU2. rewrite (unsigned_lit _ RIA), (unsigned_lit _ RCP) in CB2.

      assert (DSB : ia + I.Hnd.gzw_have g + I.Hnd.gzw_copy g n <= ia + Z.of_nat (length s)) by lia.
      assert (DJS : forall A n0, p <= A -> A + n0 <= p + 248 ->
                      disjoint_from [(ia + I.Hnd.gzw_have g, ia + I.Hnd.gzw_have g + I.Hnd.gzw_copy g n)] A n0).
      { intros A n0 HA1 HA2. cbn [disjoint_from]. split; [| exact I]. clear - KAP AK SKS DSB HA1 HA2 HVR. lia. }
      destruct (HGET m' p (I.Hnd.gzw_g1 g) pa ma ia oa nx sx jk hw ef rs fn (if gz_avail_in g =? 0 then ia else ni) no ao
                  pad1 pad2 zr1 zr2 C1) as (_ & _ & CAV1 & CNI1 & _ & _ & CPS1 & _).
      pose proof (rw_cells_transport psegsUS _ m' m2 _ _ CAV1 MU2 WM2 (DJS (p + 144) 4 ltac:(lia) ltac:(lia))) as CAV2.
      pose proof (rw_cells_transport psegsUS _ m' m2 _ _ CPS1 MU2 WM2 (DJS (p + 16) 8 ltac:(lia) ltac:(lia))) as CPS2.
      apply (W.wr_lcu _ p (gz_avail_in (I.Hnd.gzw_g1 g)) (gz_pos (I.Hnd.gzw_g1 g)) (I.Hnd.gzw_copy g n) cur m2 F fc);
        [exact P0 | clear - HP0 HP1; lia | clear - AV1 AVC CPR; lia | clear - CPR; lia | clear - AVC; lia | exact PS0
        | clear - PSC; lia | exact CR0 | clear - CR1 CPR; lia | exact MI2 | exact CAV2 | exact CPS2 |].
      intros m3 y10 y11 y13 MU3 WM3 MI3 CAV3 CPS3.
      assert (WM13 : wmono psegsUS m m3) by exact (wmono_trans _ _ _ _ WM (wmono_trans _ _ _ _ WM2 WM3)).

      assert (AGR : forall x : word,
                 outside [(p + 144, p + 148); (p + 16, p + 24)] (bv_unsigned x) ->
                 outside [(ia + I.Hnd.gzw_have g, ia + I.Hnd.gzw_have g + I.Hnd.gzw_copy g n)] (bv_unsigned x) ->
                 outside [(p + 136, p + 144)] (bv_unsigned x) -> m3 x = m x).
      { intros x O3 O2 O1. rewrite (MU3 x O3), (MU2 x O2), (MU x O1). reflexivity. }
      destruct (wb_facts g src n HWW NZ ltac:(lia) ltac:(unfold zlen; lia) BS) as (WWB & BLB & SZB & _).
      assert (INV3 : INV m3 st d LBL fc (I.Hnd.gzw_bstep g src n)).
      { apply (HSTORE_IN HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m m3 st d LBL fc g
                 (I.Hnd.gzw_bstep g src n) b s k HENTRY HI (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ HW) Hin Lk
                 WM13 MI3).
        - intros x Hx1 Hx2. apply AGR; cbn [outside].
          + split; [clear - Hx1; lia | split; [clear - Hx1; lia | exact I]].
          + split; [clear - Hx2 AK SKS DSB HVR; lia | exact I].
          + split; [clear - Hx1; lia | exact I].
        - unfold I.Hnd.gzw_bstep, I.Hnd.gzw_g1. cbv zeta. destruct (gz_avail_in g =? 0); reflexivity.
        - exact BLB. }

      assert (CNI3 : rw_cells psegsUS m3 (p + 136)
                       [c8 (gz_ptr_val (blk_addr k) (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g))]).
      { assert (EV : (if gz_avail_in (I.Hnd.gzw_g1 g) =? 0 then (if gz_avail_in g =? 0 then ia else ni)
                      else gz_ptr_val ia (gz_next_in (I.Hnd.gzw_g1 g)))
                     = gz_ptr_val (blk_addr k) (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g)).
        { rewrite AK, EAV1. unfold I.Hnd.gzw_g1. destruct (gz_avail_in g =? 0); cbn [gz_ptr_val gz_next_in gz_set_next_in];
            [lia | reflexivity]. }
        rewrite EV in CNI1. unfold c8.
        pose proof (rw_cells_transport psegsUS _ m' m2 _ _ CNI1 MU2 WM2 (DJS (p + 136) 8 ltac:(lia) ltac:(lia))) as C2.
        apply (rw_cells_transport psegsUS _ m2 m3 _ _ C2 MU3 WM3). cbn [disjoint_from cells_size csize].
        split; [clear; lia | split; [clear; lia | exact I]]. }
      assert (EMD : gz_mode (I.Hnd.gzw_bstep g src n) = gz_mode g /\ gz_have (I.Hnd.gzw_bstep g src n) = gz_have g
                    /\ gz_next_in (I.Hnd.gzw_bstep g src n) = (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g)
                    /\ gz_in (I.Hnd.gzw_bstep g src n)
                       = buf_set (gz_in g) (splice (buf_bytes (gz_in g)) (I.Hnd.gzw_have g)
                                              (zfirst (I.Hnd.gzw_copy g n) src))).
      { unfold I.Hnd.gzw_bstep. cbv zeta. unfold I.Hnd.gzw_g1. destruct (gz_avail_in g =? 0); repeat split; reflexivity. }
      destruct EMD as (EMD1 & EMD2 & EMD3 & EMD4).
      assert (WHI3 : GzCallP.gz_whinv psegsUS m3 (CC.gzc_bmapU (DState.d_blocks d) LBL) p (I.Hnd.gzw_bstep g src n)).
      { split; [exact WWB |]. intros _. rewrite EMD4, Hin. cbn [buf_set buf_bytes].
        exists b, (splice s (I.Hnd.gzw_have g) (zfirst (I.Hnd.gzw_copy g n) src)), k.
        split; [reflexivity |]. split; [exact Lk |]. rewrite EMD3. exact CNI3. }
      assert (IH3 : gz_in_heap (CC.gzc_bmapU (DState.d_blocks d) LBL) (I.Hnd.gzw_bstep g src n) LBL)
        by (unfold gz_in_heap; rewrite BLB; exact HIH).
      assert (IbB : In b (gz_blks g))
        by (unfold gz_owned in OWb; destruct (gz_blks g) as [|b0 l0]; [contradiction | right; exact OWb]).
      assert (REP3 : gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m3 (CC.gzc_bmapU (DState.d_blocks d) LBL) p
                       (I.Hnd.gzw_bstep g src n)).
      { destruct (Z.eq_dec (I.Hnd.gzw_copy g n) 0) as [C0 | C0].
        -
          assert (A0 : gz_avail_in g <> 0).
          { intros A0. destruct (wb_copy g n WK NZ ltac:(lia)) as (_ & _ & H0). pose proof (H0 A0) as HV0.
            rewrite C0, HV0 in ECP. clear - ECP SZW W8 NP. lia. }
          rewrite (bstep_zero g src n C0 A0); [| rewrite Hin; cbn [buf_bytes]; unfold zlen; clear - HVR SZW LS; lia
                                              | rewrite <- EPS1; clear - PS0 PSC CPR; lia].
          exists pa, ma, ia, oa, nx, sx, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
          split; [exact HBI' |]. split.
          { pose proof (rw_cells_transport psegsUS _ m' m2 _ _ C1 MU2 WM2 (DJS p 248 ltac:(lia) ltac:(lia))) as C12.
            cbn [gz_cells cells_size csize c4 c8] in C12.
            pose proof (HLCU m2 m3 p (I.Hnd.gzw_g1 g) (gz_in g) (I.Hnd.gzw_copy g n) pa ma ia oa nx sx jk hw ef rs fn
                          (if gz_avail_in g =? 0 then ia else ni) no ao pad1 pad2 zr1 zr2 ltac:(lia) ltac:(lia)
                          (fun H => False_ind _ (A0 ltac:(rewrite <- EAV1; exact H))) C12 MU3 WM3 CAV3 CPS3) as C3.
            rewrite C0 in C3. unfold I.Hnd.gzw_g1 in C3. rewrite (proj2 (Z.eqb_neq _ _) A0) in C3. cbv beta iota in C3.
            cbn [gz_pos gz_avail_in gz_set_in] in C3. rewrite !Z.add_0_r in C3.
            rewrite G_in_appendU.s64_id in C3 by (rewrite <- EPS1; lia).
            assert (EG : gz_set_pos (gz_pos g) (gz_set_avail_in (gz_avail_in g) (gz_set_in (gz_in g) g)) = g)
              by (destruct g; reflexivity).
            rewrite EG in C3. exact C3. }
          split; [exact LP1 |]. split; [exact LP2 |]. split; [exact LZ1 |]. split; [exact LZ2 |].
          split; [exact HRG |].
          split.
          { apply (gzrest_munch psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m3 _ p g pa ma ia oa
                     GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame HRST HAP WM13).
            intros a Ha NS.
            assert (AR : 0 <= a < 2 ^ 64).
            { destruct Ha as [Ha | (b2 & k2 & Ib2 & Lk2 & Ka2)]; [clear - Ha HP0 HP1; lia |].
              destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k2 HR
                          (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk2)))) as (K0 & K1 & K2).
              clear - K0 K1 K2 Ka2 AH. lia. }
            unfold gz_state_w in NS.
            apply AGR; rewrite Mem.wa_unsigned by exact AR; cbn [outside].
            - split; [clear - NS; lia | split; [clear - NS; lia | exact I]].
            - split; [rewrite C0; clear; lia | exact I].
            - split; [clear - NS; lia | exact I]. }
          split; [exact HBF' |]. split; [exact HMD' | exact HAP].
        -
          rewrite (bstep_append_eq g src n ltac:(unfold zlen; lia)).
          pose proof (zfirst_len (I.Hnd.gzw_copy g n) src ltac:(unfold zlen; lia)) as ZFL.
          apply (G_in_appendU.gzrep_in_append OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GzReadFrameHU.gz_defrepC_heap_frame
                   GzReadFrameHU.gz_infrepC_heap_frame m m3 (CC.gzc_bmapU (DState.d_blocks d) LBL) p g b s k
                   (zfirst (I.Hnd.gzw_copy g n) src) (if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g)
                   (I.Hnd.gzw_have g) HREP (proj1 HIH) NZ Hin Lk).
          + intros b' k' Ib' Nb' Lk'.
            assert (Ib'B : In b' (gz_blks g))
              by (unfold gz_owned in Ib'; destruct (gz_blks g) as [|b0 l0]; [contradiction | right; exact Ib']).
            pose proof HIH as (_ & _ & HID).
            assert (NE : blk_id k' <> blk_id k) by (intros E; exact (Nb' (HID b' b k' k Ib'B IbB Lk' Lk E))).
            destruct (CC.gzc_rheap_disjU st (LB ++ LBL) m k' k HR
                        (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk'))) (in_or_app _ _ _ (or_intror IkL)) NE)
              as [D1 | D1]; [left; exact D1 | right; clear - D1 SKS; lia].
          + intros A0. destruct (AVQ ltac:(rewrite EAV1; exact A0)) as (q' & Eq' & _). exists q'.
            unfold I.Hnd.gzw_g1 in Eq'. rewrite (proj2 (Z.eqb_neq _ _) A0) in Eq'. exact Eq'.
          + reflexivity.
          + unfold I.Hnd.gzw_have, I.Hnd.gzw_g1. destruct (gz_avail_in g =? 0); reflexivity.
          + apply zfirst_nil. unfold zlen. lia.
          + rewrite ZFL. clear - ECP HVR SZW LS. lia.
          + rewrite ZFL. clear - AVC EAV1 CPR. lia.
          + rewrite ZFL, HHV. clear - POS CPR. lia.
          + apply byte_list_zfirst. exact BS.
          + intros b' k' _ Lk'.
            destruct (CC.gzc_rheap_belowU st (LB ++ LBL) m k' HR
                        (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ Lk')))) as (K0 & K1 & K2).
            clear - K0 K1 K2 AH. lia.
          + exact WM13.
          + intros a Ha N16 N136 NIN. rewrite AK, ZFL in NIN.
            apply AGR; rewrite Mem.wa_unsigned by exact Ha; cbn [outside].
            * split; [clear - N136; lia | split; [clear - N16; lia | exact I]].
            * split; [exact NIN | exact I].
            * split; [clear - N136; lia | exact I].
          + rewrite ZFL. rewrite G_in_appendU.s64_id by (rewrite <- EPS1; lia). unfold c8. rewrite <- EPS1. exact CPS3.
          + exact CNI3.
          + rewrite ZFL. unfold c4. rewrite <- EAV1. exact CAV3.
          + rewrite AK.
            assert (LZ : length (zfirst (I.Hnd.gzw_copy g n) src) = Z.to_nat (I.Hnd.gzw_copy g n))
              by (unfold zlen in ZFL; lia).
            rewrite LZ. unfold zfirst. rewrite <- zbytes_firstn.
            apply (rw_cells_transport psegsUS _ m2 m3 _ _ CB2 MU3 WM3). cbn [disjoint_from cells_size csize].
            split; [clear - KAP AK SKS DSB HVR P0 CPR; lia | split; [clear - KAP AK SKS DSB HVR P0 CPR; lia | exact I]]. }
      assert (WH3 : WH m3 d LBL p (I.Hnd.gzw_bstep g src n)).
      { split; [rewrite EMD1; exact HM |]. split; [exact REP3 |]. split; [rewrite EMD2; exact HHV |].
        split; [exact WHI3 | exact IH3]. }
      assert (NB : gz_next_in (I.Hnd.gzw_bstep g src n) = gz_next_in (I.Hnd.gzw_g1 g))
        by (unfold I.Hnd.gzw_bstep; cbv zeta; reflexivity).
      assert (PB3 : gz_pos (I.Hnd.gzw_bstep g src n) = gz_pos g + I.Hnd.gzw_copy g n
                    /\ gz_skip (I.Hnd.gzw_bstep g src n) = gz_skip g).
      { unfold I.Hnd.gzw_bstep. cbv zeta. cbn [gz_pos gz_skip gz_set_pos gz_set_avail_in gz_set_in].
        rewrite G_in_appendU.s64_id by (clear - PS0 PSC CPR; lia). rewrite EPS1. split; [reflexivity |].
        unfold I.Hnd.gzw_g1. destruct (gz_avail_in g =? 0); reflexivity. }
      apply (K m3 t0 t1 t2 y10 y11 (wz (gz_avail_in (I.Hnd.gzw_g1 g) + I.Hnd.gzw_copy g n)) y13 a4' a5' a6' a7' t3 t4 t5 t6 WM13 MI3 INV3 WH3).
      - exists q. rewrite NB. exact NQ1.
      - exact CPR.
      - destruct PB3 as (-> & ->). clear - POS CPR. lia.
      - intros A0. destruct (wb_copy g n WK NZ ltac:(lia)) as (_ & _ & H0). pose proof (H0 A0) as HV0.
        rewrite HV0 in ECP. clear - ECP SZW W8 NP. lia.
    Qed.

    Lemma buf_loop : forall (f : nat) (g : gzst) (src : list Z) (n put cur : Z) (m : mem) (st : PState) (d : DS)
        (LBL : list block) (fc : bv 32) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x28 x29 x30 x31 : word)
        (F : bvmap 5 word),
      (Z.to_nat (2 * n) + (if (I.Hnd.gzw_copy g n =? 0)%Z then 1 else 0) < f)%nat ->
      INV m st d LBL fc g -> WH m d LBL p g -> gz_size g <> 0 ->
      DState.d_alloc_n d + GzWriteDS.GZCOMP_TICKS_D < 2 ^ 31 ->
      0 < n <= put -> put < 2 ^ 31 -> n <= zlen src -> byte_list src -> 0 < cur -> cur + n < 2 ^ 63 ->
      bytes_at psegsUS m0 cur (zbytes (zfirst n src)) ->
      GzCallP.gz_str_kept CC.gzc_SYS_BU CC.gzc_sched_fpU CC.gzc_rclientU LB sp tp cur n ->
      (forall x, cur <= x < cur + n -> ~ I.Hnd.gzw_Xe CC.gzc_bmapU d0 LBL0 p g0 x) ->
      gz_pos g + gz_skip g + n <= GZ_OFF_MAX ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                      (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f g src n put) d) st Q
        (MS (mkR x1 (wz (bv_unsigned sp - 64)) gp tp x5 x6 x7 (wz put) (wz p) x10 x11 x12 x13 x14 x15 x16 x17
                 (wz cur) x19 (wz n) (wz (-1)) x22 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            F (wz W.GWR_7c) fc None m (seg_rom psegsUS)).
    Proof using HENTRY HPRE HSTORE_IN HPOST HBYTES HMEMCPY HEXIT HLAWS HGET HLA0 HLCU HINADDR HHEAD HUPD.
      induction f as [| f IH]; intros g src n put cur m st d LBL fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x28
        x29 x30 x31 F FU HI HW NZ HAL NP PUT NLS BS CR0 CR1 HBY KEPT APART POS.
      { exfalso. clear - FU. lia. }
      change GzWriteDS.GZCOMP_TICKS_D with 8 in HAL.
      pose proof sp_hi as (SPL & SPR & AT0).
      pose proof (@ATOP_hi rc) as AH.
      pose proof HW as (HM & HREP & HHV & (HWW & HWI) & HIH).
      destruct (inv_cpre m st d LBL fc g HI ltac:(clear - HAL; lia)) as (HR & HMI & _ & _ & SW & HND & HIDS & HA0).
      destruct (wb_facts g src n HWW NZ ltac:(clear - NP; lia) NLS BS) as (WWB & BLB & SZB & _).
      eapply implM_evt; [| intros ms' Hm; exact Hm].
      apply (pass_head _ g n cur put m st d LBL fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x22 x28 x29 x30 x31 F HI HW
               NZ ltac:(clear - HAL; lia) ltac:(clear - NP PUT; lia) ltac:(clear - CR0 CR1 NP; lia)).
      intros m' pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc HRST LP1 LP2 LZ1 LZ2 MU WM MI' INV1 WH1 C1
        R1 P0 PB IA0 IA1 HVR SZ HVB.
      apply (pass_mid _ g src n cur put m m' st d LBL fc pa ma ia oa nx sx jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               x5 x6 x7 x14 x15 x16 x17 x22 x28 x29 x30 x31 F HI HW NZ ltac:(clear - HAL; lia) Hc HRST LP1 LP2 LZ1 LZ2 MU WM MI'
               INV1 WH1 C1 R1 P0 PB IA0 IA1 HVR SZ HVB NP PUT NLS BS CR0 CR1 HBY KEPT APART POS).
      intros m3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 WM13 MI3 INV3 WH3 (q & NQ3) CPR POS3 CP0.
      destruct (Z.eq_dec (n - I.Hnd.gzw_copy g n) 0) as [E0 | E0].
      -
        replace (I.Hnd.gzw_copy g n) with n at 1 by lia. apply (W.wr_ldone _ n m3 F fc); [lia |].
        eapply evt_mono.
        + eapply buf_exit; [exact INV3 | exact WH3 | clear - HAL; lia].
        + intros ms' HQ. apply wbuf_done; [exact E0 | exact HQ].
      -
        apply (W.wr_lmore _ p n (I.Hnd.gzw_copy g n) m3 F fc);
          [clear - CPR E0; lia | clear - NP PUT; lia |].
        apply evt_done.
        replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) by lia.
        assert (EFC : 0 <= W.GWR_154 < 2 ^ 64) by (unfold W.GWR_154; vm_compute; split; congruence).
        assert (EFC2 : W.GWR_154 mod 2 = 0) by (unfold W.GWR_154; vm_compute; reflexivity).
        assert (DEP : 0 <= GzWriteDSU.GZCOMP_DEPTH_U /\ GzWriteDSU.GZCOMP_DEPTH_U + 64 <= GzWriteDSU.GZWRITE_DEPTH_U)
          by (vm_compute; split; congruence).
        assert (IDS : wk_ids_ok d (gz_blks (I.Hnd.gzw_bstep g src n)) 1).
        { rewrite BLB. pose proof HIH as (NDB & INB & _). destruct HIDS as (HLT & _).
          split; [exact (proj1 (NoDup_ListNoDup _) NDB) |]. split.
          - intros b Hb. destruct (INB b Hb) as (k & Lk & _). exact (bmap_key _ _ _ _ Lk).
          - split; [exact HND |]. split; [exact HLT |]. split; [exact HA0 | clear - HAL; lia]. }
        eapply (wbuf_pass_seq f g src n put d st Q _ _ E0 HWW NZ ltac:(clear - NP; lia) NLS BS SW IDS).
        { apply (HCOMP (wz W.GWR_154) (I.Hnd.gzw_spk sp) gp tp y5 y6 y7 (wz put) (wz p) (wz p) (wz 0) y12 y13 y14 y15
                   y16 y17 (wz cur) (wz (I.Hnd.gzw_copy g n)) (wz (n - I.Hnd.gzw_copy g n)) (wz (-1))
                   (wz (cur + I.Hnd.gzw_copy g n)) s7 s8 s9 s10 s11 y28 y29 y30 y31 F fc m3 st d LB LBL p (I.Hnd.gzw_bstep g src n) ZW_NO_FLUSH [] lo B).
          - apply unsigned_lit. clear - P0 PB AH. lia.
          - reflexivity.
          - change ZW_NO_FLUSH with 0. lia.
          - exact (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ WH3).
          - intros a Ha. rewrite NQ3 in Ha. discriminate Ha.
          - intros _ a Ha. rewrite NQ3 in Ha. discriminate Ha.
          - intros _. reflexivity.
          - apply (HPRE d0 LB LBL0 sp tp lo B p g0 ra sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m3 st d LBL fc (I.Hnd.gzw_bstep g src n)
                     GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D (wz W.GWR_154) INV3);
              [lia | lia | change GzWriteDS.GZCOMP_TICKS_D with 8; lia | change GzWriteDS.GZCOMP_TICKS_D with 8; lia
              | rewrite (unsigned_lit _ EFC); exact EFC2]. }
        intros r g2 ext' es d1 st1 ms1 HCM NT DR WX HQ1.
        unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in HQ1. cbv beta iota in HQ1.
        destruct HQ1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                         & m4 & LBL' & -> & CP4 & BK4 & LK4 & WHC4 & BFK4 & WHI4 & AVL4 & NI4).
        rewrite (MState.ret_pc_even W.GWR_154 EFC EFC2).
        pose proof WX as (EVX & OLD & ALC & SCH & CFG & SW1).
        destruct HCM as (WW2 & PRM & CR2 & [(RZ0 & KO) | (RM1 & _)]).
        +
          cbn [fst] in RZ0. subst r.
          assert (NT0 : GzRunS.gz_ntick es = 0%nat).
          { change (GzCompRunPf.ntz (0, g2)) with 0 in NT. clear - NT. lia. }
          assert (ALC1 : DState.d_alloc_n d1 = DState.d_alloc_n d)
            by (rewrite ALC; unfold GzRunFacts.gz_tick_end; rewrite NT0; reflexivity).
          pose proof CR2 as (SLF2 & SZ2 & _ & _ & SK2 & _ & _ & _ & _ & PS2 & _).
          cbn [snd] in SLF2, SZ2, SK2, PS2, WW2, PRM, KO.
          assert (WH4 : WH m4 d1 LBL' p g2) by exact (WHI4 WH3).
          assert (INV4 : INV m4 st1 d1 LBL' fc' g2).
          { apply (HPOST HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m3 st d LBL fc
                     (I.Hnd.gzw_bstep g src n) m4 st1 d1 LBL' fc' g2 HENTRY INV3
                     (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ WH3) CP4 BK4 LK4 OLD WHC4 SLF2).
            - intros b Hb. left. rewrite KO in PRM. exact (Permutation_in _ PRM Hb).
            - exact SCH.
            - exact CFG.
            - rewrite ALC1. lia. }
          assert (C2NZ : I.Hnd.gzw_copy g2 (n - I.Hnd.gzw_copy g n) <> 0).
          { pose proof (proj1 WW2) as WK2. pose proof WK2 as (_ & W82 & _ & _ & _ & _ & _ & _ & _ & WNZ2).
            assert (NZ2 : gz_size g2 <> 0) by (rewrite SZ2, SZB; exact NZ).
            destruct (WNZ2 NZ2) as (SZW2 & _ & _).
            destruct (wb_copy g2 (n - I.Hnd.gzw_copy g n) WK2 NZ2 ltac:(clear - CPR; lia)) as (_ & EC2 & HA2).
            rewrite (HA2 (DR eq_refl)) in EC2. rewrite EC2. clear - SZW2 W82 E0 CPR. lia. }
          apply wbk_ok; [lia |].
          eapply implM_evt; [| intros ms' Hm; exact Hm].
          apply (W.wr_lrok _ 0 m4 F' fc'); [lia | lia |].
          replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) by lia.
          apply evt_done.
          apply (IH g2 (zskip (I.Hnd.gzw_copy g n) src) (n - I.Hnd.gzw_copy g n) put (cur + I.Hnd.gzw_copy g n) m4 st1
                   d1 LBL' fc').
          * rewrite (proj2 (Z.eqb_neq _ 0) C2NZ).
            destruct (Z.eqb_spec (I.Hnd.gzw_copy g n) 0) as [Ec | Ec]; clear - FU Ec CPR NP; lia.
          * exact INV4.
          * exact WH4.
          * rewrite SZ2, SZB. exact NZ.
          * rewrite ALC1. change GzWriteDS.GZCOMP_TICKS_D with 8. clear - HAL. lia.
          * clear - CPR E0 PUT NP. lia.
          * exact PUT.
          * rewrite zlen_zskip by (clear - CPR NLS; lia). clear - NLS. lia.
          * apply byte_list_zskip. exact BS.
          * clear - CR0 CPR. lia.
          * clear - CR1 CPR. lia.
          * assert (NL : Z.of_nat (length (zfirst n src)) = n) by (apply zfirst_len; lia).
            pose proof (bytes_skip m0 cur (zbytes (zfirst n src)) (Z.to_nat (I.Hnd.gzw_copy g n)) HBY
                          ltac:(rewrite zbytes_length; lia)) as HBS.
            rewrite Z2Nat.id, zbytes_skipn in HBS by lia.
            unfold zfirst, zskip in *. rewrite skipn_firstn_comm in HBS.
            rewrite Z2Nat.inj_sub by lia. exact HBS.
          * intros x Hx. apply KEPT. lia.
          * intros x Hx. apply APART. lia.
          * rewrite PS2, SK2. exact POS3.
        +
          cbn [fst] in RM1. subst r.
          assert (NT1 : (GzRunS.gz_ntick es <= 1)%nat).
          { change (GzCompRunPf.ntz (-1, g2)) with 1 in NT. clear - NT. lia. }
          assert (ALC2 : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + 1).
          { rewrite ALC. unfold GzRunFacts.gz_tick_end.
            rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - HAL HA0 NT1; lia).
            clear - NT1. lia. }
          pose proof CR2 as (SLF2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
          cbn [snd] in SLF2, WW2, PRM.
          assert (WH4 : WH m4 d1 LBL' p g2) by exact (WHI4 WH3).
          assert (INV4 : INV m4 st1 d1 LBL' fc' g2).
          { apply (HPOST HLAWS m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 sv0 sv1 sv2 sv3 sv4 sv5 s6 m1 m3 st d LBL fc
                     (I.Hnd.gzw_bstep g src n) m4 st1 d1 LBL' fc' g2 HENTRY INV3
                     (GzWriteS.gz_whandle_whandle_c _ _ _ _ _ _ _ _ _ WH3) CP4 BK4 LK4 OLD WHC4 SLF2).
            - intros b Hb. pose proof (Permutation_in _ PRM Hb) as Hk.
              exact (GzZrC5d.kept_fresh es (DState.d_alloc_n d) (gz_blks (I.Hnd.gzw_bstep g src n)) b HA0
                       ltac:(clear - HAL NT1; lia) EVX Hk).
            - exact SCH.
            - exact CFG.
            - clear - ALC2. lia. }
          pose proof WH4 as (_ & (pa4 & ma4 & ia4 & oa4 & nx4 & sx4 & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & pad14
                                  & pad24 & zr14 & zr24 & _ & Hc4 & _) & _).
          destruct (HGET m4 p g2 pa4 ma4 ia4 oa4 nx4 sx4 jk4 hw4 ef4 rs4 fn4 ni4 no4 ao4 pad14 pad24 zr14 zr24 Hc4)
            as (_ & PB64' & _ & _ & _ & _ & _ & CAG4).
          pose proof (proj1 WW2) as WK2. pose proof WK2 as (_ & _ & _ & _ & _ & AG2 & _).
          eapply implM_evt; [| intros ms' HQ; apply wbk_fail; exact HQ].
          apply (W.wr_lrerr _ p put (n - I.Hnd.gzw_copy g n) (gz_again g2) m4 F' fc');
            [exact (wz p) | exact P0 | exact PB64' | clear - CPR NP PUT; lia | clear - PUT; lia | clear - AG2; lia | exact CAG4 |].
          intros y10' y11'.
          replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) by lia.
          eapply buf_exit; [exact INV4 | exact WH4 | clear - ALC2 HAL; lia].
    Qed.
  End BufLoop.

  Theorem gz_write_bufU : @WriteSpecU.wr_buf_stmt rc.
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g buf len src lo B
      m1 st1 d1 LBL1 g1 fc1 j x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F1 HW PTR LOW HLT.
    destruct HW as (CP & _ & _ & _ & _ & _ & _ & WH1 & SZ1 & AL1 & LEN & BUF & BL & LS & BS & _ & BS0 & KEPT & _
                    & APART & POS & (mp & ENT & INV1)).
    destruct CP as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & A0 & AT & _)).
    pose proof WH1 as (_ & _ & HV1 & _).
    change GzWriteDS.GZWRITE_TICKS_D with 24 in AT.
    change GzWriteDS.GZ_RUN_TICKS_D with 8 in AL1.
    unfold WriteSpecU.wr_buf_z.
    change WriteSpecU.GWR_7c with W.GWR_7c.
    eapply (buf_loop m st d LB LBL ra sp tp fc lo B mp p g s0 s1 s2 s3 s4 s5 gp s6 s7 s8 s9 s10 s11 ENT).
    - destruct (I.Hnd.gzw_copy g1 len =? 0)%Z; lia.
    - exact INV1.
    - exact WH1.
    - exact SZ1.
    - change GzWriteDS.GZCOMP_TICKS_D with 8. clear - AL1 AT. lia.
    - clear - LEN. lia.
    - clear - LEN. lia.
    - unfold zlen. exact LS.
    - exact BS.
    - exact BUF.
    - exact BL.
    - unfold zfirst. rewrite <- zbytes_firstn.
      rewrite <- (firstn_skipn (Z.to_nat len) (zbytes src)) in BS0.
      exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) BS0)).
    - exact KEPT.
    - intros x Hx. exact (APART x Hx).
    - rewrite HV1 in POS. clear - POS. lia.
  Qed.
End WriteBufU.
