(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateHead GzHeader ZApiMisc
  InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzReadRun GzReadRunPf
  GzReadFuelSPf GzReadDecTurn StrError GzErrorS GzErrorRun GzRunFacts GzRunS GzReadLfrS GzReadUiPf GzReadCarPf GzPathS
  GzReadCarS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzOpenS GzDcL0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcLU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation IR := ((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)%type.

 
 
Lemma runLd_full : forall {A} (n : A -> Z) j (m : ZHooksS.gzhooks ZHooksS.zgS -> SMG A) own R gh,
  GzRunFacts.gz_runLd n j ZHooksD.G0 m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a t s e l es, m HK gh = Prog.MRet (a, ZHooksS.mkGS t (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) s e l)
    /\ l = rev es ++ ZHooksS.gs_log gh /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) own [] es
    /\ t = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es /\ Z.of_nat (GzRunS.gz_ntick es) <= n a
    /\ SysState.sys_wf s /\ R a (GzRunS.gz_kept own es).
Proof.
  intros A n j m own R gh H W.
  destruct (H gh W) as (a & gh' & es & E & L & S & C & EV & T & N & _ & _ & W' & R0).
  destruct gh' as [t sch cfg s e l].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_tick ZHooksS.gs_log] in S, C, W', T, L. subst sch cfg.
  exists a, t, s, e, l, es. repeat (split; [eassumption|]). exact R0.
Qed.

 
Lemma tick_mono : forall t es n, 0 <= t -> t + n < 2^32 -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
  t <= GzRunFacts.gz_tick_end t es <= t + n.
Proof.
  intros t es n T0 TN N. unfold GzRunFacts.gz_tick_end.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia.
Qed.

Lemma n_hm_le1 : forall st x, GzReadRunPf.n_hm st x <= 1.
Proof.
  intros st x. unfold GzReadRunPf.n_hm. destruct (InflateState.is_window_blk st); [lia|].
  destruct (InflateState.is_window_blk (fst (fst x))); [lia|]. destruct (_ =? _); lia.
Qed.

 
Lemma lf_pure : forall {A} (x : SMG A), (exists a, forall gh, x gh = Prog.MRet (a, gh)) -> GzReadLfrS.lf x.
Proof.
  intros A x (a0 & P) gh a gh' E l. rewrite P in E. injection E as <- <-. rewrite P. reflexivity.
Qed.

Lemma lf_ext : forall {A} (x y : SMG A), (forall gh, x gh = y gh) -> GzReadLfrS.lf y -> GzReadLfrS.lf x.
Proof. intros A x y EQ H gh a gh' E l. rewrite EQ in E |- *. exact (H _ _ _ E l). Qed.

 
Lemma lf_dafter : forall f had acc g1 (a : IR), GzReadLfrS.lf (GzDcL0.dafter HK f had acc g1 a).
Proof.
  intros f had acc g1 [[st' zr] hd']. unfold GzDcL0.dafter. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [ apply GzReadLfrS.lf_ret
          | apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf | intros; apply GzReadLfrS.lf_ret]
          | apply (GzReadLfrS.decomp_loop_lf StrError.strerror_m (@GzErrorS.gz_error_h) GzReadLfrS.error_h_lf) ].
Qed.

 
Lemma krun_of : forall tgt (x : SMG (Z * list Z * gzst)) t sch cfg s e r t2 s2 e2 l2,
  GzReadLfrS.lf x ->
  x (ZHooksS.mkGS t sch cfg s e []) = Prog.MRet (r, ZHooksS.mkGS t2 sch cfg s2 e2 l2) ->
  exists a2, forall l, ZIface.sbind x (fun r => GzDcL0.dtail tgt r) (ZHooksS.mkGS t sch cfg s e l)
                       = Prog.MRet (a2, ZHooksS.mkGS t2 sch cfg s2 e2 (l2 ++ l)).
Proof.
  intros tgt x t sch cfg s e r t2 s2 e2 l2 LF E. destruct (GzDcL0.dtail_pure tgt r) as (a & PA). exists a. intros l.
  assert (E' : x (ZHooksS.mkGS t sch cfg s e l) = Prog.MRet (r, ZHooksS.mkGS t2 sch cfg s2 e2 (l2 ++ l)))
    by exact (LF _ _ _ E l).
  rewrite (GzReadFuelSPf.sbind_ret _ _ _ _ _ E'). exact (PA _).
Qed.

 
Definition sckept (gh gh' : ZHooksS.zgS) : Prop :=
  ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
  /\ ZHooksS.gs_tick gh <= ZHooksS.gs_tick gh'.

Lemma ex_err_plain : forall g2 code s (r : Z) (acc' : list Z) gh,
  GzReadRun.gz_msgok g2 -> GzPathS.gz_path_ok g2 -> (length s <= 40)%nat -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  0 <= ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh + 2 < 2^32 ->
  exists g3 gh', ZIface.sbind (GzErrorS.gz_error_h HK g2 code (Some s)) (fun g3 => ZIface.sret (r, acc', g3)) gh
                 = Prog.MRet ((r, acc', g3), gh') /\ sckept gh gh'.
Proof.
  intros g2 code s r acc' gh MO PA L40 W T0 T2.
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g2 code (Some s) (gz_blks g2) MO (Permutation_refl _)
              (fun s' E => match E with eq_refl => GzReadRunPf.req_ok_msg g2 s PA L40 end) gh W)
    as (g3 & gh3 & es & E3 & _ & S3 & C3 & _ & T3 & N3 & _).
  cbv beta in E3. exists g3, gh3. split; [rewrite (GzReadFuelSPf.sbind_ret _ _ gh _ _ E3); reflexivity|].
  split; [exact S3|]. split; [exact C3|]. rewrite T3. pose proof (tick_mono (ZHooksS.gs_tick gh) es 1 T0 ltac:(lia) N3). lia.
Qed.

Lemma ex_loop_plain : forall fuel had ret acc g gh,
  GzReadRunPf.dinv g -> Z.of_nat (length acc) <= had -> had < 2^32 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  0 <= ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh + 2 < 2^32 ->
  exists r gh', GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) HK fuel had ret acc g gh
                = Prog.MRet (r, gh') /\ sckept gh gh'.
Proof.
  intros fuel had ret acc g gh D HA HH W T0 T2.
  destruct (GzReadRunPf.decomp_loop_run GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 fuel had ret acc g (gz_blks g) D
              (Permutation_refl _) HA HH gh W) as (r & gh' & es & E & _ & S & C & _ & T & N & _).
  cbv beta in E. exists r, gh'. split; [exact E|]. split; [exact S|]. split; [exact C|].
  assert (N2 : Z.of_nat (GzRunS.gz_ntick es) <= 2).
  { unfold GzReadRunPf.n_dl in N. pose proof (GzReadRunPf.nowin_range g). pose proof (GzReadRunPf.nowin_range (snd r)).
    pose proof (GzReadRunPf.msgbit_range g r). lia. }
  rewrite T. pose proof (tick_mono (ZHooksS.gs_tick gh) es 2 T0 T2 N2). lia.
Qed.

 
Lemma dg2_msgok : forall acc g1 a, GzReadRun.gz_msgok g1 -> GzReadRun.gz_msgok (GzDcL0.dg2 acc g1 a).
Proof. intros acc g1 a H. unfold GzDcL0.dg2. destruct (_ <? _); exact H. Qed.
Lemma dg2_path : forall acc g1 a, GzPathS.gz_path_ok g1 -> GzPathS.gz_path_ok (GzDcL0.dg2 acc g1 a).
Proof. intros acc g1 a H. unfold GzDcL0.dg2. destruct (_ <? _); exact H. Qed.



Lemma ex_dafter : forall f had acc g1 (a : IR) gh,
  GzReadRun.gz_msgok g1 -> GzPathS.gz_path_ok g1 -> had < 2^32 -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  0 <= ZHooksS.gs_tick gh -> ZHooksS.gs_tick gh + 2 < 2^32 ->
  (GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT -> GzDcL0.drc a <> ZIface.Z_MEM_ERROR ->
   GzDcL0.drc a <> ZIface.Z_DATA_ERROR -> GzDcL0.drc a <> ZIface.Z_STREAM_END ->
   had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 ->
   GzReadRunPf.dinv (GzDcL0.dg2 acc g1 a) /\ Z.of_nat (length (GzDcL0.dacc acc a)) <= had) ->
  exists r gh', GzDcL0.dafter HK f had acc g1 a gh = Prog.MRet (r, gh') /\ sckept gh gh'.
Proof.
  intros f had acc g1 a gh MO PA HH W T0 T2 NX.
  pose proof (dg2_msgok acc g1 a MO) as MO2. pose proof (dg2_path acc g1 a PA) as PA2.
  assert (PURE : forall r : Z * list Z * gzst, exists r' gh', ZIface.sret (St := ZHooksS.zgS) r gh = Prog.MRet (r', gh')
                                                         /\ sckept gh gh').
  { intros r. exists r, gh. split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]. }
  destruct (Z.eq_dec (GzDcL0.drc a) ZIface.Z_STREAM_ERROR) as [E|N1].
  { rewrite (GzDcL0.dafter_corrupt _ f had acc g1 a (or_introl E)).
    destruct (ex_err_plain _ ZIface.Z_STREAM_ERROR GzReadM.msg_inflate_corrupt (GzDcL0.drc a) (GzDcL0.dacc acc a) gh
                MO2 PA2 ltac:(vm_compute; lia) W T0 T2) as (g3 & gh' & EE & SK).
    eexists; eexists; exact (conj EE SK). }
  destruct (Z.eq_dec (GzDcL0.drc a) ZIface.Z_NEED_DICT) as [E|N2].
  { rewrite (GzDcL0.dafter_corrupt _ f had acc g1 a (or_intror E)).
    destruct (ex_err_plain _ ZIface.Z_STREAM_ERROR GzReadM.msg_inflate_corrupt (GzDcL0.drc a) (GzDcL0.dacc acc a) gh
                MO2 PA2 ltac:(vm_compute; lia) W T0 T2) as (g3 & gh' & EE & SK).
    eexists; eexists; exact (conj EE SK). }
  destruct (Z.eq_dec (GzDcL0.drc a) ZIface.Z_MEM_ERROR) as [E|N3].
  { rewrite (GzDcL0.dafter_oom _ f had acc g1 a E).
    destruct (ex_err_plain _ ZIface.Z_MEM_ERROR GzReadM.msg_oom (GzDcL0.drc a) (GzDcL0.dacc acc a) gh
                MO2 PA2 ltac:(vm_compute; lia) W T0 T2) as (g3 & gh' & EE & SK).
    eexists; eexists; exact (conj EE SK). }
  destruct (Z.eq_dec (GzDcL0.drc a) ZIface.Z_DATA_ERROR) as [E|N4].
  { destruct (Z.eq_dec (gz_junk (GzDcL0.dg2 acc g1 a)) 1) as [J|J].
    - rewrite (GzDcL0.dafter_junk _ f had acc g1 a E J). apply PURE.
    - rewrite (GzDcL0.dafter_data _ f had acc g1 a E J).
      set (zm := ZIface.zs_msg (ZIface.zr_strm (snd (fst a)))).
      set (s := if zm =? ZIface.MSG_NULL then GzReadM.msg_data_error else ZApiMisc.zmsg zm).
      assert (L40 : (length s <= 40)%nat)
        by (unfold s; destruct (zm =? ZIface.MSG_NULL); [vm_compute; lia| apply GzReadRunPf.zmsg_short]).
      destruct (ex_err_plain _ ZIface.Z_DATA_ERROR s (GzDcL0.drc a) (GzDcL0.dacc acc a) gh MO2 PA2 L40 W T0 T2)
        as (g3 & gh' & EE & SK).
      eexists; eexists; exact (conj EE SK). }
  rewrite (GzDcL0.dafter_other _ f had acc g1 a N1 N2 N3 N4).
  destruct ((had - Z.of_nat (length (GzDcL0.dacc acc a)) =? 0) || (GzDcL0.drc a =? ZIface.Z_STREAM_END)) eqn:EX.
  - apply PURE.
  - apply orb_false_iff in EX. destruct EX as [E1 E2]. apply Z.eqb_neq in E1. apply Z.eqb_neq in E2.
    destruct (NX N1 N2 N3 N4 E2 E1) as (D2 & HA2).
    exact (ex_loop_plain f had _ _ _ gh D2 HA2 HH W T0 T2).
Qed.

 
Lemma dinv_rhinv : forall g, GzReadRunPf.dinv g -> GzReadM.gz_rhinv g.
Proof. intros g ((RH & _) & _ & _). exact RH. Qed.
Lemma dinv_msgok : forall g, GzReadRunPf.dinv g -> GzReadRun.gz_msgok g.
Proof. intros g ((_ & MO) & _ & _). exact MO. Qed.
Lemma dinv_strm : forall g, GzReadRunPf.dinv g -> exists z st, gz_strm g = GzInf z st.
Proof.
  intros g D. pose proof D as (_ & S0 & _).
  destruct (GzReadM.gz_rhinv_bufs g (dinv_rhinv g D) ltac:(lia)) as (_ & _ & H). exact H.
Qed.
Lemma dinv_avail_lt : forall g, GzReadRunPf.dinv g -> 0 <= gz_avail_in g < 2^31.
Proof.
  intros g D. pose proof (GzReadFuelSPf.dinv_avail g D) as A.
  pose proof (GzReadM.gz_rhinv_want g (dinv_rhinv g D)) as (_ & S). lia.
Qed.
Lemma dinv_again : forall g, GzReadRunPf.dinv g -> 0 <= gz_again g < 2^31.
Proof.
  intros g D. pose proof (dinv_rhinv g D) as (_ & _ & _ & _ & _ & _ & _ & _ & AG & _). destruct AG as [E|E]; rewrite E; lia.
Qed.

 
Lemma dinv_dg2c : forall g1 z st (a : IR) gh gh' (left : Z),
  GzReadRunPf.dinv g1 -> gz_strm g1 = GzInf z st -> gz_avail_in g1 <> 0 -> 0 <= left < 2^32 ->
  InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z HK) st (ZIface.mkZCall (GzReadM.gz_in_bytes g1) left z)
    ZIface.Z_NO_FLUSH GzHeader.gz_header_zero gh = Prog.MRet (a, gh') ->
  GzReadRunPf.dinv (GzDcL0.dg2c g1 a).
Proof.
  intros g1 z st [[st' zr] hd'] gh gh' left D1 ES A1 LR E.
  pose proof D1 as ((RH1 & MO1) & SZ1 & ((WB1 & IB1) & WQ1 & UI1)).
  pose proof (GzReadFuelSPf.dinv_avail g1 D1) as AV.
  pose proof RH1 as (_ & _ & _ & _ & _ & _ & R7 & _).
  destruct (R7 ltac:(lia)) as (q0 & EQ & Q0 & QA).
  destruct (GzReadFuelSPf.turn_zc g1 z st left D1 ES A1 LR) as (ZC & LEN' & LEN & C4 & UIst).
  destruct (WB1 z st ES) as (WBst & ZRz).
  pose proof (WQ1 z st ES) as WQst.
  pose proof (GzReadCarPf.gz_inflate_hm_car_zc _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as C4'.
  destruct (GzReadCarPf.gz_inflate_hm_wb_zc _ _ _ _ _ _ _ _ _ _ _ WBst LEN' ZC E) as (_ & WB').
  pose proof (GzReadCarPf.gz_inflate_hm_zrng _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as ZR'.
  pose proof (GzReadRunPf.gz_inflate_hm_wq _ _ _ _ _ _ _ _ _ _ _ WQst E) as WQ'.
  destruct (GzReadUiPf.gz_inflate_hm_ui _ _ _ _ _ _ _ _ _ _ _ C4 UIst LEN' ZC E) as (UI' & K0).
  pose proof (GzReadCarPf.hm_res _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E) as RES.
  destruct RES as (_ & _ & _ & _ & _ & (Km & Kp) & _).
  assert (KZ : 0 <= ZIface.zr_consumed zr <= gz_avail_in g1) by (rewrite LEN in Kp; lia).
  unfold GzDcL0.dg2c. cbn [fst snd]. rewrite EQ.
  assert (RHc := GzReadRunPf.rhinv_infl g1 z st (ZIface.zr_strm zr) st' q0 (ZIface.zr_consumed zr) RH1 ES C4' EQ Q0 QA KZ).
  split; [exact (conj RHc MO1)|]. split; [exact SZ1|].
  unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui.
  split; [split; [|exact IB1] | split].
  - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact (conj WB' ZR').
  - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact WQ'.
  - intros z0 st0 E0. cbn in E0. injection E0 as <- <-. exact UI'.
Qed.

 
Lemma fin_rest : forall TB (f : nat) had ret acc g gh0 rc0 g1 gh1,
  GzDcLU.FINB TB (S f) had ret acc g gh0 ->
  (if gz_avail_in g =? 0 then GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) HK g
   else ZIface.sret (0, g)) gh0 = Prog.MRet ((rc0, g1), gh1) ->
  forall r ghF, GzDcL0.drest HK f had ret acc (rc0, g1) gh1 = Prog.MRet (r, ghF) -> ZHooksS.gs_tick ghF <= TB.
Proof.
  intros TB f had ret acc g gh0 rc0 g1 gh1 FB E1 r ghF E. apply (FB r ghF).
  rewrite GzDcL0.dloop_S. rewrite (GzReadFuelSPf.sbind_ret _ _ gh0 _ _ E1). exact E.
Qed.



Lemma loopok_entry : forall (f : nat) g d0 had,
  GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> gz_how g = GZIP ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d0)) ->
  (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d0)) (gz_fd g) <> None ->
   SysState.s_size (DslZlibS.zt_sys (DState.d_t d0)) <= GzReadM.GZ_RD_FILE_MAX) ->
  0 < had < 2^21 -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
  0 <= DState.d_alloc_n d0 -> DState.d_alloc_n d0 + 4 < 2^31 ->
  GzDcLU.LOOPOKc (DState.d_alloc_n d0 + 2) f g d0 had ZIface.Z_OK [].
Proof.
  intros f g d0 had RH MO RW HG W F2 HB HF A0 A4.
  destruct (GzReadDecTurn.dl_entry g (ZHooksS.gs0 d0) had RH MO RW HG W F2 ltac:(lia)) as (D & _ & HA & HH & _ & DM).
  split; [| split; [lia| split; [lia| split; [| unfold gz_s32; split; vm_compute; easy]]]].
  - unfold GzDcLU.LOOP5. split; [pose proof (inj_le _ _ HF); lia|]. split; [exact D|]. split; [exact W|].
    split; [cbn [length Z.of_nat]; lia| lia].
  - intros r ghF EF.
    destruct (GzReadRunPf.decomp_loop_runL GzReadUiPf.gz_inflate_hm_ui ZHooksD.G0 f had g D ltac:(lia) ltac:(lia)
                (ZHooksS.gs0 d0) W) as (r' & gh' & es & E & _ & _ & _ & _ & T & N & _).
    cbv beta in E. rewrite E in EF. injection EF as <- <-. rewrite T. cbn [ZHooksS.gs0 ZHooksS.gs_tick].
    pose proof (tick_mono (DState.d_alloc_n d0) es 2 A0 ltac:(lia) N). lia.
Qed.

Section DModelU.
  Variable tgt : GzReadM.gz_target.
   
  Variable ZT : Z.
  Hypothesis HZT : 0 <= ZT <= 2.
   
  Hypothesis INFL_RC : forall garb st zc hd gh x gh',
    GzReadCarS.car4 st -> InflateInvCall.UI st -> InflateInvCall.zcall_ok zc ->
    ZIface.zlength (ZIface.zc_input zc) + 4 < 2 ^ 32 ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS garb)) st zc ZIface.Z_NO_FLUSH hd gh
      = Prog.MRet (x, gh') ->
    In (ZIface.zr_rc (snd (fst x))) [0; 1; 2; -2; -3; -4; -5].

   
  Lemma iok_of : forall TB (f : nat) had ret acc g gh0 rc0 g1 ghI l1,
    GzReadRunPf.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh0) -> Z.of_nat (length acc) < had -> had < 2^31 ->
    GzReadFuelSPf.dm g gh0 had acc < Z.of_nat (S f) ->
    (if gz_avail_in g =? 0 then GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) HK g
     else ZIface.sret (0, g)) gh0 = Prog.MRet ((rc0, g1), GzRunFacts.gs_app ghI l1) ->
    rc0 <> -1 -> gz_avail_in g1 <> 0 -> GzReadRunPf.dinv g1 -> SysState.sys_wf (ZHooksS.gs_sys ghI) ->
    0 <= ZHooksS.gs_tick ghI <= TB -> TB + 2 < 2^31 ->
    (forall r ghF, GzDcL0.drest HK f had ret acc (rc0, g1) (GzRunFacts.gs_app ghI l1) = Prog.MRet (r, ghF) ->
       ZHooksS.gs_tick ghF <= TB) ->
    GzDcLU.IOK tgt f (GzDcLU.LOOPOKc TB f) ZT had ret acc g1 ghI.
  Proof using HZT INFL_RC.
    intros TB f had ret acc g gh0 rc0 g1 ghI l1 D W HAs HH DM E1 RC A1 D1 WI TI TBB FIN.
    assert (HA : Z.of_nat (length acc) <= had) by lia.
    destruct (dinv_strm g1 D1) as (z & ist & HS).
    pose proof (GzReadFuelSPf.dinv_fuel_wbits g1 z ist D1 HS) as WB.
    set (zc := ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z).
    destruct (runLd_full _ _ _ _ _ ghI (GzReadRunPf.gz_runLd_hm ZHooksD.G0 ist zc ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
                                         (gz_blks g1) WB) WI)
      as (a & tkA & syA & eA & lA & esA & EA & _ & _ & TA & NA & WA & _).
    cbv beta in EA.
    assert (TKA : ZHooksS.gs_tick ghI <= tkA <= ZHooksS.gs_tick ghI + 1).
    { rewrite TA. apply tick_mono; [lia | lia | pose proof (n_hm_le1 ist a); lia]. }
    pose proof (GzReadLfrS.hm_lf ZHooksD.G0 ist zc ZIface.Z_NO_FLUSH GzHeader.gz_header_zero _ _ _ EA l1) as E2.
    destruct (GzReadFuelSPf.turn_zc g1 z ist (had - Z.of_nat (length acc)) D1 HS A1 ltac:(lia))
      as (ZC & LEN' & LEN & C4 & UI).
    assert (OL : Z.of_nat (length (GzDcL0.dacc acc a)) <= had).
    { destruct a as [[st' zr] hd'].
      pose proof (GzReadCarPf.gz_inflate_hm_olen _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC EA) as OL.
      unfold GzDcL0.dacc. cbn [fst snd]. rewrite length_app, Nat2Z.inj_add. lia. }
    pose proof (INFL_RC ZHooksD.G0 ist zc GzHeader.gz_header_zero ghI a _ C4 UI ZC
                  ltac:(unfold zc; cbn [ZIface.zc_input]; rewrite LEN; pose proof (dinv_avail_lt g1 D1); lia) EA) as RCS.
    assert (RSN : gz_s32 (GzDcL0.drc a)) by (unfold gz_s32, GzDcL0.drc; cbn [In] in RCS; lia).
    assert (K0 : 0 <= ZIface.zr_consumed (snd (fst a))).
    { destruct a as [[st' zr] hd'].
      destruct (GzReadUiPf.gz_inflate_hm_ui _ _ _ _ _ _ _ _ _ _ _ C4 UI LEN' ZC EA) as (_ & K0). exact K0. }
    pose proof (dinv_rhinv g1 D1) as RH1.
     
    assert (NX : GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
                 GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR ->
                 GzDcL0.drc a <> ZIface.Z_STREAM_END -> had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 ->
                 GzReadRunPf.dinv (GzDcL0.dg2 acc g1 a) /\ Z.of_nat (length (GzDcL0.dacc acc a)) <= had).
    { intros N1 N2 N3 N4 N5 RM. clear OL RCS. destruct a as [[st' zr] hd'].
      unfold GzDcL0.drc, GzDcL0.dacc in N1, N2, N3, N4, N5, RM. cbn [fst snd] in N1, N2, N3, N4, N5, RM.
      destruct (GzReadDecTurn.dl_turn ZHooksD.G0 g gh0 had acc rc0 g1 _ z ist st' zr hd' _ D W HA ltac:(lia) E1 RC A1 HS
                  E2 N1 N2 N3 N4 N5 RM) as (_ & D2 & HA2 & _).
      unfold GzDcL0.dg2, GzDcL0.dacc. cbn [fst snd]. exact (conj D2 HA2). }
     
    set (ghA0 := ZHooksS.mkGS tkA (ZHooksS.gs_sched32 ghI) (ZHooksS.gs_cfg ghI) syA eA []).
    destruct (ex_dafter f had acc g1 a ghA0 (dinv_msgok g1 D1) (GzReadM.gz_rhinv_path g1 RH1) ltac:(lia) WA
                ltac:(unfold ghA0; cbn [ZHooksS.gs_tick]; lia) ltac:(unfold ghA0; cbn [ZHooksS.gs_tick]; lia) NX)
      as (r0 & ghZ & EZ & SZ & CZ & TZ).
     
    assert (DR : forall x ghF, GzDcL0.dafter HK f had acc g1 a (GzRunFacts.gs_app ghA0 (lA ++ l1)) = Prog.MRet (x, ghF) ->
                   GzDcL0.drest HK f had ret acc (rc0, g1) (GzRunFacts.gs_app ghI l1) = Prog.MRet (x, ghF)).
    { intros x ghF EX. rewrite (GzDcL0.drest_infl _ f had ret acc rc0 g1 z ist RC A1 HS).
      rewrite (GzReadFuelSPf.sbind_ret _ _ _ _ _ E2). exact EX. }
    pose proof (lf_dafter f had acc g1 a _ _ _ EZ (lA ++ l1)) as EZL.
    pose proof (FIN _ _ (DR _ _ EZL)) as FZ.
    assert (TZB : ZHooksS.gs_tick ghZ <= TB) by exact FZ.
    unfold ghA0 in TZ. cbn [ZHooksS.gs_tick] in TZ.
    destruct ghZ as [tk2 sch2 cfg2 sy2 e2 l2]. unfold ghA0 in SZ, CZ.
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick] in SZ, CZ, TZ, TZB. subst sch2 cfg2.
    destruct (krun_of tgt _ _ _ _ _ _ _ _ _ _ _ (lf_dafter f had acc g1 a) EZ) as (a2' & KRUN).
    exists z, ist, a, tkA, syA, eA, lA, a2', tk2, sy2, e2, l2.
    split; [exact HS|]. split; [exact EA|]. split; [exact KRUN|].
    split; [exact (dinv_dg2c g1 z ist a ghI _ (had - Z.of_nat (length acc)) D1 HS A1 ltac:(lia) EA)|].
    split; [exact K0|].
    split; [exact RCS|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold GzOpenS.GZERROR_TICKS; lia|].
    split; [exact HAs|].
    intros d1 Ean Esc Ecf Esy Eer N1 N2 N3 N4 RM N5.
    split; [| split; [lia| split; [exact TBB| split; [| exact RSN]]]].
    - apply (GzDcLU.next_loopok f g gh0 had acc rc0 g1 _ z ist a _ d1 D W HA HH DM E1 RC A1 HS E2 N1 N2 N3 N4 N5 RM).
      rewrite Esy. reflexivity.
    -  
      intros r ghF EF.
      assert (G1 : ZHooksS.gs0 d1 = ghA0) by (unfold ZHooksS.gs0, ghA0; rewrite Ean, Esc, Ecf, Esy, Eer; reflexivity).
      rewrite G1 in EF.
      pose proof (GzReadLfrS.decomp_loop_lf StrError.strerror_m (@GzErrorS.gz_error_h) GzReadLfrS.error_h_lf
                    ZHooksD.G0 f had (GzDcL0.drc a) (GzDcL0.dacc acc a) (GzDcL0.dg2 acc g1 a) _ _ _ EF (lA ++ l1)) as EFL.
      assert (EDA : GzDcL0.dafter HK f had acc g1 a (GzRunFacts.gs_app ghA0 (lA ++ l1))
                    = Prog.MRet (r, GzRunFacts.gs_app ghF (lA ++ l1))).
      { rewrite (GzDcL0.dafter_other _ f had acc g1 a N1 N2 N3 N4).
        rewrite (proj2 (Z.eqb_neq _ _) RM), (proj2 (Z.eqb_neq _ _) N5). exact EFL. }
      pose proof (FIN _ _ (DR _ _ EDA)) as FF. exact FF.
  Qed.

   
  Theorem modelt : GzDcLU.MODELT tgt ZT.
  Proof using HZT INFL_RC.
    intros TB f had ret acc g d ((DM & D & W & HA & HH) & T0 & TBB & FB & RS).
    destruct (gz_avail_in g =? 0) eqn:E.
    -  
      destruct (runLd_full _ _ _ _ _ (ZHooksS.gs0 d) (GzReadRunPf.refill_run ZHooksD.G0 g (gz_blks g) D (Permutation_refl _)) W)
        as ([rc g1] & tk & sy1 & e1 & l1 & es & E1 & L1 & EV1 & T1 & N1 & W1 & RR).
      pose proof E1 as E1'. cbv beta in E1, E1'. rewrite E in E1'.
      pose proof RR as (D1 & P1 & _).
      pose proof (GzDcLU.avail_rc _ _ _ _ _ _ E1') as RC.
      assert (N1' : Z.of_nat (GzRunS.gz_ntick es) <= 1)
        by (unfold GzReadRunPf.n_rc in N1; cbn [fst] in N1; destruct (rc =? -1); lia).
      cbn [ZHooksS.gs0 ZHooksS.gs_tick] in T1.
      assert (TK : DState.d_alloc_n d <= tk <= DState.d_alloc_n d + 1)
        by (rewrite T1; apply tick_mono; [lia | lia | exact N1']).
      set (ghI := ZHooksS.mkGS tk (ZHooksS.gs_sched32 (ZHooksS.gs0 d)) (ZHooksS.gs_cfg (ZHooksS.gs0 d)) sy1 e1 []).
      pose proof (dinv_rhinv g1 D1) as RH1.
      pose proof (fin_rest TB f had ret acc g (ZHooksS.gs0 d) rc g1 _ FB E1) as FIN.
       
      assert (KR : exists x gh', GzDcL0.drest HK f had ret acc (rc, g1) ghI = Prog.MRet (x, gh') /\ sckept ghI gh'
                   /\ GzReadLfrS.lf (GzDcL0.drest HK f had ret acc (rc, g1))).
      { assert (TI0 : 0 <= ZHooksS.gs_tick ghI) by (unfold ghI; cbn [ZHooksS.gs_tick]; lia).
        assert (TI2 : ZHooksS.gs_tick ghI + 2 < 2^32) by (unfold ghI; cbn [ZHooksS.gs_tick]; lia).
        destruct RC as [-> | ->].
        - rewrite GzDcL0.drest_fail. exists (gz_err g1, acc, g1), ghI.
          split; [reflexivity|]. split; [split; [reflexivity| split; [reflexivity| lia]]| apply GzReadLfrS.lf_ret].
        - destruct (Z.eq_dec (gz_avail_in g1) 0) as [A0|A0].
          + rewrite (GzDcL0.drest_eof _ f had ret acc 0 g1 ltac:(lia) A0).
            destruct (gz_again g1 =? 0).
            * destruct (ex_err_plain g1 ZIface.Z_BUF_ERROR GzReadM.msg_unexpected_eof ret acc ghI (dinv_msgok g1 D1)
                          (GzReadM.gz_rhinv_path g1 RH1) ltac:(vm_compute; lia) W1 TI0 TI2) as (g3 & gh' & EP & SK).
              exists (ret, acc, g3), gh'. split; [exact EP|]. split; [exact SK|].
              apply GzReadLfrS.lf_bind; [apply GzReadLfrS.error_h_lf| intros; apply GzReadLfrS.lf_ret].
            * exists (ret, acc, g1), ghI. split; [reflexivity|]. split; [split; [reflexivity| split; [reflexivity| lia]]|].
              apply GzReadLfrS.lf_bind; [apply GzReadLfrS.lf_ret| intros; apply GzReadLfrS.lf_ret].
          +  
            assert (EQ : forall gh, GzDcL0.drest HK f had ret acc (0, g1) gh
                                    = GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) HK (S f) had ret
                                        acc g1 gh).
            { intros gh. rewrite GzDcL0.dloop_S. rewrite (proj2 (Z.eqb_neq _ _) A0). reflexivity. }
            destruct (ex_loop_plain (S f) had ret acc g1 ghI D1 ltac:(lia) ltac:(lia) W1 TI0 TI2) as (x & gh' & EP & SK).
            exists x, gh'. split; [rewrite EQ; exact EP|]. split; [exact SK|].
            apply (lf_ext _ _ EQ).
            exact (GzReadLfrS.decomp_loop_lf StrError.strerror_m (@GzErrorS.gz_error_h) GzReadLfrS.error_h_lf
                     ZHooksD.G0 (S f) had ret acc g1). }
      destruct KR as (x0 & ghZ & EZ & (SZ & CZ & TZ) & LF).
       
      pose proof (FIN _ _ (LF _ _ _ EZ l1)) as FZ. cbn [GzRunFacts.gs_app ZHooksS.gs_with ZHooksS.gs_tick] in FZ.
      unfold ghI in TZ. cbn [ZHooksS.gs_tick] in TZ.
      assert (TKB : tk <= TB) by lia.
      destruct ghZ as [tk2 sch2 cfg2 sy2 e2 l2]. unfold ghI in SZ, CZ.
      cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in SZ, CZ. subst sch2 cfg2.
      destruct (krun_of tgt _ _ _ _ _ _ _ _ _ _ _ LF EZ) as (a2' & KRUN).
      exists rc, g1, tk, sy1, e1, l1, a2', tk2, sy2, e2, l2.
      split; [exact E1'|]. split; [exact KRUN|]. split; [exact RC|]. split; [exact RS|].
      split; [|split; [|split]].
      + intros R0 A0. subst rc. split; [pose proof (dinv_avail_lt g1 D1); lia|].
        apply (iok_of TB f had ret acc g (ZHooksS.gs0 d) 0 g1 ghI l1 D W HA HH DM E1 ltac:(lia) A0 D1 W1).
        * unfold ghI. cbn [ZHooksS.gs_tick]. lia.
        * exact TBB.
        * exact FIN.
      + intros _ _. exact (dinv_again g1 D1).
      + cbn [ZHooksS.gs0 ZHooksS.gs_tick]. unfold GzReadP.GZAVAIL_TICKS_S, GzOpenS.GZERROR_TICKS. lia.
      + split; [unfold GzOpenS.GZERROR_TICKS; lia|].
        exists es. split; [exact L1|]. split; [exact EV1|].
        split; [unfold GzReadP.GZAVAIL_TICKS_S; exact N1'|]. split; [exact P1|]. split; [exact T1| exact W1].
    -  
      apply Z.eqb_neq in E.
      split; [pose proof (dinv_avail_lt g D); lia|].
      assert (E1 : (if gz_avail_in g =? 0 then GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) HK g
                    else ZIface.sret (0, g)) (ZHooksS.gs0 d) = Prog.MRet ((0, g), ZHooksS.gs0 d))
        by (rewrite (proj2 (Z.eqb_neq _ _) E); reflexivity).
      apply (iok_of TB f had ret acc g (ZHooksS.gs0 d) 0 g (ZHooksS.gs0 d) [] D W HA HH DM E1 ltac:(lia) E D W).
      + cbn [ZHooksS.gs0 ZHooksS.gs_tick]. lia.
      + exact TBB.
      + exact (fin_rest TB f had ret acc g (ZHooksS.gs0 d) 0 g (ZHooksS.gs0 d) FB E1).
  Qed.
End DModelU.
