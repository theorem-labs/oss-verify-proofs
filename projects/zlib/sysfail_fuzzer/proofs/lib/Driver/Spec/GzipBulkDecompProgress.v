(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuelSPf GzReadM GzReadFuel GzReadRun GzReadTurnPf
  GzReadCP0 ZHooksS DslZlibS SysState StrError GzipReadTurnProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzRunFacts GzRunS GzipReadTicks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzReadTurnGzipP.
Import ListNotations. Local Open Scope Z_scope.
Local Notation strerr:=StrError.strerror_m. Local Notation HK0:=(ZHooksS.hooksS ZHooksD.G0).
Definition advanced (bytes:list Z) h:=
  let g:=gz_set_have 0 h in GzReadM.gz_set_xfer (gz_have g) (gz_next g) (SysState.s64 (gz_pos g+Z.of_nat (length bytes))) (gz_skip g) g.
Lemma next {ptr} fuel f lenl g (d d1:DState.dstate ptr DslZlibS.zt DslZlibS.zobj) rr bytes g1 gh' :
  GzipReadTurnProgress.state (S fuel) lenl g d -> 0<lenl<=GzReadM.GZ_RD_LEN_MAX ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=GZIP ->
  GzReadFuel.rd_decomp strerr f HK0 g GzReadM.GzToUser lenl (ZHooksS.gs0 d)=Prog.MRet ((rr,bytes,g1),gh') ->
  GzReadRun.gz_rhinvE (gz_set_have 0 g1) -> GzReadRun.gz_rdW g1 -> SysState.sys_wf (ZHooksS.gs_sys gh') ->
  ZHooksS.gs_sys (ZHooksS.gs0 d1)=ZHooksS.gs_sys gh' -> rr=0 -> Z.of_nat (length bytes)<lenl ->
  GzipReadTurnProgress.state fuel (lenl-Z.of_nat (length bytes)) (advanced bytes g1) d1.
Proof.
  intros [HFJ HRP] HLL E14 HV0 live HG EM RHE1 RW1 EWF GS HRR0 HLT.
  pose proof HFJ as [[HRH HMSG] [HRDW [W0 _]]].
  assert (HEOF:~(gz_eof g<>0 /\ gz_avail_in g=0)) by tauto.
  rewrite Nat2Z.inj_succ in HRP. unfold GzipReadTurnProgress.state, advanced.
  pose proof HFJ as (_ & _ & _ & HCP0 & QB).
  assert (DI : GzReadTurnPf.RP.dinv g) by exact (GzReadTurnPf.dinv_entry g HRH HMSG HRDW HG).
  pose proof (GzReadFuelSPf.qm_nonneg g (ZHooksS.gs0 d) HRH) as Q0.
  set (N1 := S (Z.to_nat (GzReadFuelSPf.dm g (ZHooksS.gs0 d) lenl []))).
  assert (DM0 : GzReadFuelSPf.dm g (ZHooksS.gs0 d) lenl [] < Z.of_nat N1).
  { unfold N1, GzReadFuelSPf.dm. cbn [length Z.of_nat]. clear - Q0 HLL. lia. }
  assert (N1F : (N1 <= GzReadM.GZ_RD_FUEL)%nat).
  { apply (proj2 (Nat2Z.inj_le N1 GzReadM.GZ_RD_FUEL)). pose proof GzReadFuelSPf.GZ_RD_FUEL_Z as G1.
    clear - G1 QB Q0 HLL. unfold N1, GzReadFuelSPf.dm in *. cbn [length Z.of_nat] in *.
    unfold GzReadFuelSPf.QMAX, GzReadM.GZ_RD_FILE_MAX, GzReadM.GZ_RD_BUF_MAX, GzReadM.GZ_RD_LEN_MAX in *. lia. }
  assert (HN32 : 0 < lenl < 2^32) by (clear - HLL; unfold GzReadM.GZ_RD_LEN_MAX in HLL; lia).
  unfold GzReadFuel.rd_decomp in EM. cbv beta in EM.
  rewrite (GzReadFuelSPf.dm_stable ZHooksD.G0 N1 f g (ZHooksS.gs0 d) GzReadM.GzToUser lenl DI W0
             ltac:(clear - HN32; lia) DM0 (Nat.le_trans _ _ _ N1F E14)) in EM.
  destruct (GzReadFuelSPf.duser_exit ZHooksD.G0 N1 g (ZHooksS.gs0 d) lenl ((rr, bytes), g1) gh' DI W0 HN32 DM0 EM)
    as (DQ & DF & DL & DH & DX).
  cbn [fst snd] in DQ, DF, DL, DH, DX.
  assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun Y => GzReadCP0.copy_not_gzip (eq_sym Y))).
  pose proof (GzReadCP0.gz_decomp_cp0 strerr HK0 N1 g GzReadM.GzToUser lenl (ZHooksS.gs0 d) ((rr, bytes), g1) gh'
                NC EM) as NC1.
  cbn [snd] in NC1.
  assert (J1 : GzReadFuelSPf.fj (gz_set_have 0 g1) gh').
  { split; [exact RHE1|]. split; [exact RW1|]. split; [exact EWF|].
    split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | clear - DQ QB; unfold GzReadFuelSPf.qm in *; cbn; lia]. }

  set (gx := GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
               (SysState.s64 (gz_pos (gz_set_have 0 g1) + Z.of_nat (length bytes))) (gz_skip (gz_set_have 0 g1))
               (gz_set_have 0 g1)).
  assert (JX : GzReadFuelSPf.fj gx gh') by exact (GzReadFuelSPf.xfer_pos_fj _ gh' _ J1).
  split.
  * destruct JX as (X1 & X2 & X3 & X4 & X5). split; [exact X1|]. split; [exact X2|].
    split; [rewrite GS; exact X3|]. split; [exact X4|]. unfold GzReadFuelSPf.qm in *. rewrite GS. exact X5.
  * assert (RE : GzReadFuelSPf.rphi (lenl - Z.of_nat (length bytes)) gx (ZHooksS.gs0 d1)
                 = 4 * (lenl - Z.of_nat (length bytes)) + GzReadFuelSPf.fm g1 gh' + 3 * 1
                   + 3 * GzReadFuelSPf.ez g1).
    { unfold GzReadFuelSPf.rphi, GzReadFuelSPf.fm, GzReadFuelSPf.qm. rewrite GS. reflexivity. }
    rewrite RE.
    assert (HZ : GzReadFuelSPf.hz g = 1) by (unfold GzReadFuelSPf.hz; rewrite HV0; reflexivity).
    assert (EZ : GzReadFuelSPf.ez g = 1).
    { unfold GzReadFuelSPf.ez. destruct (gz_avail_in g =? 0) eqn:A0; [|reflexivity].
      destruct (gz_eof g =? 0) eqn:E0; [reflexivity|]. exfalso. apply HEOF.
      split; [apply Z.eqb_neq; exact E0 | apply Z.eqb_eq; exact A0]. }
    assert (FWg : GzReadFuelSPf.fw g = if GzReadFuelSPf.fresh g then 0 else 2)
      by (unfold GzReadFuelSPf.fw; rewrite HG; reflexivity).
    assert (EZ1 : 0 <= GzReadFuelSPf.ez g1 <= 1)
      by (unfold GzReadFuelSPf.ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
    pose proof HRP as MR. unfold GzReadFuelSPf.rphi in MR. rewrite HZ, EZ in MR.
    pose proof (GzReadFuelSPf.fw_range g1) as FR1.
    destruct bytes as [|bb bs].
    2:{ cbn [length] in DH |- *. unfold GzReadFuelSPf.fm in *. rewrite FWg in MR.
        clear - MR DQ DH EZ1 FR1. destruct (GzReadFuelSPf.fresh g); lia. }
    cbn [length Z.of_nat] in DH |- *.
    destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)) eqn:EG1.
    { assert (EZ0 : GzReadFuelSPf.ez g1 = 0) by (unfold GzReadFuelSPf.ez; rewrite EG1; reflexivity).
      rewrite EZ0. unfold GzReadFuelSPf.fm in *. rewrite FWg in MR.
      clear - MR DQ FR1. destruct (GzReadFuelSPf.fresh g); lia. }
    assert (EV : gz_eof g1 = 0 \/ 0 < gz_avail_in g1).
    { pose proof RHE1 as ((_ & _ & _ & _ & _ & AV & _) & _). cbn in AV.
      apply andb_false_iff in EG1 as [Y|Y]; [right; apply Z.eqb_neq in Y; clear - Y AV; lia | left].
      apply negb_false_iff, Z.eqb_eq in Y. exact Y. }
    destruct (DX ltac:(rewrite HRR0; discriminate) eq_refl EV) as (LK & FQ).
    assert (FW1 : GzReadFuelSPf.fw g1 = 1) by (unfold GzReadFuelSPf.fw; rewrite LK; reflexivity).
    assert (EZ1' : GzReadFuelSPf.ez g1 = 1) by (unfold GzReadFuelSPf.ez; rewrite EG1; reflexivity).
    rewrite EZ1'. unfold GzReadFuelSPf.fm in *. rewrite FW1. rewrite FWg in MR.
    destruct (GzReadFuelSPf.fresh g) eqn:FR; [specialize (FQ eq_refl)|]; clear - MR DQ FQ; lia.
Qed.

Definition observed {ptr} f n (d:DState.dstate ptr DslZlibS.zt DslZlibS.zobj) g (v:Z*list Z*gzst)
  (dx:DState.dstate ptr DslZlibS.zt DslZlibS.zobj) :=
  exists gh es,
    GzReadFuel.rd_decomp strerr f HK0 g GzReadM.GzToUser n (ZHooksS.gs0 d)=Prog.MRet (v,gh) /\
    ZHooksS.gs_sys (ZHooksS.gs0 dx)=ZHooksS.gs_sys gh /\ ZHooksS.gs_errno (ZHooksS.gs0 dx)=ZHooksS.gs_errno gh /\
    DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es) /\ Z.of_nat (GzRunS.gz_ntick es)<=2 /\
    GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es /\
    GzReadRun.rrelUW g v (GzRunS.gz_kept (gz_blks g) es) /\ SysState.sys_wf (ZHooksS.gs_sys gh) /\
    gz_skip (snd v)=gz_skip g /\ gz_pos (snd v)=gz_pos g /\
    gh=GzRunFacts.gs_app (ZHooksS.gs0 dx) (ZHooksS.gs_log gh).
Lemma observe {ptr S} (alloc:Z->Monad.M S (option ptr)) (free:ptr->Monad.M S unit) f n d g :
  0<n<=32768 -> GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g -> gz_how g=GZIP ->
  SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d)) -> 0<=DState.d_alloc_n d -> DState.d_alloc_n d+2<2^31 ->
  ZcLift.mleaves (observed f n d g) (ZHooksS.zliftS alloc free ZHooksD.G0
    (fun hk=>GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)) d.
Proof.
  intros width inv work how sys low room.
  destruct (GzReadRunPd.gz_decomp_user_runW g f n ltac:(lia) ltac:(lia) inv work how (ZHooksS.gs0 d) sys)
    as ([[code bytes] h] & gh & es & execution & log & sched & cfg & events & tick & cost & req & peak & wf & rel).
  eapply ZcLift.mleaves_mono;[eapply GzLiftSeqP.gzl_lift_leaves;exact execution|].
  intros r dx (-> & schedule & config & counter & system & errno). exists gh,es;split;[exact execution|].
  split;[exact system|]. split;[exact errno|]. split.
  - rewrite counter,tick. change (ZLiftFacts.ticks (GzRunS.gz_ntick es) (DState.d_alloc_n d)=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)). apply ZLiftFacts.ticks_eq;lia.
  - split;[exact cost|]. split;[exact events|]. split;[exact rel|]. split;[exact wf|].
    split;[exact (GzReadFuelSPf.gz_decomp_skip ZHooksD.G0 f g GzReadM.GzToUser n (ZHooksS.gs0 d) (code,bytes,h) gh execution)|].
    split;[exact (GzReadTurnGzipP.gzd_decomp_pos ZHooksD.G0 f g GzReadM.GzToUser n (ZHooksS.gs0 d) (code,bytes,h) gh execution)|].
    apply GzipReadTicks.restored;[reflexivity|exact counter|now rewrite sched|now rewrite cfg|exact system|exact errno].
Qed.
