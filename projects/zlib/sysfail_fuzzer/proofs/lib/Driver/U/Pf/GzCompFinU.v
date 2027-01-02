(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS StrErrorStmtSU GzOpenSU ArmStmtSU GzRheapGapU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzCompModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDirU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDeflCallSU LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRclientNotLblS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz GzHeader Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWritePf GzRunS GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDeflU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzCompDeflAU.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module GOU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzOpenSU.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SEU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StrErrorStmtSU.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_compWalkSU.
Module CD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompDirU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.
Module SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.

Module DF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompDeflU.
Module DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzCompDeflAU.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
Module FinMX.

 
Lemma comp_x_fin1S : forall (g : GS.gzst) (ext : list Z) (s : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 -> GS.gz_avail_in g = 0 ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext
    WM.ZW_FINISH s
  = WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
      (GS.gz_set_finish 0 g) ext WM.ZW_FINISH s.
Proof.
  intros g ext s SZ DR FN A0.
  unfold WM.gz_comp_x. cbn [GS.gz_size GS.gz_set_finish].
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  rewrite DR. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  replace (GS.gz_finish g =? 0) with false by (symmetry; apply Z.eqb_neq; exact FN).
  rewrite A0. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  reflexivity.
Qed.

 
Lemma comp_x_tail : forall (g : GS.gzst) (ext : list Z) (flush : Z) (s : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush s
  = WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush s.
Proof.
  intros g ext flush s SZ DR FN.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  rewrite DR, FN. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  reflexivity.
Qed.



Lemma comp_x_finN : forall (g : GS.gzst) (ext : list Z) (flush : Z) (s : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 ->
  (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_FINISH) = false ->
  WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g ext flush s
  = ZIface.sbind
      (WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
         (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)) [] WM.ZW_FINISH)
      (fun rf => let '(r1, g1, _) := rf in
                 if r1 =? -1 then ZIface.sret (-1, GS.gz_set_avail_in (GS.gz_avail_in g) g1, ext)
                 else WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                        StrError.strerror_m (GS.gz_set_avail_in (GS.gz_avail_in g) g1) ext flush) s.
Proof.
  intros g ext flush s SZ DR FN NS.
  unfold WM.gz_comp_x.
  destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  rewrite DR. cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  replace (GS.gz_finish g =? 0) with false by (symmetry; apply Z.eqb_neq; exact FN).
  cbn -[WM.wr_direct WM.gz_comp_tail WM.dloop ZH.hooksS GzErrorS.gz_error_h WM.werr].
  try unfold WM.ZW_FINISH in *. rewrite NS. reflexivity.
Qed.

End FinMX.

 
Module FinMZ.

Lemma comp_z_fin1S : forall (g : GS.gzst) (ext : list Z) (d : DS) (st : PState)
    (Q : (Z * GS.gzst * list Z) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 -> GS.gz_avail_in g = 0 ->
  implM psegsUS (GW.gz_comp_z (GS.gz_set_finish 0 g) ext WM.ZW_FINISH d) st Q ms ->
  implM psegsUS (GW.gz_comp_z g ext WM.ZW_FINISH d) st Q ms.
Proof.
  intros g ext d st Q ms SZ DR FN A0 H.
  unfold GW.gz_comp_z in *. rewrite ZK.zliftS_gs0 in *. cbv beta in *.
  rewrite (FinMX.comp_x_fin1S g ext (ZH.gs0 d) SZ DR FN A0). exact H.
Qed.

End FinMZ.

 
Module FinMN.

 
Lemma wr_out_tick : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') -> ZH.gs_tick gh' = ZH.gs_tick gh.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as _ _ <-. reflexivity.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E. revert E.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. cbv beta iota. intros E. revert E.
      destruct (r <? 0); intros E.
      * injection E as _ _ <-. reflexivity.
      * exact (IH _ _ _ _ _ E).
    + rewrite (wr_out_done f g gh GE) in E. injection E as _ _ <-. reflexivity.
Qed.

Lemma dloop_tick : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) r (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet (r, gh') -> ZH.gs_tick gh' = ZH.gs_tick gh.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh r gh' E.
  - cbn in E. injection E as _ <-. reflexivity.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      pose proof (wr_out_tick _ _ _ _ _ _ W) as TW.
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E. destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made].
        cbv beta iota. intros E. revert E.
        destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <-; exact TW|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <-; exact TW|].
        rewrite (IH _ _ _ _ _ _ _ E). exact TW.
      * cbv iota in E. injection E as _ <-. exact TW.
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made]. cbv beta iota. intros E. revert E.
      destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <-; reflexivity|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <-; reflexivity|].
      exact (IH _ _ _ _ _ _ _ E).
Qed.

 
Lemma fin_g2 : forall g, GS.gz_finish (comp_g2 g) = GS.gz_finish g.
Proof. intros g. unfold comp_g2. destruct (GS.gz_avail_out g =? 0); reflexivity. Qed.

Lemma wr_out_fin : forall (f : nat) (g : GS.gzst) (gh : ZH.zgS) (ok : bool) (g' : GS.gzst) (gh' : ZH.zgS),
  WM.wr_out (ZH.hooksS ZHooksD.G0) f g gh = Prog.MRet ((ok, g'), gh') -> GS.gz_finish g' = GS.gz_finish g.
Proof.
  induction f as [|f IH]; intros g gh ok g' gh' E.
  - cbn in E. injection E as _ <- _. reflexivity.
  - destruct (Z_lt_le_dec (wnx g) (wno g)) as [LT|GE].
    + rewrite (wr_out_step f g gh LT) in E. cbv zeta in E. revert E.
      destruct (SysState.sys_write _ _ _ _ _ _) as [[r e1] s1]. cbv beta iota. intros E. revert E.
      destruct (r <? 0); intros E.
      * injection E as _ <- _. reflexivity.
      * exact (IH _ _ _ _ _ E).
    + rewrite (wr_out_done f g gh GE) in E. injection E as _ <- _. reflexivity.
Qed.

Lemma defl_step_fin : forall (g : GS.gzst) (ext : list Z) (fl : Z) (g' : GS.gzst) (e' : list Z) (rc mk : Z),
  WM.defl_step g ext fl = (g', e', rc, mk) -> GS.gz_finish g' = GS.gz_finish g.
Proof.
  intros g ext fl g' e' rc mk E. unfold WM.defl_step, WM.in_adv in E. revert E.
  destruct (GS.gz_strm g) as [|z ds|z s0]; cbv beta iota.
  - intros E. injection E as <- _ _ _. reflexivity.
  - destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateGz.deflate_gm _ _ _ _) as [ds' zr].
    cbv beta iota zeta. intros E. injection E as <- _ _ _. reflexivity.
  - intros E. injection E as <- _ _ _. reflexivity.
Qed.

Lemma dloop_fin : forall (f : nat) (g : GS.gzst) (ext : list Z) (fl rt : Z) (gh : ZH.zgS) (co : WM.cout)
    (g' : GS.gzst) (e' : list Z) (gh' : ZH.zgS),
  WM.dloop (ZH.hooksS ZHooksD.G0) f g ext fl rt gh = Prog.MRet ((co, g', e'), gh') -> GS.gz_finish g' = GS.gz_finish g.
Proof.
  induction f as [|f IH]; intros g ext fl rt gh co g' e' gh' E.
  - cbn in E. injection E as _ <- _ _. reflexivity.
  - destruct (dl_need g fl rt) eqn:N.
    + destruct (wr_out_mret (S (Z.to_nat (wno g - wnx g))) g gh) as (ok & g1 & gh1 & W & _).
      pose proof (wr_out_fin _ _ _ _ _ _ W) as KW.
      rewrite (dloop_wr f g ext fl rt gh ok g1 gh1 N W) in E. revert E.
      destruct ok; intros E.
      * unfold dl_defl in E. revert E.
        destruct (WM.defl_step (comp_g2 g1) ext fl) as [[[g3 e3] rc] made] eqn:DS. cbv beta iota. intros E.
        assert (K3 : GS.gz_finish g3 = GS.gz_finish g)
          by (rewrite (defl_step_fin _ _ _ _ _ _ _ DS), fin_g2; exact KW).
        revert E. destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
        revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
        rewrite (IH _ _ _ _ _ _ _ _ _ E). exact K3.
      * cbv iota in E. injection E as _ <- _ _. exact KW.
    + rewrite (dloop_nowr f g ext fl rt gh N) in E. unfold dl_defl in E. revert E.
      destruct (WM.defl_step (comp_g2 g) ext fl) as [[[g3 e3] rc] made] eqn:DS. cbv beta iota. intros E.
      assert (K3 : GS.gz_finish g3 = GS.gz_finish g) by (rewrite (defl_step_fin _ _ _ _ _ _ _ DS), fin_g2; reflexivity).
      revert E. destruct (rc =? WM.ZW_STREAM_ERROR); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
      revert E. destruct (made =? 0); intros E; cbv iota in E; [injection E as _ <- _ _; exact K3|].
      rewrite (IH _ _ _ _ _ _ _ _ _ E). exact K3.
Qed.

Lemma comp_g0_fin : forall g, GS.gz_finish (comp_g0 g) = GS.gz_finish g.
Proof.
  intros g. unfold comp_g0, WM.reset_strm. destruct (GS.gz_reset g =? 0); [reflexivity|].
  destruct (GS.gz_strm g) as [|z ds|z s]; [reflexivity| |reflexivity].
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateReset14_m ds (ZIface.mkZCall [] 0 z)) as [ds' zr].
  reflexivity.
Qed.

 
Lemma err_ret_m1 : forall (g1 : GS.gzst) (err : Z) (msg : option (list Z)) (ef : list Z) (gh : ZH.zgS) (r : Z)
    (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
  ZIface.sbind (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err msg) (fun g2 => ZIface.sret (-1, g2, ef)) gh
  = Prog.MRet ((r, G, e), gh') -> r = -1.
Proof.
  intros g1 err msg ef gh r G e gh' E. unfold ZIface.sbind in E.
  apply gzc_mbind_ret_inv in E. destruct E as ([a gh2] & _ & E). cbn [fst snd] in E.
  unfold ZIface.sret in E. injection E as <- _ _ _. reflexivity.
Qed.



Lemma nest_ok : forall (g : GS.gzst) (d : DS) (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
  GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 ->
  WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
    WM.ZW_FINISH (ZH.gs0 d) = Prog.MRet ((r, G, e), gh') -> r <> -1 ->
  r = 0 /\ ZH.gs_log gh' = [] /\ ZH.gs_tick gh' = DState.d_alloc_n d /\ ZH.gs_sched32 gh' = DState.d_sched32 d
  /\ ZH.gs_cfg gh' = DState.d_cfg d /\ GS.gz_finish G = 0.
Proof.
  intros g d r G e gh' SZ DR FN RUN RN.
  rewrite <- (FinMX.comp_x_tail g [] WM.ZW_FINISH (ZH.gs0 d) SZ DR FN) in RUN.
  assert (RS : negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (WM.ZW_FINISH =? WM.ZW_NO_FLUSH) = false)
    by (destruct (negb (GS.gz_reset g =? 0)), (GS.gz_avail_in g =? 0); reflexivity).
  destruct (dloop_mret (WM.dfuel (comp_g0 g)) (comp_g0 g) [] WM.ZW_FINISH 0 (ZH.gs0 d)) as ([[co gf] ef] & gh1 & DL & _).
  pose proof (dloop_sc _ _ _ _ _ _ _ _ DL) as (S1 & C1 & L1).
  pose proof (dloop_tick _ _ _ _ _ _ _ _ DL) as T1.
  pose proof (dloop_fin _ _ _ _ _ _ _ _ _ _ DL) as F1. rewrite comp_g0_fin, FN in F1.
  destruct co as [|rt|].
  - rewrite (comp_x_deflok g [] WM.ZW_FINISH d gf ef gh1 SZ DR FN RS DL) in RUN.
    injection RUN as <- <- _ <-.
    split; [reflexivity|]. split; [exact L1|]. split; [exact T1|]. split; [exact S1|]. split; [exact C1|].
    exact F1.
  - rewrite (comp_x_deflwr g [] WM.ZW_FINISH d rt gf ef gh1 SZ DR FN RS DL) in RUN.
    exfalso. exact (RN (err_ret_m1 _ _ _ _ _ _ _ _ _ RUN)).
  - rewrite (comp_x_deflcor g [] WM.ZW_FINISH d gf ef gh1 SZ DR FN RS DL) in RUN.
    exfalso. exact (RN (err_ret_m1 _ _ _ _ _ _ _ _ _ RUN)).
Qed.

 
Lemma wok_fa0 : forall g, WM.gz_wok g -> GS.gz_size g <> 0 -> WM.gz_wok (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
Proof.
  intros g W SZ. pose proof W as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj (or_introl eq_refl) (conj _ _))))))))).
  - intros H. exfalso. exact (SZ H).
  - intros _. destruct (ZN SZ) as (SZW & IN & HP & D1 & D0).
    split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
    destruct HP as [(A0 & H)|(q & Eq & Q0 & AP & QA)].
    + left. split; [reflexivity| exact H].
    + left. split; [reflexivity|]. right. exists q. split; [exact Eq|].
      change (0 <= q <= 2 * GS.gz_want g). clear - Q0 AP QA SZW. lia.
Qed.

 
Lemma wokc_restore : forall g G, GzWokC.gz_wokc G -> GzWokC.gz_wokc g -> GS.gz_size g <> 0 ->
  GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g -> GS.gz_next_in G = GS.gz_next_in g ->
  GzWokC.gz_wokc (GS.gz_set_avail_in (GS.gz_avail_in g) G).
Proof.
  intros g G WG Wg SZ ES EW ENI.
  pose proof WG as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
  pose proof Wg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZNg). destruct (ZNg SZ) as (_ & _ & HPg & _ & _).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj _ _))))))))).
  - intros H. exfalso. exact (SZG H).
  - intros _. destruct (ZN SZG) as (SZW & IN & _ & D1 & D0).
    split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
    destruct HPg as [(a & Ea)|[(A0 & q & Eq & Q)|(q & Eq & Q0 & AP & QA)]].
    + left. exists a. change (GS.gz_next_in G = GS.GpAt a). rewrite ENI. exact Ea.
    + right. left. split; [exact A0|]. exists q.
      split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      change (0 <= q <= 2 * GS.gz_want G). rewrite EW. exact Q.
    + right. right. exists q. split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      split; [exact Q0|]. split; [exact AP|]. change (q + GS.gz_avail_in g <= 2 * GS.gz_want G). rewrite EW. exact QA.
Qed.

Lemma wok_restore : forall g G, WM.gz_wok G -> WM.gz_wok g -> GS.gz_size g <> 0 ->
  GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g -> GS.gz_next_in G = GS.gz_next_in g ->
  WM.gz_wok (GS.gz_set_avail_in (GS.gz_avail_in g) G).
Proof.
  intros g G WG Wg SZ ES EW ENI.
  pose proof WG as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
  pose proof Wg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZNg). destruct (ZNg SZ) as (_ & _ & HPg & _ & _).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj _ _))))))))).
  - intros H. exfalso. exact (SZG H).
  - intros _. destruct (ZN SZG) as (SZW & IN & _ & D1 & D0).
    split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
    destruct HPg as [(A0 & [Ea|(q & Eq & Q)])|(q & Eq & Q0 & AP & QA)].
    + left. split; [exact A0|]. left. change (GS.gz_next_in G = GS.GpAt 0). rewrite ENI. exact Ea.
    + left. split; [exact A0|]. right. exists q.
      split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      change (0 <= q <= 2 * GS.gz_want G). rewrite EW. exact Q.
    + right. exists q. split; [change (GS.gz_next_in G = GS.GpBuf q); rewrite ENI; exact Eq|].
      split; [exact Q0|]. split; [exact AP|]. change (q + GS.gz_avail_in g <= GS.gz_size G). rewrite ES. exact QA.
Qed.



Lemma nest_run : forall (g : GS.gzst) (gh : ZH.zgS),
  GzWriteRun.gz_wokwc g -> GS.gz_size g <> 0 -> GS.gz_avail_in g = 0 -> SysState.sys_wf (ZH.gs_sys gh) ->
  exists (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS) (es : list ZHooksD.zev),
    WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
      WM.ZW_FINISH gh = Prog.MRet ((r, G, e), gh')
    /\ ZH.gs_log gh' = rev es ++ ZH.gs_log gh /\ ZH.gs_sched32 gh' = ZH.gs_sched32 gh /\ ZH.gs_cfg gh' = ZH.gs_cfg gh
    /\ SysState.sys_wf (ZH.gs_sys gh')
    /\ Permutation (GS.gz_blks G) (GzRunS.gz_kept (GS.gz_blks g) es) /\ GzCompRunPf.cr g G
    /\ ((r = 0 /\ GzRunS.gz_kept (GS.gz_blks g) es = GS.gz_blks g) \/ r = -1)
    /\ (GzWriteRun.gz_wokw g -> GzWriteRun.gz_wokw G).
Proof.
  intros g gh (WC & WX) SZ A0 SW.
  assert (FL : 0 <= WM.ZW_FINISH <= 5) by (cbv; split; discriminate).
  assert (WWW : GzWriteRun.gz_wokw g -> exists a2 gh2,
             WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m g []
               WM.ZW_FINISH gh = Prog.MRet (a2, gh2) /\ GzWriteRun.gz_wokw (snd (fst a2))).
  { intros WW. destruct (GzCompRunPf.comp_x_nz g WM.ZW_FINISH (GS.gz_blks g) WW FL SZ (Permutation_refl _) gh SW)
      as (a2 & gh2 & es2 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (W2 & _)).
    exists a2, gh2. split; [exact E2| exact W2]. }
  destruct (GS.gz_next_in g) as [q|a] eqn:EN.
  - assert (WB : GzCompRunCPf.wokBw g).
    { split; [| exact WX]. apply GzCompRunCPf.wokB_of_wokc; [exact WC|].
      intros a E. rewrite EN in E. discriminate E. }
    destruct (GzCompRunCPf.comp_x_nz g WM.ZW_FINISH (GS.gz_blks g) WB FL SZ (Permutation_refl _) gh SW)
      as ([[r G] e] & gh' & es & E & L & S1 & C1 & _ & _ & _ & _ & _ & SW' & (W & P & C & _ & RR)).
    cbv beta in E.
    exists r, G, e, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S1|]. split; [exact C1|].
    split; [exact SW'|]. split; [exact P|]. split; [exact C|].
    split; [destruct RR as [(R0 & K)|(R1 & _)]; [left; split; [exact R0| exact K]| right; exact R1]|].
    intros WW. destruct (WWW WW) as (a2 & gh2 & E2 & W2). rewrite E in E2. injection E2 as <- _. exact W2.
  - assert (DW : GzWritePf.GzWdir_q2.dwok g []).
    { split; [exact (GzCompRunCPf.wokr_of_wokc g WC)|]. split; [exact WX|]. split; [exists a; exact EN|].
      rewrite A0. split; [lia|]. split; [exact (GzCompRunCPf.zlen_nn [])|].
      first [constructor| reflexivity| exact I| (red; constructor)| (unfold WM.byte_list; constructor)]. }
    destruct (GzWritePf.GzWdir_q2.comp_x_d g [] WM.ZW_FINISH (GS.gz_blks g) DW FL SZ (Permutation_refl _) gh SW)
      as ([[r G] e] & gh' & es & E & L & S1 & C1 & _ & _ & _ & _ & _ & SW' & (W & P & C & _ & RR)).
    cbv beta in E.
    exists r, G, e, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S1|]. split; [exact C1|].
    split; [exact SW'|]. split; [exact P|]. split; [exact C|].
    split; [destruct RR as [(R0 & K)|(R1 & _)]; [left; split; [exact R0| exact K]| right; exact R1]|].
    intros WW. destruct (WWW WW) as (a2 & gh2 & E2 & W2). rewrite E in E2. injection E2 as <- _. exact W2.
Qed.

End FinMN.

 
Module FinSq.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Exec OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.ITree.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Local Open Scope dmd_scope.

 
Lemma rem1_len_le : forall b l, (length (GzRunS.gz_rem1 b l) <= length l)%nat.
Proof. intros b l. induction l as [|x l IH]; cbn; [lia|]. destruct (N.eqb x b); cbn; lia. Qed.

Lemma rem1_len_in : forall b l, In b l -> length (GzRunS.gz_rem1 b l) = pred (length l).
Proof.
  intros b l. induction l as [|x l IH]; cbn; [contradiction|]. intros [->|H].
  - rewrite N.eqb_refl. reflexivity.
  - destruct (N.eqb_spec x b) as [->|NE]; [reflexivity|]. cbn. rewrite (IH H).
    destruct l; [destruct H| reflexivity].
Qed.

Lemma kept_len : forall es L, GzRunS.gz_ntick es = 0%nat -> (length (GzRunS.gz_kept L es) <= length L)%nat.
Proof.
  induction es as [|e es IH]; intros L NT; unfold GzRunS.gz_kept in *; cbn [fold_left]; [lia|].
  destruct e as [b r|i|b]; cbn in NT; try discriminate.
  pose proof (IH (GzRunS.gz_rem1 b L) NT) as H. pose proof (rem1_len_le b L). lia.
Qed.

Lemma es_nil : forall t own es, GzRunS.gz_events_ok t own [] es -> GzRunS.gz_ntick es = 0%nat ->
  GzRunS.gz_kept own es = own -> es = [].
Proof.
  intros t own [|e es] EV NT KP; [reflexivity|].
  destruct e as [b r|i|b]; cbn in NT; try discriminate.
  cbn [GzRunS.gz_events_ok] in EV. destruct EV as ([IB|[]] & _).
  exfalso. pose proof (kept_len es (GzRunS.gz_rem1 b own) NT) as H.
  unfold GzRunS.gz_kept in KP, H. cbn [fold_left] in KP. rewrite KP in H.
  rewrite (rem1_len_in b own IB) in H. destruct own as [|x own]; [destruct IB|]. cbn in H. lia.
Qed.

Section Seq0.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Lemma gs0_zexit : forall (d : DS) (g : zgS), gs_sched32 g = d_sched32 d -> gs_cfg g = d_cfg d -> gs_log g = [] ->
    gs0 (ZK.zexit g d) = g.
  Proof.
    intros d g S C L. destruct g as [t sch cf sy er lg]. cbn in S, C, L. subst sch cf lg.
    change (gs0 (ZK.zexit (mkGS t (d_sched32 d) (d_cfg d) sy er []) d)) with (mkGS t (d_sched32 d) (d_cfg d) sy er []).
    reflexivity.
  Qed.

  Lemma zliftS_seq0 : forall (segs : list Segment) A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS)
      (a1 : A) (g1 : zgS) (s : St) (Q1 : A * DS -> St -> machine_state -> Prop)
      (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
    m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, g1) ->
    gs_sched32 g1 = d_sched32 d -> gs_cfg g1 = d_cfg d -> gs_log g1 = [] ->
    implM segs (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall ms1, Q1 (a1, ZK.zexit g1 d) s ms1 ->
       implM segs (zliftS dmalloc dfree garb (m2 a1) (ZK.zexit g1 d)) s Q ms1) ->
    implM segs (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof.
    intros segs A B garb m1 m2 d a1 g1 s Q1 Q ms E1 S1 C1 L1 H1 HC.
    apply (proj1 (ZK.zliftS_unfold dmalloc dfree segs A garb m1 d a1 g1 s Q1 ms E1)) in H1.
    rewrite L1 in H1. cbn [rev replayD] in H1.
    change (implM segs (bindD (modifyD (ZK.zexit g1)) (fun _ => retD a1) d) s Q1 ms) in H1.
    apply ZcLift.implMD_modify_r in H1.
    assert (HE : evt segs (Q1 (a1, ZK.zexit g1 d) s) ms) by exact H1.
    eapply implM_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC ms1 HQ).
    rewrite (ZK.zliftS_gs0 dmalloc dfree) in HC |- *.
    rewrite (gs0_zexit d g1 S1 C1 L1) in HC.
    cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd].
    destruct (m2 a1 (hooksS garb) g1) as [[a2 g2]| | |] eqn:E2; [| exact HC ..].
    apply (ZK.replayD_zexit dmalloc dfree segs _ a2 g1 g2 d). exact HC.
  Qed.
End Seq0.

End FinSq.

Section GzCompFinU.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable D T : Z.
  Hypothesis HD_WRITE : 176 <= D.
  Hypothesis HT_ERR : GO.GZERROR_TICKS <= T.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS psegsUS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS psegsUS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
   
  Hypothesis GZ_RHEAP_ALIGN : forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k mod 16 = 0.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt psegsUS SYS_B AddrUS.f_tramp_sys_write.
  Hypothesis H_STRERR : SEU.strerrorSU_stmt.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= D.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr psegsUS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
   
  Hypothesis H_ERR : @GOU.gz_error_spec_sU_stmtD rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
   
  Hypothesis GZ_RHEAP_GAP : GzRheapGapU.GZ_RHEAP_GAP RHEAP.
   
  Hypothesis GZ_ERRNO_NONNULL : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL RATPS.
  Hypothesis GZ_ERRNO_ALIGN : (bv_unsigned (Z_to_bv 64 RATPS) + -164) mod 4 = 0.
   
  Hypothesis GZ_RHEAP_IMG : forall (st : PState) (LB : list block) (m : mem) (k : block), RHEAP st LB m -> In k LB ->
    blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k.
   
  Hypothesis GZ_PRELRO_IS : forall m : mem,
    prelro0S m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.ArmStmtSU.prelro_cells0 m.

   
  Hypothesis H_DEFL : @GzDeflCallSU.gz_deflate_stmtU rc gz_defrep.
   
  Hypothesis HD_DEFL : 96 + ZdStmtDU.ZD_STACK_U <= D.
   
  Hypothesis BR_DCALL_PRE : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q ->
    exists ia NI kout j2,
      L b = Some kout /\ gz_defrep m L (p + 136) z ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) NI (GS.gz_avail_in g)
           (blk_addr kout + q) (GS.gz_avail_out g)
      /\ (GS.gz_avail_in g <> 0 -> NI = GSP.gz_ptr_val ia (GS.gz_next_in g))
      /\ rw_cells psegsUS m (blk_addr kout + q) [CB (Z.to_nat (GS.gz_avail_out g)) j2]
      /\ 0 <= q /\ WM.zlen os <= blk_size kout
      /\ (forall bi si, GS.gz_in g = Some (bi, si) -> exists ki, L bi = Some ki /\ blk_addr ki = ia).
  Hypothesis BR_DUPD : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z)
      (b : N) (os : list Z) (q : Z) (kout : block) (W : list (Z * Z)) (NI : Z) (junk' : list byte),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) ->
    GS.gz_next_out g = GS.GpBuf q -> GS.gz_avail_out g = WM.zlen os - q -> L b = Some kout ->
    0 <= c <= GS.gz_avail_in g -> WM.zlen o <= GS.gz_avail_out g -> Forall (fun x => 0 <= x < 256) o ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono psegsUS m m' -> (p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    FR.disjoint_from W (blk_addr kout) q ->
    gz_defrep m' L (p + 136) z' ds' ->
    rw_cells psegsUS m' (p + 136) [C8 (wz NI)] ->
    rw_cells psegsUS m' (p + 144) [C4 (wz (GS.gz_avail_in g - c))] ->
    rw_cells psegsUS m' (p + 160) [C8 (wz (blk_addr kout + q + WM.zlen o))] ->
    rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_avail_out g - WM.zlen o))] ->
    (GS.gz_avail_in g - c <> 0 -> exists bi si ki, GS.gz_in g = Some (bi, si) /\ L bi = Some ki
                                   /\ NI = GSP.gz_ptr_val (blk_addr ki) (WM.ptr_add (GS.gz_next_in g) c)) ->
    rw_cells psegsUS m' (blk_addr kout + q)
      [CB (length o) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes o);
       CB (Z.to_nat (GS.gz_avail_out g - WM.zlen o)) junk'] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (comp_dupd g z' ds' o c).
  Hypothesis BR_DWIN : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao lo sp : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.gz_apart L g p -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout -> ATOP <= lo ->
    FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                        ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) p 136
    /\ (forall k, L (GS.gz_path_blk g) = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k ->
          FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                              ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr k) (blk_size k))
    /\ FR.disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds
                           ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) (blk_addr kout) q.
  Hypothesis BR_STK : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (lo : Z) (sp : word),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 -> GS.gz_strm g = GS.GzDef z ds ->
    ATOP <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.stk_apart L (p + 136) ds lo sp.
  Hypothesis BR_OUTP : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst)
      (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (b : N) (os : list Z) (kout : block) (q ao : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_out g = Some (b, os) -> L b = Some kout ->
    0 <= q -> 0 <= ao -> q + ao <= blk_size kout ->
    forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.

  

  Hypothesis GZ_RCLIENT_MONO : GC.GZ_RCLIENT_MONO rclientS.
  Hypothesis GZ_RCLIENT_SPLIT : GC.GZ_RCLIENT_SPLIT rclientS.
  Hypothesis GZ_RCLIENT_NOT_LBL :
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRclientNotLblS.GZ_RCLIENT_NOT_LBL rc RHEAP rclientS.

  

  Hypothesis H_DRST : @GzDeflCallSU.gz_deflateReset_stmtU rc gz_defrep.
  Hypothesis BR_DRST : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (W : list (Z * Z))
      (ni ai no ao : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_def_blks ds' = GS.gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
    FR.munch W m m' -> FR.wmono psegsUS m m' -> (p + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= p) ->
    FR.disjoint_from W p 136 ->
    (forall k, L (GS.gz_path_blk g) = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bi si k, GS.gz_in g = Some (bi, si) -> L bi = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bm sm k, GS.gz_msg g = GS.GzMsg bm sm -> L bm = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    (forall bo so k, GS.gz_out g = Some (bo, so) -> L bo = Some k -> FR.disjoint_from W (blk_addr k) (blk_size k)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) ni ai no ao ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m' (p + 136) ni ai no ao ->
    gz_defrep m' L (p + 136) z' ds' ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_strm (GS.GzDef z' ds') g).

   
  Hypothesis GZ_FL_ENDS : forall (flush : Z) (g : GS.gzst) (ext : list Z), 0 <= flush <= 5 -> WR.gz_wokwc g ->
    GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> 0 <= GS.gz_avail_in g < 2 ^ 32 ->
    negb (GS.gz_reset g =? 0) && (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_NO_FLUSH) = false ->
    length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun b => 0 <= b < 256) (WM.in_src g ext) ->
    comp_fl_endsx flush (WM.dfuel (comp_g0 g)) (comp_g0 g) ext = true.

   
  Let comp_body_defl_f0 := @DF.comp_body_defl_f0 rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS
    prelro0S rclientS gz_defrep gz_infrep D T HD_WRITE HT_ERR GZ_RHEAP_BELOW FDH FIH GZ_RHEAP_FRAME GZ_RAUXV_FRAME
    GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN BMAP_IN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS
    GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS
    GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW
    GZ_RHEAP_POS GZ_RHEAP_ALIGN H_WRITE H_STRERR str_out GZERROR_STACK_S GZERR_DEPTH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO
    GZ_BMAP_KEEP GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR GZ_RHEAP_GAP GZ_ERRNO_NONNULL GZ_ERRNO_ALIGN GZ_RHEAP_IMG
    GZ_PRELRO_IS H_DEFL HD_DEFL BR_DCALL_PRE BR_DUPD BR_DWIN BR_STK BR_OUTP GZ_RCLIENT_MONO GZ_RCLIENT_SPLIT
    GZ_RCLIENT_NOT_LBL H_DRST BR_DRST GZ_FL_ENDS.
  Let comp_tailU := @DF.comp_tailU rc SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS gz_defrep gz_infrep D T HD_WRITE HT_ERR GZ_RHEAP_BELOW FDH FIH GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME
    GZ_SCHED_BELOW GZ_RPRES_STK GZ_RPRES_WEAKEN GZ_PRELRO_FRAME TLSB0 GZ_RPRES_TRANS GZ_RPRES_LIST GZ_RPRES_CLIENT
    GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RPRES_BLK GZ_HEAP_APART_XSYS GZ_RHEAP_DISJ
    GZ_RHEAP_TLS0 GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW GZ_RHEAP_POS
    GZ_RHEAP_ALIGN H_WRITE H_STRERR str_out GZERROR_STACK_S GZERR_DEPTH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO GZ_BMAP_KEEP
    GZ_BMAP_LOOKUP GZ_RHEAP_NODUP H_ERR GZ_RHEAP_GAP GZ_ERRNO_NONNULL GZ_ERRNO_ALIGN GZ_RHEAP_IMG GZ_PRELRO_IS H_DEFL
    HD_DEFL BR_DCALL_PRE BR_DUPD BR_DWIN BR_STK BR_OUTP GZ_RCLIENT_MONO GZ_RCLIENT_SPLIT GZ_RCLIENT_NOT_LBL H_DRST
    BR_DRST GZ_FL_ENDS.
  #[local] Notation comp_entry_gpat0 := (DA.comp_entry_gpat0 SYS_B sched_fp rclientS).
  #[local] Notation comp_rr := DF.comp_rr.

  Let comp_c_post5 := @CD.comp_c_post5 SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep.
  Let comp_entry_prologue := @CD.comp_entry_prologue rc SYS_B RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S
    gz_defrep gz_infrep D T HD_WRITE GZ_RHEAP_BELOW GZ_RHEAP_POS GZ_RHEAP_ALIGN.
  Let comp_gzfp_below_r := @CD.comp_gzfp_below_r rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW.

  

  Lemma comp_call_fin0U :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = WM.ZW_FINISH ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g = 0 -> GS.gz_avail_in g = 0 ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g ->
      implM psegsUS (GW.gz_comp_z g [] WM.ZW_FINISH d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B HA0 HA1 WH PRE SZ DR FN AV GP0.
    pose proof WH as (MD & REP & HV & (WK & NIc) & HIN).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    destruct (@CD.comp_fields gz_defrep gz_infrep m _ p g REP) as (C40 & C64 & C144 & RG).
    rewrite DR in C64.
    pose proof (@ATOP_hi rc) as HAH.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (CD.comp_state_align RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_POS GZ_RHEAP_ALIGN st m d LB LBL p g HR REP HIN)
      as PA.
    set (P0 := fun ms : machine_state => exists (m1 : mem) (j : list byte),
                 ms = MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) s1 (wz (GS.gz_size g)) a1 a2 a3 a4 a5
                            a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (wz CU.CP_58) fc None m1 (seg_rom psegsUS)
                 /\ CD.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j).
    apply (implM_evt psegsUS _ _ _ P0).
    - apply (comp_entry_prologue P0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m st d LB LBL p g lo B HA0 WH PRE SZ).
      intros m1 j HO. exists m1, j. split; [reflexivity| exact HO].
    - intros ms' (m1 & j & -> & HO).
      pose proof HO as (MU1 & WM1 & MI1 & ST1 & FR1).
      assert (KP := CD.comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD HD_WRITE; lia) MU1).
      assert (C64' : rw_cells psegsUS m1 (p + 64) [C4 (wz 0)]).
      { apply (GSP.rw_cells_agree psegsUS m m1 _ _ C64 WM1). intros a Ha. apply KP.
        cbn [cells_size csize] in Ha. clear - Ha PB. lia. }
      set (P1 := fun ms : machine_state =>
                   ms = MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136)) (wz 0) a1 a2 a3 a4 a5
                              a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (wz CU.CP_ec) fc None m1 (seg_rom psegsUS)).
      apply (implM_evt psegsUS _ _ _ P1).
      + apply (CU.cp_d0 _ p m1 F fc); [clear - PA; lia| clear - PB HAH; lia| exact C64'|].
        apply evt_done. reflexivity.
      + intros ms' ->.
        apply (comp_body_defl_f0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 a1 s3 s4 s5 s6 s7 s8
                 s9 t3 t4 t5 t6 F fc m m1 st d LB LBL p g WM.ZW_FINISH [] lo B j WH PRE HO SZ DR);
          [cbv; split; discriminate| exact HA1| | | exact GP0| exact FN].
        * intros a _ HAV. rewrite AV in HAV. clear - HAV. lia.
        * intros _. reflexivity.
  Qed.

   
   
  Let comp_hstore := @CD.comp_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    D T HD_WRITE GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS
    GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW.
  Let comp_whandle_c_keep := @CD.comp_whandle_c_keep rc RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.
  Let comp_whandle_keep := @CD.comp_whandle_keep rc RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_BELOW FDH FIH.

  Lemma comp_gzrep_finish0 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 108) [C4 (wz 0)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_finish 0 g).
  Proof.
    intros m m' L p g z ds q REP WM MDW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite MDW; reflexivity).
    set (g' := GS.gz_set_finish 0 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 21 cs0 ++ nth 21 cs0 (CB 0 []) :: skipn 22 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) = C4 (wz 0)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 21 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) :: skipn 22 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 psegsUS m m' p 108 _ _ _ (C4 (wz 0)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 21 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 22 cs0))) with 136 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_finish0 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H108. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_finish GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite MDW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

   
  Lemma comp_whandle_c_finish0 : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : GS.gzst),
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> FR.wmono psegsUS m m' ->
    (forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 108) [C4 (wz 0)] ->
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m' d LBL p (GS.gz_set_finish 0 g).
  Proof.
    intros m m' d LBL p g (MD & REP & HV & (WK & NIc) & HIN) SZ DR WM AG C108.
    pose proof WK as (WC & WX).
    pose proof WC as (MDW & W1 & W2 & DRo & SK & AG0 & RS & FN & Z0 & ZN).
    destruct (ZN SZ) as (SZW & (bi & bs & EI & LI & BI) & NI & D1 & D0).
    destruct (D0 DR) as (bo & os & z & ds & q & EO & LO & BO & ES & GH0 & WS & LBS & HD & ENO & N0 & NQ & QS & AO).
    split; [exact MD|].
    split; [exact (comp_gzrep_finish0 m m' _ p g z ds q REP WM MDW ES ENO NQ AG C108)|].
    split; [exact HV|].
    split; [split|].
    - split; [| exact WX].
      exact (conj MDW (conj W1 (conj W2 (conj DRo (conj SK (conj AG0 (conj RS (conj (or_introl eq_refl) (conj Z0 ZN))))))))).
    - intros _. destruct (NIc SZ) as (b & s & k & Eb & Lk & C136). exists b, s, k. split; [exact Eb|]. split; [exact Lk|].
      apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C136 WM). intros a Ha. apply AG; [left|].
      + cbn [cells_size csize GSP.c8] in Ha. lia.
      + cbn [cells_size csize GSP.c8] in Ha. lia.
    - exact HIN.
  Qed.

   
   
  Lemma ranges_av : forall (g : GS.gzst) (v : Z), GS.gz_u32 v -> GS.gz_ranges g -> GS.gz_ranges (GS.gz_set_avail_in v g).
  Proof.
    intros g v Hv H. destruct g. unfold GS.gz_ranges in *.
    cbn -[GS.gz_bytes_ok GS.gz_posbound GS.gz_u32 GS.gz_s32 GS.gz_s64] in *.
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                   & H20 & H21 & H22 & H23).
    exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12
             (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj Hv (conj H21 (conj H22
             H23)))))))))))))))))))))).
  Qed.

  Lemma wokc_fa0 : forall g, GzWokC.gz_wokc g -> GS.gz_size g <> 0 ->
    GzWokC.gz_wokc (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros g WC SZ. pose proof WC as (MDW & W1 & W2 & DRo & SK & AG0 & RS & FN & Z0 & ZN).
    refine (conj MDW (conj W1 (conj W2 (conj DRo (conj SK (conj AG0 (conj RS (conj (or_introl eq_refl) (conj _ _))))))))).
    - intros H. exfalso. exact (SZ H).
    - intros _. destruct (ZN SZ) as (SZW & IN & HP & D1 & D0).
      split; [exact SZW|]. split; [exact IN|]. split; [| split; [exact D1| exact D0]].
      destruct HP as [(a & Ea)|[(A0 & q & Eq & Q)|(q & Eq & Q0 & AP & QA)]].
      + left. exists a. exact Ea.
      + right. left. split; [reflexivity|]. exists q. split; [exact Eq| exact Q].
      + right. left. split; [reflexivity|]. exists q. split; [exact Eq|].
        change (0 <= q <= 2 * GS.gz_want g). clear - Q0 AP QA; lia.
  Qed.

  Lemma comp_gzrep_fa0 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' -> GS.gz_mode g = GS.GZ_WRITE ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m m' L p g REP WM MDW AG C108 C144.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    set (g' := GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn,
      (if GS.gz_avail_in g =? 0 then ni else GSP.gz_ptr_val ia (GS.gz_next_in g)), no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 21 cs0 ++ nth 21 cs0 (CB 0 []) :: firstn 5 (skipn 22 cs0) ++ nth 27 cs0 (CB 0 [])
                         :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite MDW; reflexivity).
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) = C4 (wz 0)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 21 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn)
                         :: firstn 5 (skipn 22 cs0) ++ C4 (wz 0) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd2 psegsUS m m' p 108 144 _ _ _ _ _ (C4 (wz 0)) (C4 (wz 0)) CL WM
               eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 21 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 27 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C108.
      - exact C144. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_av _ 0 ltac:(unfold GS.gz_u32; lia) (ranges_finish0 g RG))|].
    split.
    { assert (RS1 : GSP.gzrest psegsUS gz_defrep gz_infrep m' L p g pa ma ia oa).
      { apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H. apply Hw. unfold GSP.gz_state_w. lia.
        + intros H. apply Hw. unfold GSP.gz_state_w. lia. }
      destruct RS1 as (Hpb & Hpc & Hmsg & Hbuf & Hs).
      split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hs].
      intros HB. destruct (Hbuf HB) as (BI & BO).
      assert (IL : GS.gz_in_live g' = (0, 0)).
      { unfold GS.gz_in_live. change (GS.gz_next_in g') with (GS.gz_next_in g). change (GS.gz_avail_in g') with 0.
        destruct (GS.gz_next_in g); reflexivity. }
      rewrite IL. split; [exact (GSP.buf_ok_empty _ _ _ _ _ _ _ BI)| exact BO]. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

  Lemma comp_whandle_c_fa0 : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : GS.gzst),
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    GS.gz_size g <> 0 -> FR.wmono psegsUS m m' ->
    (forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
       m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m' d LBL p (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m m' d LBL p g (MD & REP & HV & (WK & NIc) & HIN) SZ WM AG C108 C144.
    pose proof WK as (WC & WX). pose proof WC as (MDW & _).
    split; [exact MD|].
    split; [exact (comp_gzrep_fa0 m m' _ p g REP WM MDW AG C108 C144)|].
    split; [exact HV|].
    split; [split|].
    - split; [exact (wokc_fa0 g WC SZ)| exact WX].
    - intros _. destruct (NIc SZ) as (b & s & k & Eb & Lk & C136). exists b, s, k. split; [exact Eb|]. split; [exact Lk|].
      apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left| |]; lia.
    - exact HIN.
  Qed.

  

  Lemma comp_hstore2 :
    forall (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL LBL1 : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell) (m2 m3 : mem) (d2 : DS)
           (st2 : PState),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st2 d2 m2 LBL1 fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      (forall a, p <= a < p + 248 -> GC.gz_in_blks (LB ++ LBL1) a) ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) ->
      FR.munch [(p + 8, p + 172)] m2 m3 -> FR.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
      cpost sp tp LB LBL X lo m0 st2 d2 m3 LBL1 fc B /\
      rw_cells psegsUS m3 (bv_unsigned sp + -96) frame /\ stk psegsUS m3 lo (bv_unsigned sp + -96).
  Proof.
    intros ra sp tp fc0 fc m0 st0 d0 LB LBL LBL1 lo B X p frame m2 m3 d2 st2 PRE0 RPw XIN XSB XIN1 P0 PB FR FRS STk MU3 WM3
      MI3.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 172) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells psegsUS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0 HD_WRITE; lia. }
    assert (ST3 : stk psegsUS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn.
      clear - PB HATOP LOD HD_WRITE; lia. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (CD.comp_listed_apart _ _ _ _ GZ_HEAP_APART_XSYS st0 (LB ++ LBL) m0 p 248 HR0
                  (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (CD.comp_listed_apart _ _ _ _ GZ_HEAP_APART_XSYS st0 (LB ++ LBL) m0 p 248 HR0
                  (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk psegsUS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by (clear; lia).
      exact (FR.stk_merge psegsUS m3 lo (SP + -96) SP ST3 SK ltac:(clear - LOD HD_WRITE; lia)). }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    split; [| split; [exact FR3| exact ST3]].
    apply (STORE sp tp LB LBL X lo m0 st2 d2 m2 LBL1 fc B d2 m3 RPw HTP HATOP ltac:(clear - LOD HD_WRITE; lia) HSPB BLW WM3
             MI3 STF3);
      [| | | reflexivity| reflexivity| reflexivity| reflexivity].
    - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
      split; [| exact I]. intros Hp. apply Hx2.
      split; [apply XSB; clear - Hp; lia| apply XIN1; clear - Hp; lia].
    - apply (SCP.sys_cells_magree psegsUS SYS_B _ m2 m3 _ (munch1_magree psegsUS _ _ m2 m3 MU3 WM3)); [| exact SC2].
      intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
    - apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
      apply AG3; clear - Ha APE TPR TPRg; lia.
  Qed.

  

  Lemma comp_gzrep_avr : forall (m m' : mem) (L : N -> option block) (p : Z) (G : GS.gzst) (v n136 : Z) (b : N)
      (s : list Z) (k : block),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p G -> FR.wmono psegsUS m m' -> GS.gz_mode G = GS.GZ_WRITE ->
    GS.gz_u32 v -> GS.gz_in G = Some (b, s) -> L b = Some k ->
    (forall a, GSP.gzfp L p G a -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 136) [C8 (wz n136)] -> (v <> 0 -> n136 = GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G)) ->
    rw_cells psegsUS m' (p + 144) [C4 (wz v)] ->
    GSP.buf_ok psegsUS m' L (GS.gz_in G) (blk_addr k) (fst (GS.gz_in_live (GS.gz_set_avail_in v G)))
      (snd (GS.gz_in_live (GS.gz_set_avail_in v G))) ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_avail_in v G).
  Proof.
    intros m m' L p G v n136 b s k REP WM MDW U32 EIN Lk AG C136 HN C144 BOK.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (BUFS : GSP.gz_bufs G = true).
    { destruct (GSP.gz_bufs G) eqn:EB; [reflexivity|]. destruct (BF eq_refl) as (EI & _). rewrite EIN in EI. discriminate EI. }
    assert (IA : ia = blk_addr k).
    { destruct RS as (_ & _ & _ & Hbuf & _). destruct (Hbuf BUFS) as (BI & _). unfold GSP.buf_ok in BI. rewrite EIN in BI.
      destruct BI as ((k' & Lk' & Ak' & _) & _). rewrite Lk in Lk'. injection Lk' as <-. symmetry. exact Ak'. }
    subst ia.
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    set (G' := GS.gz_set_avail_in v G).
    exists pa, ma, (blk_addr k), oa, nx, st, jk, hw, ef, rs, fn, n136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 26 cs0 ++ nth 26 cs0 (CB 0 []) :: [] ++ nth 27 cs0 (CB 0 []) :: skipn 28 cs0)
        by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if v =? 0 then n136 else GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G')) = C8 (wz n136)).
      { destruct (Z.eqb_spec v 0) as [E0|E0]; [reflexivity|]. rewrite <- (HN E0). reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 26 cs0 ++ GSP.c8 (if v =? 0 then n136 else GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G'))
                         :: [] ++ C4 (wz v) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd2 psegsUS m m' p 136 144 _ _ _ _ _ (C8 (wz n136)) (C4 (wz v)) CL WM
               eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8 in Ha. clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 27 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C136.
      - exact C144. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_av G v U32 RG)|].
    split.
    { assert (RS1 : GSP.gzrest psegsUS gz_defrep gz_infrep m' L p G pa ma (blk_addr k) oa).
      { apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p G pa ma (blk_addr k) oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks G); [destruct Hb| right; exact Hb].
        + intros H. apply Hw. unfold GSP.gz_state_w. lia. }
      destruct RS1 as (Hpb & Hpc & Hmsg & Hbuf & Hs).
      split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hs].
      intros HB. destruct (Hbuf HB) as (_ & BO). split; [exact BOK| exact BO]. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.

   
  Lemma comp_whandle_c_restore : forall (m m' : mem) (dk : DS) (LBL1 : list block) (p : Z) (G g : GS.gzst),
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m dk LBL1 p G ->
    GzWokC.gz_wokc g -> GS.gz_size g <> 0 -> GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g ->
    GS.gz_next_in G = GS.gz_next_in g -> GS.gz_u32 (GS.gz_avail_in g) -> FR.wmono psegsUS m m' ->
    (forall a, GSP.gzfp (Lof dk LBL1) p G a -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 144) [C4 (wz (GS.gz_avail_in g))] ->
    (forall b s k, GS.gz_in G = Some (b, s) -> Lof dk LBL1 b = Some k ->
       GSP.buf_ok psegsUS m' (Lof dk LBL1) (GS.gz_in G) (blk_addr k) (fst (GS.gz_in_live g)) (snd (GS.gz_in_live g))) ->
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m' dk LBL1 p (GS.gz_set_avail_in (GS.gz_avail_in g) G).
  Proof.
    intros m m' dk LBL1 p G g (MD & REP & HV & (WK & NIc) & HIN) Wg SZ ES EW ENI U32 WM AG C144 BOK.
    pose proof WK as (WC & WX). pose proof WC as (MDW & _).
    assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
    destruct (NIc SZG) as (b & s & k & Eb & Lk & C136).
    assert (C136' : rw_cells psegsUS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G))]).
    { apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left|]; lia. }
    assert (IL : GS.gz_in_live (GS.gz_set_avail_in (GS.gz_avail_in g) G) = GS.gz_in_live g).
    { unfold GS.gz_in_live. change (GS.gz_next_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_next_in G).
      change (GS.gz_avail_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_avail_in g).
      rewrite ENI. reflexivity. }
    split; [exact MD|].
    split.
    { apply (comp_gzrep_avr m m' _ p G (GS.gz_avail_in g) (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G)) b s k REP WM MDW
               U32 Eb Lk AG C136' (fun _ => eq_refl) C144).
      rewrite IL. exact (BOK b s k Eb Lk). }
    split; [exact HV|].
    split; [split|].
    - split; [exact (FinMN.wokc_restore g G WC Wg SZ ES EW ENI)| exact WX].
    - intros _. exists b, s, k. split; [exact Eb|]. split; [exact Lk| exact C136'].
    - exact HIN.
  Qed.

   
  Lemma comp_whandle_fa0 : forall (m m' : mem) (d : DS) (LBL : list block) (p : Z) (g : GS.gzst),
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    GS.gz_size g <> 0 -> FR.wmono psegsUS m m' ->
    (forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
       m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 108) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m' d LBL p (GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
  Proof.
    intros m m' d LBL p g (MD & REP & HV & (WK & NIc) & HIN) SZ WM AG C108 C144.
    pose proof WK as (WG & WX).
    split; [exact MD|].
    split; [exact (comp_gzrep_fa0 m m' _ p g REP WM MD AG C108 C144)|].
    split; [exact HV|].
    split; [split|].
    - split; [exact (FinMN.wok_fa0 g WG SZ)| exact WX].
    - intros _. destruct (NIc SZ) as (b & s & k & Eb & Lk & C136). exists b, s, k. split; [exact Eb|]. split; [exact Lk|].
      apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left| |]; lia.
    - exact HIN.
  Qed.

  Lemma comp_whandle_restore : forall (m m' : mem) (dk : DS) (LBL1 : list block) (p : Z) (G g : GS.gzst),
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m dk LBL1 p G ->
    WM.gz_wok g -> GS.gz_size g <> 0 -> GS.gz_size G = GS.gz_size g -> GS.gz_want G = GS.gz_want g ->
    GS.gz_next_in G = GS.gz_next_in g -> GS.gz_u32 (GS.gz_avail_in g) -> FR.wmono psegsUS m m' ->
    (forall a, GSP.gzfp (Lof dk LBL1) p G a -> ~ (p + 144 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 144) [C4 (wz (GS.gz_avail_in g))] ->
    (forall b s k, GS.gz_in G = Some (b, s) -> Lof dk LBL1 b = Some k ->
       GSP.buf_ok psegsUS m' (Lof dk LBL1) (GS.gz_in G) (blk_addr k) (fst (GS.gz_in_live g)) (snd (GS.gz_in_live g))) ->
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m' dk LBL1 p (GS.gz_set_avail_in (GS.gz_avail_in g) G).
  Proof.
    intros m m' dk LBL1 p G g (MD & REP & HV & (WK & NIc) & HIN) Wg SZ ES EW ENI U32 WM AG C144 BOK.
    pose proof WK as (WG & WX).
    assert (SZG : GS.gz_size G <> 0) by (rewrite ES; exact SZ).
    destruct (NIc SZG) as (b & s & k & Eb & Lk & C136).
    assert (C136' : rw_cells psegsUS m' (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G))]).
    { apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C136 WM). intros a Ha.
      cbn [cells_size csize GSP.c8] in Ha. apply AG; [left|]; lia. }
    assert (IL : GS.gz_in_live (GS.gz_set_avail_in (GS.gz_avail_in g) G) = GS.gz_in_live g).
    { unfold GS.gz_in_live. change (GS.gz_next_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_next_in G).
      change (GS.gz_avail_in (GS.gz_set_avail_in (GS.gz_avail_in g) G)) with (GS.gz_avail_in g).
      rewrite ENI. reflexivity. }
    split; [exact MD|].
    split.
    { apply (comp_gzrep_avr m m' _ p G (GS.gz_avail_in g) (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in G)) b s k REP WM MD
               U32 Eb Lk AG C136' (fun _ => eq_refl) C144).
      rewrite IL. exact (BOK b s k Eb Lk). }
    split; [exact HV|].
    split; [split|].
    - split; [exact (FinMN.wok_restore g G WG Wg SZ ES EW ENI)| exact WX].
    - intros _. exists b, s, k. split; [exact Eb|]. split; [exact Lk| exact C136'].
    - exact HIN.
  Qed.

   
  Lemma buf_ok_carry : forall (m m3 : mem) (L L' : N -> option block) (b : N) (s : list Z) (k : block) (lo hi : Z),
    GSP.buf_ok psegsUS m L (Some (b, s)) (blk_addr k) lo hi -> L b = Some k -> L' b = Some k ->
    (forall a, blk_addr k <= a < blk_addr k + Z.of_nat (length s) -> m3 (wa a) = m (wa a)) ->
    stk psegsUS m3 (blk_addr k) (blk_addr k + Z.of_nat (length s)) ->
    GSP.buf_ok psegsUS m3 L' (Some (b, s)) (blk_addr k) lo hi.
  Proof.
    intros m m3 L L' b s k lo hi ((k' & Lk' & Ak' & Sk') & RL & RH & (j1 & j2 & CL)) Lk Lk2 AG (S0 & S1 & SW).
    rewrite Lk in Lk'. injection Lk' as <-.
    split; [exists k; split; [exact Lk2| split; [reflexivity| exact Sk']]|].
    split; [exact RL|]. split; [exact RH|]. exists j1, j2.
    apply (DRA.rw_cells_magree psegsUS (fun a => blk_addr k <= a < blk_addr k + Z.of_nat (length s)) m m3 _ _); [| exact CL|].
    - intros a Ha Pa. split; [exact (AG a Pa)|]. intros _. exact (proj1 (SW a Pa)).
    - intros a Ha. cbn [cells_size csize] in Ha. clear - Ha RL RH. lia.
  Qed.

   
  Lemma zexit_ghost : forall (gh : ZH.zgS) (d : DS), ZK.zexit gh d = ZK.zexit (ghost_of (ZK.zexit gh d)) d.
  Proof. intros gh d. destruct d. destruct d_t. reflexivity. Qed.

   
  Lemma gzfp_perm : forall (L : N -> option block) (p : Z) (g1 g : GS.gzst) (x : Z),
    Permutation (GS.gz_blks g1) (GS.gz_blks g) -> GS.gz_self g1 = GS.gz_self g -> GSP.gzfp L p g1 x -> GSP.gzfp L p g x.
  Proof.
    intros L p g1 g x P S [H|(b & k & Hb & Hn & Hk & Hr)]; [left; exact H|].
    right. exists b, k. split; [exact (Permutation_in _ P Hb)|]. split; [rewrite <- S; exact Hn|].
    split; [exact Hk| exact Hr].
  Qed.

   
  Lemma cpre_deeper : forall (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B k : Z),
    cpre D T m st d LB LBL ra sp tp fc lo B -> 0 <= k -> lo <= bv_unsigned sp - k - D ->
    @GC.gz_call_pre rc psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S (D + k) T m st d LB LBL ra sp tp
      fc lo B.
  Proof.
    intros m st d LB LBL ra sp tp fc lo B k
      ((HR & HL & HND & HAUX & HSPB & (SC & ST & LOD & MI & SAP & TPR) & (EC & EAP1 & EAP2) & HSCH & HATOP & HBRK) & XP)
      K0 LK.
    pose proof XP as (HTP & _).
    assert (SEB : TS.SYS_END SYS_B <= ATOP).
    { assert (Ht : GC.gz_tsys SYS_B (Z_to_bv 64 RATPS) (TS.SYS_END SYS_B - 1))
        by (unfold GC.gz_tsys; left; unfold TS.PLAN_TAB, TS.SYS_END; lia).
      pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    assert (EEB : bv_unsigned tp + -164 + 4 <= ATOP).
    { set (E := bv_unsigned tp + -164).
      assert (Ht : GC.gz_tsys SYS_B tp (E + 3)) by (unfold GC.gz_tsys; right; unfold E; lia).
      rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    split; [| exact XP].
    refine (conj HR (conj HL (conj HND (conj HAUX (conj HSPB (conj _ (conj _ (conj HSCH (conj HATOP HBRK))))))))).
    - refine (conj SC (conj ST (conj _ (conj MI (conj _ TPR))))); [lia| left; lia].
    - refine (conj EC (conj _ EAP2)). left. lia.
  Qed.

   
  Lemma comp_body_finskipU :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      CD.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 ->
      flush = WM.ZW_FINISH -> GS.gz_avail_in g = 0 ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
         0 < a /\ GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g)
         /\ (forall x, a <= x < a + GS.gz_avail_in g -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14 y15 y16 y17
                 (wz flush) y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_ec) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 j st d LB LBL p g flush ext lo B WH PRE HO SZ DR FN FL AV RX1 RX2 GP0.
    assert (EX : ext = []) by (apply RX2; right; exact AV). subst ext flush.
     
    apply (FinMZ.comp_z_fin1S g [] d st _ _ SZ DR FN AV).
    set (g1 := GS.gz_set_finish 0 g).
    pose proof WH as (MD & REP & HV & (WK & NIc) & HIN).
    pose proof WK as (WC & WX).
    pose proof WC as (MDW & W1 & W2 & DRo & SKw & AG0 & RS & FNo & Z0 & ZN).
    assert (FN1 : GS.gz_finish g = 1) by (destruct FNo as [H|H]; [contradiction| exact H]).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    pose proof HO as (MU1 & WM1 & MI1 & ST1 & FR1).
    destruct (@CD.comp_fields gz_defrep gz_infrep m _ p g REP) as (C40 & C64 & C144 & RG).
    destruct (@CD.comp_rfcells gz_defrep gz_infrep m _ p g REP MDW) as (_ & C108).
    rewrite AV in C144. rewrite FN1 in C108.
    pose proof (@ATOP_hi rc) as HAH. pose proof (@ATOP_lo rc) as HAL.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (CD.comp_state_align RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_POS GZ_RHEAP_ALIGN st m d LB LBL p g HR REP HIN)
      as PA.
    assert (KP := CD.comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD HD_WRITE; lia) MU1).
    assert (KPC : forall A cs, rw_cells psegsUS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells psegsUS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree psegsUS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
     
    pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  D T 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - HD_WRITE; lia) PRE) as INIT.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK1. cbn [cells_size csize] in SK1.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK1 by lia.
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK1 ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (@CD.comp_gzfp_listed_r gz_defrep gz_infrep m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
     
    set (P2 := fun ms : machine_state => exists m2 : mem,
       ms = MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 4) y11 y12 y13 y14 y15 y16
                  y17 (wz 4) y19 (wz 0) y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
               F (wz CU.CP_124) fc None m2 (seg_rom psegsUS)
       /\ FR.munch [(p + 108, p + 112)] m1 m2 /\ FR.wmono psegsUS m1 m2 /\ mem_inv psegsUS m2
       /\ rw_cells psegsUS m2 (p + 108) [C4 (wz 0)] /\ rw_cells psegsUS m2 (p + 144) [C4 (wz 0)]).
    apply (implM_evt psegsUS _ _ _ P2).
    { apply (CU.cp_finskip _ p 1 m1 F fc);
        [clear - PA; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact MI1| exact C108'| exact C144'|].
      intros m2 MU2 WM2 MI2 E108 E144. apply evt_done. exists m2. split; [reflexivity|].
      exact (conj MU2 (conj WM2 (conj MI2 (conj E108 E144)))). }
    intros ms' (m2 & -> & MU2 & WM2 & MI2 & E108 & E144).
     
    assert (SUB : FR.sub_fp [(p + 108, p + 112)] [(p + 8, p + 172)]).
    { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx; lia| exact I]. }
    destruct (comp_hstore ra sp tp fc fc m st d LB LBL lo B X p
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 m2 d
                PRE RP1 XIN XSB (proj1 PB) (proj2 PB) FR1 eq_refl ST1 (FR.munch_weaken _ _ m1 m2 SUB MU2) WM2 MI2)
      as (RP2 & FR2 & ST2).
     
    assert (WH1 := comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP).
    assert (AG2 : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> m2 (wa a) = m1 (wa a)).
    { intros a Ha Hn. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
      apply (munch1_agree _ _ m1 m2 MU2); [clear - Hb HAH; lia| exact Hn]. }
    assert (WH2 := comp_whandle_c_finish0 m1 m2 d LBL p g WH1 SZ DR WM2 AG2 E108).
     
    assert (IBK : CD.comp_ibk (Lof d LBL) g m m2).
    { intros b s k a Ein Lk Ha.
      destruct (@CD.comp_inblk rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW st m _ LB LBL p g b s k HR REP HIN Ein Lk)
        as (_ & _ & KA0 & KAB & APk & _).
      rewrite (munch1_agree _ _ m1 m2 MU2 a ltac:(clear - Ha KA0 KAB HAH; lia) ltac:(clear - Ha APk; lia)).
      apply KP. clear - Ha KA0 KAB. lia. }
    pose proof WH2 as (_ & _ & _ & (WK2 & _) & _).
    assert (AV1 : GS.gz_avail_in g1 = 0) by exact AV.
     
    assert (RR : forall (r : Z) (G : GS.gzst) (e : list Z) (gh' : ZH.zgS),
               WM.gz_comp_x (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                 g1 [] WM.ZW_FINISH (ZH.gs0 d) = Prog.MRet ((r, G, e), gh') -> comp_rr g G).
    { intros r G e gh' RUN.
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
      pose proof (GzCompRunCPf.gz_comp_run_bufs_c g1 [] WM.ZW_FINISH WK2) as RL.
      specialize (RL ltac:(cbv; split; discriminate) SZ).
      specialize (RL ltac:(intros a _; rewrite AV1; split; [lia| split; [exact (GzCompRunCPf.zlen_nn [])|
                             first [constructor| reflexivity| exact I| (red; constructor)| (unfold WM.byte_list; constructor)]]])
                     (fun _ => eq_refl)).
      destruct (RL (ZH.gs0 d) SW)
        as (a & gh2 & es & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & (WRc & WRw & AVr & _ & _ & (_ & _ & HVr))).
      cbv beta in E. rewrite RUN in E. injection E as Ea Eg. subst a.
      split; [exact (proj1 WRc)|].
      split; [intros WW; exact (proj1 (WRw (proj1 (GzCompRunPf.dl_finish 0 g (or_introl eq_refl) WW))))|].
      split; [exact AVr| exact HVr]. }
     
    apply (comp_tailU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y1 y5 y6 y7 (wz 4) y11 y12 y13 y14 y15 y16 y17 y19 (wz 0)
             y21 y22 y23 y24 y25 y28 y29 y30 y31 F fc fc m m2 j st d d LB LBL LBL p g g1 WM.ZW_FINISH [] lo B);
      [cbv; split; discriminate| exact WH| exact PRE| exact RP2| exact IBK| | | reflexivity| reflexivity| reflexivity| | exact FR2|
       exact ST2| exact WH2| apply Permutation_refl| reflexivity| | | exact SZ| exact DR| reflexivity| | | | exact RR].
    - intros x e H. left. exact H.
    - intros x e k H1 H2 H3. exact (BMAP_IN _ _ _ _ H3).
    - symmetry. exact (ZK.zexit_gs0 d).
    - intros b s E. exists s. exact E.
    - intros q0 E. exists q0. exact E.
    - intros a _ HAV. exfalso. rewrite AV1 in HAV. clear - HAV. lia.
    - intros _. reflexivity.
    - exact GP0.
  Qed.

  

  Lemma comp_body_finrecU :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (j : list byte) (st : PState) (d : DS) (LB LBL : list block)
           (p : Z) (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z),
      0 <= flush <= 5 ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B -> lo <= bv_unsigned sp - 96 - D ->
      CD.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_finish g <> 0 ->
      (flush <> WM.ZW_FINISH \/ GS.gz_avail_in g <> 0) ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
         0 < a /\ GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g)
         /\ (forall x, a <= x < a + GS.gz_avail_in g -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14 y15 y16 y17
                 (wz flush) y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_ec) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 j st d LB LBL p g flush ext lo B FLR WH PRE ROOM HO SZ DR FN NS RX1 RX2 GP0.
    set (g' := GS.gz_set_avail_in 0 (GS.gz_set_finish 0 g)).
     
    set (M1 := fun _ : ZH.gzhooks ZH.zgS =>
                 WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m
                   g' [] WM.ZW_FINISH).
    set (M2 := fun (rf : Z * GS.gzst * list Z) (_ : ZH.gzhooks ZH.zgS) =>
                 let '(r1, g1, _) := rf in
                 if r1 =? -1 then ZIface.sret (-1, GS.gz_set_avail_in (GS.gz_avail_in g) g1, ext)
                 else WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                        StrError.strerror_m (GS.gz_set_avail_in (GS.gz_avail_in g) g1) ext flush).
    assert (NSb : (GS.gz_avail_in g =? 0) && (flush =? WM.ZW_FINISH) = false).
    { destruct NS as [H|H].
      - rewrite (proj2 (Z.eqb_neq _ _) H). apply andb_false_r.
      - rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. }
    replace (GW.gz_comp_z g ext flush d)
      with (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (M1 hk) (fun a => M2 a hk)) d).
    2: { unfold GW.gz_comp_z. symmetry. apply zliftS_ext_gs0.
         exact (FinMX.comp_x_finN g ext flush (ZH.gs0 d) SZ DR FN NSb). }
     
    pose proof WH as (MD & REP & HV & (WK & NIc) & HIN).
    pose proof WK as (WC & WX).
    pose proof WC as (MDW & W1 & W2 & DRo & SKw & AG0 & RS & FNo & Z0 & ZN).
    assert (FN1 : GS.gz_finish g = 1) by (destruct FNo as [H|H]; [contradiction| exact H]).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
    assert (WC' : WR.gz_wokwc g') by exact (conj (wokc_fa0 g WC SZ) WX).
     
    destruct (FinMN.nest_run g' (ZH.gs0 d) WC' SZ eq_refl SW)
      as (r1 & G1 & e1 & gh1 & es & E1x & L1 & S1 & C1 & SW1 & P1 & CR1 & RR1 & WW1).
    assert (E1 : M1 (ZH.hooksS ZHooksD.G0) (ZH.gs0 d) = Prog.MRet ((r1, G1, e1), gh1)).
    { unfold M1. rewrite <- (FinMX.comp_x_tail g' [] WM.ZW_FINISH (ZH.gs0 d) SZ DR eq_refl). exact E1x. }
     
    pose proof HO as (MU1 & WM1 & MI1 & ST1 & FR1).
    destruct (@CD.comp_rfcells gz_defrep gz_infrep m _ p g REP MDW) as (_ & C108).
    destruct (@CD.comp_fields gz_defrep gz_infrep m _ p g REP) as (_ & _ & C144 & _).
    rewrite FN1 in C108.
    pose proof (@ATOP_hi rc) as HAH. pose proof (@ATOP_lo rc) as HAL.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (CD.comp_state_align RHEAP bmapS gz_defrep gz_infrep GZ_RHEAP_POS GZ_RHEAP_ALIGN st m d LB LBL p g HR REP HIN)
      as PA.
    assert (KP := CD.comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD HD_WRITE; lia) MU1).
    assert (KPC : forall A cs, rw_cells psegsUS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells psegsUS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree psegsUS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C108 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C108'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    assert (AVR : 0 <= GS.gz_avail_in g < 2 ^ 31).
    { pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & RG0 & _).
      unfold GS.gz_ranges in RG0.
      destruct RG0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AVu & _).
      unfold GS.gz_u32 in AVu.
      destruct (ZN SZ) as (SZW & _ & HP & _ & _).
      destruct HP as [(a & Ea)|[(A0 & _)|(q & Eq & Q0 & AP & QA)]].
      - destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|A0]; [clear - A0; lia|].
        destruct (RX1 a Ea ltac:(clear - AVu A0; lia)) as (_ & AL & _). clear - AVu AL; lia.
      - clear - A0; lia.
      - clear - Q0 AP QA W2; lia. }
     
    pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  D T 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - HD_WRITE; lia) PRE) as INIT.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK1. cbn [cells_size csize] in SK1.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK1 by (clear; lia).
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK1 ltac:(clear - LOD HD_WRITE; lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by (clear; lia).
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by (clear; lia).
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (@CD.comp_gzfp_listed_r gz_defrep gz_infrep m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
     
    assert (GPn : comp_entry_gpat0 LB (wz (bv_unsigned sp + -96)) tp (Lof d LBL) p g').
    { intros a Ea _.
      assert (KM : forall n0, GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a n0 ->
                     GC.gz_str_kept SYS_B sched_fp rclientS LB (wz (bv_unsigned sp + -96)) tp a n0).
      { intros n0 K x Hx. destruct (K x Hx) as (Kc & Kx). split; [| exact Kx].
        rewrite unsigned_lit by (clear - SPR LOD HATOP HAL HD_WRITE; lia).
        exact (GZ_RCLIENT_MONO LB LB (bv_unsigned sp) (bv_unsigned sp + -96) x Kc ltac:(lia) (fun H => H)). }
      destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|A0].
      - destruct (GP0 a Ea A0) as [->|(n0 & N0 & A1 & A2 & K & NF)]; [left; reflexivity|].
        right. exists n0. exact (conj N0 (conj A1 (conj A2 (conj (KM n0 K) NF)))).
      - destruct (RX1 a Ea ltac:(lia)) as (A1 & _ & A2 & _ & _ & _ & K & NF).
        right. exists (GS.gz_avail_in g). split; [lia|]. exact (conj A1 (conj A2 (conj (KM _ K) NF))). }
    set (av := GS.gz_avail_in g).
    set (NF := fun m' : mem =>
                 FR.munch [(p + 108, p + 112); (p + 144, p + 148)] m1 m' /\ FR.wmono psegsUS m1 m' /\ mem_inv psegsUS m'
                 /\ rw_cells psegsUS m' (p + 108) [C4 (wz 0)] /\ rw_cells psegsUS m' (p + 144) [C4 (wz 0)]).
    set (Q1 := fun (res : (Z * GS.gzst * list Z) * DS) (st' : PState) (ms' : machine_state) =>
                 exists m' : mem, NF m' /\
                   comp_c_post5 (wz CU.CP_118) (wz (bv_unsigned sp + -96)) gp tp (wz p) (wz (p + 136)) (wz flush) y19
                     (wz av) y21 y22 y23 y24 y25 s10 s11 LB LBL lo B p m' g' d res st' ms').
    assert (H1 : implM psegsUS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 M1 d) st Q1
                   (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14
                            y15 y16 y17 (wz flush) y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
                       F (wz CU.CP_ec) fc None m1 (seg_rom psegsUS))).
    { set (Pf := fun ms : machine_state => exists m' : mem,
                   ms = MS (mkR (wz CU.CP_118) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz p)
                              (wz 4) y12 y13 y14 y15 y16 y17 (wz flush) y19 (wz av) y21 y22 y23 y24 y25 s10 s11 y28 y29 y30
                              y31)
                           F (wz AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS) /\ NF m').
      apply (implM_evt psegsUS _ _ _ Pf).
      - apply (CU.cp_finrec _ p 1 flush av m1 F fc);
          [clear - PA; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact FLR| exact AVR|
           destruct NS as [H|H]; [left; exact H| right; exact H]| exact MI1| exact C108'| exact C144'|].
        intros m' MU' WM' MI' D108 D144. apply evt_done. exists m'. split; [reflexivity|].
        exact (conj MU' (conj WM' (conj MI' (conj D108 D144)))).
      - intros ms' (m' & -> & NFm). pose proof NFm as (MU' & WM' & MI' & D108 & D144).
         
        assert (WH1 := comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP).
        assert (AGf : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
                        m' (wa a) = m1 (wa a)).
        { intros a Ha N1 N2. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
          exact (munch2_agree _ _ _ _ m1 m' MU' a ltac:(clear - Hb HAH; lia) N1 N2). }
        assert (WH' := comp_whandle_c_fa0 m1 m' d LBL p g WH1 SZ WM' AGf D108 D144).
         
        assert (SUB : FR.sub_fp [(p + 108, p + 112); (p + 144, p + 148)] [(p + 8, p + 172)]).
        { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _).
          split; [clear - Hx; lia| split; [clear - Hx; lia| exact I]]. }
        destruct (comp_hstore ra sp tp fc fc m st d LB LBL lo B X p
                    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 m' d
                    PRE RP1 XIN XSB (proj1 PB) (proj2 PB) FR1 eq_refl ST1 (FR.munch_weaken _ _ m1 m' SUB MU') WM' MI')
          as (RP2 & FR2 & ST2).
         
        pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                      GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                      GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 (D + 96) T D T 96
                      m st d LB LBL ra (wz CU.CP_118) sp tp fc lo B X st d m' LBL fc) as CP1.
        specialize (CP1 ltac:(clear; lia) eq_refl ltac:(clear - HD_WRITE; lia) ltac:(clear; lia) ltac:(clear; lia)
                      (cpre_deeper m st d LB LBL ra sp tp fc lo B 96 PRE ltac:(clear; lia) ltac:(clear - ROOM; lia)) RP2 XIN
                      eq_refl eq_refl eq_refl
                      ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia); exact ST2)
                      ltac:(unfold CU.CP_118; rewrite unsigned_lit by (clear; lia); reflexivity)).
        replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in CP1 by (clear; lia).
         
        replace (ZH.zliftS raw_malloc raw_free ZHooksD.G0 M1 d) with (GW.gz_comp_z g' [] WM.ZW_FINISH d).
        2: { unfold GW.gz_comp_z. apply zliftS_ext_gs0. unfold M1.
             exact (FinMX.comp_x_tail g' [] WM.ZW_FINISH (ZH.gs0 d) SZ DR eq_refl). }
        eapply implM_mono.
        + apply (comp_call_fin0U (wz CU.CP_118) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz p)
                   (wz 4) y12 y13 y14 y15 y16 y17 (wz flush) y19 (wz av) y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31
                   F fc m' st d LB LBL p g' lo B);
            [rewrite unsigned_lit by (clear - PB HAH; lia); reflexivity| reflexivity| exact WH'| exact CP1| exact SZ|
             exact DR| reflexivity| reflexivity| exact GPn].
        + intros res st' ms'' HQ. exists m'. exact (conj NFm HQ). }
     
    pose proof CR1 as (Es & Ez & Ew & Ei & Ek & Ed & Av & Nx & Er & Ep & Eh).
    assert (NX1 : GS.gz_next_in G1 = GS.gz_next_in g) by exact (Nx eq_refl).
    set (G1r := GS.gz_set_avail_in av G1).
    assert (U32 : GS.gz_u32 av).
    { pose proof REP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & RG0 & _).
      unfold GS.gz_ranges in RG0.
      destruct RG0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AVu & _). exact AVu. }
    

    assert (COMMON : forall (d1 : DS) (sx : PState) (ms1 : machine_state), Q1 ((r1, G1, e1), d1) sx ms1 ->
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m'' : mem)
             (LBL' : list block),
        ms1 = MS (mkR (wz CU.CP_118) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136)) (wz r1) a1 a2 a3 a4
                      a5 a6 a7 (wz flush) y19 (wz av) y21 y22 y23 y24 y25 s10 s11 t3 t4 t5 t6)
                 F' (wz CU.CP_118) fc' None m'' (seg_rom psegsUS)
        /\ mem_inv psegsUS m'' /\ rw_cells psegsUS m'' (p + 144) [C4 (wz (GS.gz_avail_in G1))]
        /\ GC.gz_bkeep d d1 LBL (GSP.gzfp (Lof d LBL) p g) /\ GC.gz_lkeep bmapS d d1 LBL LBL'
        /\ GW.gz_bufkeep (Lof d LBL) (Lof d1 LBL') g G1r
        /\ forall m3 : mem, FR.munch [(p + 144, p + 148)] m'' m3 -> FR.wmono psegsUS m'' m3 -> mem_inv psegsUS m3 ->
             rw_cells psegsUS m3 (p + 144) [C4 (wz av)] ->
             cpost sp tp LB LBL X lo m sx d1 m3 LBL' fc' B
             /\ rw_cells psegsUS m3 (bv_unsigned sp + -96)
                  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
             /\ stk psegsUS m3 lo (bv_unsigned sp + -96)
             /\ CD.comp_ibk (Lof d LBL) g m m3
             /\ GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m3 d1 LBL' p G1r
             /\ (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
                 GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m3 d1 LBL' p G1r)).
    { intros d1 sx ms1 (m' & NFm & HQ). pose proof NFm as (MU' & WM' & MI' & D108 & D144).
      unfold comp_c_post5, CD.comp_c_post5, GW.gz_w_post in HQ.
      destruct HQ as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m'' & LBL' & EMS & CP
                      & BK & LK & HP).
      destruct HP as (WH2 & BUFK & WSTR & _ & _ & IBK2).
      pose proof WH2 as (MD2 & REP2 & HV2 & (WK2 & NIc2) & HIN2).
      destruct (@CD.comp_fields gz_defrep gz_infrep m'' _ p G1 REP2) as (_ & _ & C144b & _).
      pose proof CP as ((MI2 & STK2 & _ & RH2 & _) & _).
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'', LBL'.
      split; [rewrite EMS, (ret_pc_even CU.CP_118) by (unfold CU.CP_118; first [lia| reflexivity]); reflexivity|].
      split; [exact MI2|]. split; [exact C144b|]. split; [exact BK|]. split; [exact LK|]. split; [exact BUFK|].
      intros m3 MU3 WM3 MI3 C3.
     
    assert (SUB : FR.sub_fp [(p + 108, p + 112); (p + 144, p + 148)] [(p + 8, p + 172)]).
    { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _).
      split; [clear - Hx; lia| split; [clear - Hx; lia| exact I]]. }
    destruct (comp_hstore ra sp tp fc fc m st d LB LBL lo B X p
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m1 m' d
                PRE RP1 XIN XSB (proj1 PB) (proj2 PB) FR1 eq_refl ST1 (FR.munch_weaken _ _ m1 m' SUB MU') WM' MI')
      as (RP2 & FR2 & ST2).
     
    assert (USP : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp + -96)
      by (rewrite unsigned_lit by (clear - SPR LOD HATOP HAL HD_WRITE; lia); reflexivity).
    assert (HXF : forall a, bv_unsigned sp + -96 <= a <
                    bv_unsigned sp + -96 + Z.of_nat (cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                                                                  C8 s2; C8 s1; C8 s0; C8 ra]) ->
                    ~ GSP.gzfp (Lof d LBL) p g' a /\ ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. change (Z.of_nat (cells_size [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                                  C8 s0; C8 ra])) with 96 in Ha.
      split.
      - intros Hf. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Hf) as Hb.
        clear - Hb Ha LOD HATOP HD_WRITE; lia.
      - exact (KIT.gzk_frame_not_xsys psegsUS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                 GZ_SCHED_BELOW D T 96 m st d LB LBL ra sp tp fc lo B ltac:(clear - HD_WRITE; lia) PRE a
                 ltac:(clear - Ha; lia)). }
    assert (FR3 : rw_cells psegsUS m'' (bv_unsigned sp + -96)
                    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      by exact (KIT.gzk_keep_frame psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                  GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (bv_unsigned sp + -96)) tp (GSP.gzfp (Lof d LBL) p g') lo m'
                  sx d1 m'' LBL' fc' B (bv_unsigned sp + -96) _ CP USP HXF FR2).
    assert (STK3 : stk psegsUS m'' (bv_unsigned sp - 96) (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m'' _ _ FR3) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by (clear; lia).
      replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia). exact SK. }
    rewrite USP in STK2.
     
    assert (CPw : cpost (wz (bv_unsigned sp - 96)) tp LB LBL (GSP.gzfp (Lof d LBL) p g') lo m' sx d1 m'' LBL' fc' B).
    { replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by (clear; lia). exact CP. }
    pose proof (@KIT.gzk_inv_extend rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                  D T 96 m st d LB LBL ra sp tp fc lo B X (GSP.gzfp (Lof d LBL) p g')
                  st d m' LBL fc sx d1 m'' LBL' fc' ltac:(clear - HD_WRITE; lia) PRE RP2 XIN
                  (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st (LB ++ LBL) m tp X HR HTP XIN) eq_refl eq_refl eq_refl CPw
                  STK3) as RP3.
    assert (RP4 : cpost sp tp LB LBL X lo m sx d1 m'' LBL' fc' B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ GSP.gzfp (Lof d LBL) p g' a) X lo m sx d1 m'' LBL' fc' B RP3).
      intros x [H|H]; exact H. }
     
    assert (XIN1 : forall a, p <= a < p + 248 -> GC.gz_in_blks (LB ++ LBL') a).
    { intros a Ha.
      pose proof REP2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (k & Lk & Ak & Sk) & _).
      destruct HIN2 as (_ & HINB & _). destruct (HINB (GS.gz_self G1) (or_introl eq_refl)) as (k' & Lk' & Ik').
      rewrite Lk in Lk'. injection Lk' as <-. exists k. split; [apply in_or_app; right; exact Ik'|].
      clear - Ha Ak Sk. lia. }
    assert (SUB2 : FR.sub_fp [(p + 144, p + 148)] [(p + 8, p + 172)]).
    { intros x Hx. cbn [FR.outside] in Hx |- *. destruct Hx as (Hx & _). split; [clear - Hx; lia| exact I]. }
    destruct (comp_hstore2 ra sp tp fc fc' m st d LB LBL LBL' lo B X p
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m'' m3 d1 sx
                PRE RP4 XIN XSB XIN1 (proj1 PB) (proj2 PB) FR3 eq_refl STK2 (FR.munch_weaken _ _ m'' m3 SUB2 MU3) WM3 MI3)
      as (RP5 & FR5 & ST5).
     
    assert (IBK : CD.comp_ibk (Lof d LBL) g m m3).
    { intros b s k a Ein Lk Ha.
      destruct (@CD.comp_inblk rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW st m _ LB LBL p g b s k HR REP HIN Ein Lk)
        as (_ & _ & KA0 & KAB & APk & _).
      rewrite (munch1_agree _ _ m'' m3 MU3 a ltac:(clear - Ha KA0 KAB HAH; lia) ltac:(clear - Ha APk; lia)).
      rewrite (IBK2 b s k a Ein Lk Ha).
      rewrite (munch2_agree _ _ _ _ m1 m' MU' a ltac:(clear - Ha KA0 KAB HAH; lia) ltac:(clear - Ha APk; lia)
                 ltac:(clear - Ha APk; lia)).
      apply KP. clear - Ha KA0 KAB. lia. }
     
    assert (AG3 : forall a, GSP.gzfp (Lof d1 LBL') p G1 a -> ~ (p + 144 <= a < p + 148) -> m3 (wa a) = m'' (wa a)).
    { intros a Ha Hn. pose proof (comp_gzfp_below_r sx m'' _ LB LBL' p G1 a RH2 REP2 HIN2 Ha) as Hb.
      exact (munch1_agree _ _ m'' m3 MU3 a ltac:(clear - Hb HAH; lia) Hn). }
    assert (BOKF : forall b s k, GS.gz_in G1 = Some (b, s) -> Lof d1 LBL' b = Some k ->
                     GSP.buf_ok psegsUS m3 (Lof d1 LBL') (GS.gz_in G1) (blk_addr k) (fst (GS.gz_in_live g))
                       (snd (GS.gz_in_live g))).
    { intros b s k EinG1 Lk'.
      assert (EinG : GS.gz_in g = Some (b, s)).
      { change (GS.gz_in g') with (GS.gz_in g) in Ei. rewrite <- Ei. exact EinG1. }
      destruct (proj1 BUFK b s EinG) as (s1' & _ & LL).
      assert (Lk : Lof d LBL b = Some k) by (rewrite <- LL; exact Lk').
       
      pose proof REP as (par & mar & ia & oar & nxr & str & jkr & hwr & efr & rsr & fnr & nir & nor & aor & pd1r & pd2r
                         & zr1r & zr2r & BSr & CLr & LP1r & LP2r & LZ1r & LZ2r & RGr & RSr & BFr & MDr & APTr).
      assert (BUFS : GSP.gz_bufs g = true).
      { destruct (GSP.gz_bufs g) eqn:EB; [reflexivity|]. destruct (BFr eq_refl) as (EI & _). rewrite EinG in EI.
        discriminate EI. }
      destruct RSr as (_ & _ & _ & Hbuf & _). destruct (Hbuf BUFS) as (BI & _). rewrite EinG in BI.
      assert (IA : ia = blk_addr k).
      { destruct BI as ((k0 & Lk0 & Ak0 & _) & _). rewrite Lk in Lk0. injection Lk0 as <-. symmetry. exact Ak0. }
      subst ia.
      pose proof BI as ((k0 & Lk0 & _ & Sk0) & _). rewrite Lk in Lk0. injection Lk0 as <-.
      destruct (@CD.comp_inblk rc RHEAP gz_defrep gz_infrep GZ_RHEAP_BELOW st m _ LB LBL p g b s k HR REP HIN EinG Lk)
        as (_ & _ & KA0 & KAB & APk & _).
       
      pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pd1 & pd2 & zz1
                          & zz2 & BS2 & CL2 & _ & _ & _ & _ & _ & RS2 & BF2 & _ & _).
      assert (BUFS2 : GSP.gz_bufs G1 = true).
      { destruct (GSP.gz_bufs G1) eqn:EB; [reflexivity|]. destruct (BF2 eq_refl) as (EI & _). rewrite EinG1 in EI.
        discriminate EI. }
      destruct RS2 as (_ & _ & _ & Hbuf2 & _). destruct (Hbuf2 BUFS2) as (BI2 & _). rewrite EinG1 in BI2.
      destruct BI2 as ((k2 & Lk2 & Ak2 & _) & RL2 & RH2' & (j1 & j2 & CL3)).
      rewrite Lk' in Lk2. injection Lk2 as <-. subst ia2.
      pose proof (FR.stk_of_rw_cells psegsUS m'' _ _ CL3) as SK2. cbn [cells_size csize] in SK2.
      assert (SK3 : stk psegsUS m'' (blk_addr k) (blk_addr k + Z.of_nat (length s))).
      { replace (blk_addr k + Z.of_nat (length s)) with
          (blk_addr k + Z.of_nat (Z.to_nat (fst (GS.gz_in_live G1)) + (Z.to_nat (snd (GS.gz_in_live G1) - fst (GS.gz_in_live G1))
                                    + (length s - Z.to_nat (snd (GS.gz_in_live G1)) + 0))))
          by (clear - RL2 RH2'; lia).
        exact SK2. }
      assert (SK4 : stk psegsUS m3 (blk_addr k) (blk_addr k + Z.of_nat (length s))).
      { apply (FR.stk_transport_disjoint psegsUS _ m'' m3 _ _ SK3 MU3 WM3). cbn. clear - APk Sk0; lia. }
      rewrite EinG1.
      apply (buf_ok_carry m m3 (Lof d LBL) (Lof d1 LBL') b s k _ _ BI Lk Lk').
      - intros a Ha. exact (IBK b s k a EinG Lk ltac:(clear - Ha Sk0; lia)).
      - exact SK4. }
    split; [exact RP5|]. split; [exact FR5|]. split; [exact ST5|]. split; [exact IBK|].
    split; [exact (comp_whandle_c_restore m'' m3 d1 LBL' p G1 g WH2 WC SZ Ez Ew NX1 U32 WM3 AG3 C3 BOKF)|].
     
    intros WHs.
    assert (WHs1 := comp_whandle_keep st m m1 d LB LBL p g HR WHs WM1 KP).
    assert (AGf : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 108 <= a < p + 112) -> ~ (p + 144 <= a < p + 148) ->
                    m' (wa a) = m1 (wa a)).
    { intros a Ha N1 N2. pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
      exact (munch2_agree _ _ _ _ m1 m' MU' a ltac:(clear - Hb HAH; lia) N1 N2). }
    pose proof (WSTR (comp_whandle_fa0 m1 m' d LBL p g WHs1 SZ WM' AGf D108 D144)) as WHs2.
    pose proof WHs as (_ & _ & _ & ((WOK & _) & _) & _).
    exact (comp_whandle_restore m'' m3 d1 LBL' p G1 g WHs2 WOK SZ Ez Ew NX1 U32 WM3 AG3 C3 BOKF). }
    destruct (Z.eq_dec r1 (-1)) as [RE|RN].
    {  
      subst r1.
      assert (EG : gh1 = ZH.mkGS (ZH.gs_tick gh1) (DState.d_sched32 d) (DState.d_cfg d) (ZH.gs_sys gh1) (ZH.gs_errno gh1)
                           (ZH.gs_log gh1)).
      { destruct gh1. cbn in S1, C1 |- *. rewrite S1, C1. reflexivity. }
      rewrite EG in E1.
      apply (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 M1 M2 d (-1, G1, e1) _ _ _ _ (-1, G1r, ext)
               (ZH.gs_tick gh1) (ZH.gs_sys gh1) (ZH.gs_errno gh1) [] st Q1 _ _ E1 (fun l => eq_refl) H1).
      intros d1 sx ms1 HQ1.
      destruct (COMMON d1 sx ms1 HQ1) as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc'
                                          & m'' & LBL' & -> & MI2 & C144b & BK & LK & BUFK & AFT).
      replace (M2 (-1, G1, e1)) with (fun _ : ZH.gzhooks ZH.zgS => ZIface.sret (St := ZH.zgS) (-1, G1r, ext))
        by reflexivity.
      apply (proj2 (ZK.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (-1, G1r, ext) d1 sx _ _)).
      change (evt psegsUS (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d
                             ((-1, G1r, ext), d1) sx)
                (MS (mkR (wz CU.CP_118) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136)) (wz (-1)) a1 a2 a3
                         a4 a5 a6 a7 (wz flush) y19 (wz av) y21 y22 y23 y24 y25 s10 s11 t3 t4 t5 t6)
                    F' (wz CU.CP_118) fc' None m'' (seg_rom psegsUS))).
       
      apply (CU.cp_rerr _ p av (wz (GS.gz_avail_in G1)) m'' F' fc');
        [clear - PA; lia| clear - PB HAH; lia| exact AVR| exact MI2| exact C144b|].
      intros m3 MU3 WM3 MI3 C3.
      destruct (AFT m3 MU3 WM3 MI3 C3) as (RP5 & FR5 & ST5 & IBK & WH3 & WS3).
      apply (CU.cp_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m3 F' fc');
        [exact MI3| exact ST5| clear - LOD HD_WRITE; lia| exact FR5|].
      intros STF. apply evt_done.
      unfold comp_c_post5, CD.comp_c_post5, GW.gz_w_post.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m3, LBL'.
      split; [rewrite wz_unsigned; reflexivity|].
      split; [exact RP5|]. split; [exact BK|]. split; [exact LK|].
      split; [exact WH3|]. split; [exact BUFK|]. split; [exact WS3|].
      split; [change (av <= av); clear; lia|].
      split; [intros q E _; exists q; change (GS.gz_next_in G1 = GS.GpBuf q); rewrite NX1; exact E|].
      exact IBK. }
     
    destruct (FinMN.nest_ok g' d r1 G1 e1 gh1 SZ DR eq_refl E1 RN) as (R0 & L0 & T0 & S0 & C0 & FG1).
    subst r1.
    assert (ES0 : es = []).
    { rewrite L0 in L1. cbn [ZH.gs_log ZH.gs0] in L1. rewrite app_nil_r in L1.
      apply (f_equal (@rev _)) in L1. rewrite rev_involutive in L1. exact (eq_sym L1). }
    subst es.
    assert (P1' : Permutation (GS.gz_blks G1) (GS.gz_blks g)) by exact P1.
    apply (FinSq.zliftS_seq0 raw_malloc raw_free psegsUS _ _ ZHooksD.G0 M1 M2 d (0, G1, e1) gh1 st Q1 _ _ E1 S0 C0 L0 H1).
    intros ms1 HQ1.
    set (dk := ZK.zexit gh1 d) in *.
    destruct (COMMON dk st ms1 HQ1) as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc'
                                        & m'' & LBL' & -> & MI2 & C144b & BK & LK & BUFK & AFT).
    assert (SZ1 : GS.gz_size G1r <> 0) by (change (GS.gz_size G1 <> 0); rewrite Ez; exact SZ).
    assert (DR1 : GS.gz_direct G1r = 0) by (change (GS.gz_direct G1 = 0); rewrite Ed; exact DR).
    replace (M2 (0, G1, e1))
      with (fun _ : ZH.gzhooks ZH.zgS => WM.gz_comp_tail (ZH.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0))
                                          StrError.strerror_m G1r ext flush) by reflexivity.
    replace (ZH.zliftS raw_malloc raw_free ZHooksD.G0
               (fun _ : ZH.gzhooks ZH.zgS => WM.gz_comp_tail (ZH.hooksS ZHooksD.G0)
                  (GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0)) StrError.strerror_m G1r ext flush) dk)
      with (GW.gz_comp_z G1r ext flush dk).
    2: { unfold GW.gz_comp_z. apply zliftS_ext_gs0. exact (FinMX.comp_x_tail G1r ext flush (ZH.gs0 dk) SZ1 DR1 FG1). }
     
    set (P3 := fun ms : machine_state => exists m3 : mem,
                 ms = MS (mkR (wz CU.CP_118) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136)) (wz 0) a1 a2
                            a3 a4 a5 a6 a7 (wz flush) (wz (-1)) (wz av) y21 y22 y23 y24 y25 s10 s11 t3 t4 t5 t6)
                         F' (wz CU.CP_124) fc' None m3 (seg_rom psegsUS)
                 /\ FR.munch [(p + 144, p + 148)] m'' m3 /\ FR.wmono psegsUS m'' m3 /\ mem_inv psegsUS m3
                 /\ rw_cells psegsUS m3 (p + 144) [C4 (wz av)]).
    apply (implM_evt psegsUS _ _ _ P3).
    { apply (CU.cp_rok _ p 0 av (wz (GS.gz_avail_in G1)) m'' F' fc');
        [clear - PA; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact AVR| exact MI2| exact C144b|].
      intros m3 MU3 WM3 MI3 C3. apply evt_done. exists m3. split; [reflexivity|].
      exact (conj MU3 (conj WM3 (conj MI3 C3))). }
    intros ms3 (m3 & -> & MU3 & WM3 & MI3 & C3).
    destruct (AFT m3 MU3 WM3 MI3 C3) as (RP5 & FR5 & ST5 & IBK & WH3 & _).
     
    apply (comp_tailU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz CU.CP_118) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz (-1)) (wz av) y21 y22 y23 y24 y25 t3 t4 t5 t6 F' fc fc' m m3 j st d dk LB LBL LBL' p g G1r flush ext lo B);
      [exact FLR| exact WH| exact PRE| exact RP5| exact IBK| exact BK| exact LK| reflexivity| reflexivity| exact T0|
       exact (zexit_ghost gh1 d)| exact FR5| exact ST5| exact WH3| exact P1'| exact Ei| | | exact SZ1| exact DR1|
       exact FG1| | | | ].
    - intros b0 s0' E. destruct (proj2 BUFK b0 s0' E) as (s1' & E1' & _). exists s1'. exact E1'.
    - intros q0 E. exists q0. change (GS.gz_next_in G1 = GS.GpBuf q0). rewrite NX1. exact E.
    - intros a E HAV. change (GS.gz_next_in G1 = GS.GpAt a) in E. rewrite NX1 in E. exact (RX1 a E HAV).
    - intros H. apply RX2. destruct H as [H|H]; [left| right; exact H].
      intros a E. apply (H a). change (GS.gz_next_in G1 = GS.GpAt a). rewrite NX1. exact E.
    - intros a E A0. change (GS.gz_next_in G1 = GS.GpAt a) in E. rewrite NX1 in E.
      destruct (GP0 a E A0) as [H|(n0 & N0 & A1 & A2 & K & NFx)]; [left; exact H|].
      right. exists n0. refine (conj N0 (conj A1 (conj A2 (conj K _)))).
      intros x Hx Hf. apply (NFx x Hx). exact (gzfp_perm _ p G1r g x P1' Es Hf).
    -  
      intros r G e gh' RUN.
      pose proof WH3 as (_ & _ & _ & (WK3 & _) & _).
      assert (HA : forall a, GS.gz_next_in G1r = GS.GpAt a ->
                 0 <= GS.gz_avail_in G1r < 2 ^ 31 /\ GS.gz_avail_in G1r <= WM.zlen ext /\ WM.byte_list ext).
      { intros a E. change (GS.gz_next_in G1 = GS.GpAt a) in E. rewrite NX1 in E.
        change (0 <= av < 2 ^ 31 /\ av <= WM.zlen ext /\ WM.byte_list ext).
        destruct (Z.eq_dec av 0) as [A0|A0].
        - rewrite (RX2 (or_intror A0)). split; [clear - AVR; lia|]. rewrite A0. split; [exact (GzCompRunCPf.zlen_nn [])|].
          first [constructor| reflexivity| exact I| (red; constructor)| (unfold WM.byte_list; constructor)].
        - destruct (RX1 a E ltac:(clear - AVR A0; lia)) as (_ & AL & _ & _ & BL & LEN & _).
          split; [clear - AVR; lia|]. split; [unfold WM.zlen; exact LEN| exact BL]. }
      assert (HE : (forall a, GS.gz_next_in G1r <> GS.GpAt a) \/ GS.gz_avail_in G1r = 0 -> ext = []).
      { intros H. apply RX2. destruct H as [H|H]; [left| right; exact H].
        intros a E. apply (H a). change (GS.gz_next_in G1 = GS.GpAt a). rewrite NX1. exact E. }
      pose proof (GzCompRunCPf.gz_comp_run_bufs_c G1r ext flush WK3 FLR SZ1 HA HE (ZH.gs0 dk) SW1) as RL.
      destruct RL as (a0 & gh2 & es2 & E2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (WRc & WRw & AVr & _ & _ & (_ & _ & HVr))).
      cbv beta in E2. rewrite RUN in E2. injection E2 as Ea _. subst a0.
      split; [exact (proj1 WRc)|].
      split.
      + intros WW.
        assert (WWg' : WR.gz_wokw g') by exact (conj (FinMN.wok_fa0 g (proj1 WW) SZ) (proj2 WW)).
        pose proof (WW1 WWg') as WG1.
        assert (WG1r : WR.gz_wokw G1r)
          by exact (conj (FinMN.wok_restore g G1 (proj1 WG1) (proj1 WW) SZ Ez Ew NX1) (proj2 WG1)).
        exact (proj1 (WRw WG1r)).
      + split; [exact AVr|]. rewrite HVr. exact Eh.
  Qed.

  

  Lemma comp_body_defl :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z) (j : list byte),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      CD.comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> 0 <= flush <= 5 -> bv_signed y18 = flush ->
      (forall a, GS.gz_next_in g = GS.GpAt a -> 0 < GS.gz_avail_in g ->
         0 < a /\ GS.gz_avail_in g < 2 ^ 31 /\ a + GS.gz_avail_in g < 2 ^ 63
         /\ bytes_at psegsUS m a (map (Z_to_bv 8) (WM.zfirst (GS.gz_avail_in g) ext)) /\ WM.byte_list ext
         /\ GS.gz_avail_in g <= Z.of_nat (length ext)
         /\ GC.gz_str_kept SYS_B sched_fp rclientS LB sp tp a (GS.gz_avail_in g)
         /\ (forall x, a <= x < a + GS.gz_avail_in g -> ~ GSP.gzfp (Lof d LBL) p g x)) ->
      ((forall a, GS.gz_next_in g <> GS.GpAt a) \/ GS.gz_avail_in g = 0 -> ext = []) ->
      comp_entry_gpat0 LB sp tp (Lof d LBL) p g ->
      (GS.gz_finish g <> 0 -> lo <= bv_unsigned sp - 96 - D) ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz 0) y11 y12 y13 y14 y15 y16 y17
                 y18 y19 y20 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_ec) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DR FLR Y18 RX1 RX2 GP0 ROOM.
    destruct (Z.eq_dec (GS.gz_finish g) 0) as [F0|F1].
    - exact (comp_body_defl_f0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21
               y22 y23 y24 y25 y28 y29 y30 y31 F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DR FLR Y18 RX1 RX2
               GP0 F0).
    - rewrite (comp_wz_flush y18 flush Y18 (proj1 FLR)).
      destruct (Z.eq_dec flush WM.ZW_FINISH) as [FF|FF];
        [destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [A0|A0]|].
      + exact (comp_body_finskipU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16
                 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F fc m m1 j st d LB LBL p g flush ext lo B
                 WH PRE HO SZ DR F1 FF A0 RX1 RX2 GP0).
      + exact (comp_body_finrecU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16
                 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F fc m m1 j st d LB LBL p g flush ext lo B
                 FLR WH PRE (ROOM F1) HO SZ DR F1 (or_intror A0) RX1 RX2 GP0).
      + exact (comp_body_finrecU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16
                 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F fc m m1 j st d LB LBL p g flush ext lo B
                 FLR WH PRE (ROOM F1) HO SZ DR F1 (or_introl FF) RX1 RX2 GP0).
  Qed.
End GzCompFinU.
