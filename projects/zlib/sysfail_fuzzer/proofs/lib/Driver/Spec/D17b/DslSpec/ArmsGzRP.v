(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ModelOKD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import OldShims.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import NodesEvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require OpenSafeR DecodeR2.
Import DecodeR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzqS GzqM GzOIPre GzRunNoWf GzRunS GzWriteRun GzPut_m
  GzPutRun GzPutRunPf GzWriteTotPf GzWriteTotWPf GzqRun GzCloseM GzCloseRunS GzCloseRunNoWf GzCloseRunNoWfPf GzCloseOI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS GzPutArmsS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLiftSRT.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Ltac pctx := pose proof RXP_get as HXget; pose proof RXP_set as HXset; pose proof RXP_perm as HXperm;
  pose proof sub1 as Hsub; pose proof same1 as Hsame; pose proof io1 as Hio.

 
 
 
 
Lemma reqs0_of_runL_nowf {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R :
  GzRunNoWf.gz_runL_nowf n j garb m own R -> ZLiftSRT.gz_reqs0S garb m.
Proof.
  intros H gh a gh' L E. destruct (H gh) as (a2 & gh2 & es & E2 & LG & _ & _ & _ & _ & _ & Q & _ & _).
  rewrite E in E2. injection E2 as <- <-. rewrite LG, L, app_nil_r. apply Forall_rev.
  exact (Forall_impl _ ZLiftSRT.req0_of_okT Q).
Qed.
 
Lemma reqs0_of_runS_nowf {A} n j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R :
  GzRunNoWf.gz_runS_nowf n j garb m own R -> ZLiftSRT.gz_reqs0S garb m.
Proof.
  intros H gh a gh' L E. destruct (H gh L) as (a2 & gh2 & E2 & _ & _ & _ & _ & _ & Q & _ & _).
  rewrite E in E2. injection E2 as <- <-. exact (Forall_impl _ ZLiftSRT.req0_of_okT Q).
Qed.

 
Lemma reqs0_putc : forall g a c, (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzPut_m.gzputc_m hk g a c).
Proof.
  intros g a c HW. apply ZLiftSRT.gz_reqs0S_of_totalS.
  exact (GzPutRunPf.gzputc_total GzWriteTotPf.gz_zero_tot GzWriteTotWPf.gz_write_tot g a c HW).
Qed.

 
Lemma reqs0_lseek : forall garb g, ZLiftSRT.gz_reqs0S garb
  (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1) (fun o => ZIface.sret (GzqS.gzoffset_m g o))).
Proof.
  intros garb g gh a gh' L E. cbv [ZIface.sbind ZIface.sret ZHooksS.hooksS ZHooksS.gh_lseek ZHooksS.sys_step] in E.
  destruct (SysState.sys_lseek (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) (GzStateS.gz_fd g) 0 1) as [[r e'] s'].
  injection E as <- <-. cbn. rewrite L. constructor.
Qed.

 
Lemma reqs0_clearerr : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g).
Proof.
  intros g HG. pose proof (proj2 (proj2 (proj1 (OIdef.OI_D_gz g) HG))) as MSG.
  exact (reqs0_of_runL_nowf _ _ _ _ _ _ (GzqRun.gzclearerr_run_nowf ZHooksD.G0 g (GzStateS.gz_blks g) MSG (Permutation_refl _))).
Qed.



Lemma reqs0_close : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzCloseM.gzclose_m hk g).
Proof.
  intros g HG.
  exact (reqs0_of_runS_nowf _ _ _ _ _ _ (GzCloseRunNoWfPf.gzclose_run_nowf_pf g (GzCloseOI.gzclose_ok_of_OI_D g HG))).
Qed.
Lemma reqs0_close_r : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) -> (GzStateS.gz_mode g =? GzStateS.GZ_READ) = true ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzCloseM.gzclose_r_m hk g).
Proof.
  intros g HG MR gh a gh' L E. apply (reqs0_close g HG gh a gh' L). unfold GzCloseM.gzclose_m. rewrite MR. exact E.
Qed.
Lemma reqs0_close_w : forall g, OIdef.OI_D (DslZlibS.ZO_gz g) -> (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false ->
  (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) = true ->
  ZLiftSRT.gz_reqs0S ZHooksD.G0 (fun hk => GzCloseM.gzclose_w_m hk g).
Proof.
  intros g HG MR MW gh a gh' L E. apply (reqs0_close g HG gh a gh' L). unfold GzCloseM.gzclose_m. rewrite MR, MW. exact E.
Qed.

 
 
 
Lemma hget_oiP (E : list (bptr * bptr * Z)) (w : dstate (bptr * bptr) zt zobj) : OKH (d_h w) ->
  RSimD.RSDat (CAP:=CAPP) nstep nstep PhiP PhiP RXP E w (dsl_hget (St:=PState) (ptr:=bptr) Lz K_GZ) (dsl_hget Lz K_GZ)
    (fun w' a1 a2 => a1 = a2 /\ match a1 with Some (_, e) => GzOIPre.oiE e | None => True end).
Proof.
  intros HO. eapply RSDat_post.
  - exact (dsl_hget_Rk (LROOM:=LROOMP) nstep nstep PhiP PhiP RXP Lz K_GZ 0 E w GzOIPre.oiE (GzOIPre.oiE_OKH _ HO)
             GzOIPre.oiE_empty I).
  - intros w' a1 a2 (-> & _ & Ha). split; [reflexivity| exact Ha].
Qed.

Lemma gzq_handle_oiP (E : list (bptr * bptr * Z)) (w : dstate (bptr * bptr) zt zobj) : OKH (d_h w) ->
  RSimD.RSDat (CAP:=CAPP) nstep nstep PhiP PhiP RXP E w (@ArmsGzqS.gzq_handle PState bptr) (@ArmsGzqS.gzq_handle PState bptr)
    (fun w' a1 a2 => a1 = a2 /\ match a1 with Some (_, _, g) => OIdef.OI_D (DslZlibS.ZO_gz g) | None => True end).
Proof.
  intros HO. unfold ArmsGzqS.gzq_handle. eapply RSDat_bind; [exact (hget_oiP E w HO)|].
  intros w' a1 a2 (<- & Ha). destruct a1 as [[slot e]|].
  - destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|]; cbv beta iota;
      apply RSDat_retg; split; try reflexivity; try exact I.
    exact (GzOIPre.OI_D_of_oiE e g Hp Ha).
  - cbv beta iota. apply RSDat_retg. split; [reflexivity| exact I].
Qed.

 
Ltac atomL := idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ _) (ZHooksS.zliftS _ _ _ _) _ =>
      refine (ZLiftSRT.zliftS_RPT _ _ _ _ _);
      first [ eapply reqs0_putc | eapply reqs0_lseek | eapply reqs0_clearerr | eapply reqs0_close_r | eapply reqs0_close_w
            | eapply reqs0_close ]; eassumption
  | |- RSDat _ _ _ _ _ _ _ (ZArmsGen.hstore _ _ _ _) (ZArmsGen.hstore _ _ _ _) _ => unfold ZArmsGen.hstore; gropen
  | |- RSDat _ _ _ _ _ _ _ (GzPutArmsS.gz_hstore _ _ _ _) (GzPutArmsS.gz_hstore _ _ _ _) _ =>
      unfold GzPutArmsS.gz_hstore; gropen
  | |- _ => gratom_prim
  end.

 
Theorem armP_52 : RSDPo (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps) (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
Proof.
  intros E w _. pctx.
  unfold ArmsGzqS.op_gz_tell, ArmsGzqS.gzq_handle. grchain_with gratom_prim.
Qed.

 
Theorem armP_54 : RSDPo (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps) (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
Proof.
  intros E w _. pctx.
  unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle. grchain_with gratom_prim.
Qed.

 
Theorem armP_57 : RSDPo (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps) (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).
Proof.
  intros E w _. pctx.
  unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle. grchain_with gratom_prim.
Qed.

 
Theorem armP_53 :
  RSDPo (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w _. pctx.
  unfold ArmsGzqS.op_gz_offset, ArmsGzqS.gzq_handle. grchain_with atomL.
Qed.

 
Theorem armP_56 :
  RSDPo (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w HO. pctx. unfold ArmsGzqS.op_gz_clearerr.
  eapply RSDat_bind; [exact (gzq_handle_oiP E w HO)|].
  intros w1 h h' (<- & HG). destruct h as [[[slot n] g]|]; cbv beta iota; grchain_with atomL.
Qed.

 
Theorem armP_46 :
  RSDPo (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w HO. pctx. unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of.
  eapply RSDat_bind; [exact (hget_oiP E w HO)|].
  intros w1 a1 a2 (<- & Ha). destruct a1 as [[slot e]|]; [| solve [cbv beta iota; grchain_with gratom_prim]].
  destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|];
    try solve [cbv beta iota; grchain_with gratom_prim].
  pose proof (GzOIPre.gz_wokw_of_OI_D g (GzOIPre.OI_D_of_oiE e g Hp Ha)) as HW.
  cbv beta iota. grchain_with atomL.
Qed.

 
Theorem armP_58 :
  RSDPo (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w HO. pctx. unfold GzCloseArmS.op_gz_close.
  eapply RSDat_bind; [exact (hget_oiP E w HO)|].
  intros w1 a1 a2 (<- & Ha). destruct a1 as [[slot e]|]; [| solve [cbv beta iota; grchain_with gratom_prim]].
  destruct (h_p e) as [o|] eqn:Hp; [destruct o as [bs|bs|z ds|z st|g|fd]|];
    try solve [cbv beta iota; grchain_with gratom_prim].
  pose proof (GzOIPre.OI_D_of_oiE e g Hp Ha) as HG.
  unfold GzCloseArmS.gzc_call.
  destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:HMR; destruct (GzStateS.gz_mode g =? GzStateS.GZ_WRITE) eqn:HMW.
  1: { exfalso. apply Z.eqb_eq in HMR, HMW. rewrite HMR in HMW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in HMW. lia. }
  all: cbv beta iota; grchain_with atomL.
Qed.
