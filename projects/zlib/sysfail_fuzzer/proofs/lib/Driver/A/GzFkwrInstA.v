(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg TrampSysStmtSA RTlsA SchedRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GlobShzTopSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzPrintfFkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Section AgreeImgA.
Variables (Pr : Z -> Prop) (m m' : word -> option byte).
Hypothesis AG : DrvAgree.magree DASImg.psegsAS Pr m m'.
Hypothesis SH : forall y, 0 <= y < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> Pr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of y).

Lemma gzv_bytes_at_imgA : forall P n bs, 0 <= P -> 0 < n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI ->
  length bs = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of P) bs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at DASImg.psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of P) bs.
Proof.
  intros P n bs HP Hn HT HL B.
  apply (DrvAgree.bytes_at_magree DASImg.psegsAS Pr m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of P) bs AG B).
  intros a Ha. rewrite HL in Ha.
  destruct (GlobShzTopSA.sh_coverSA P n a HP Hn Ha) as (a0 & Ha0 & Ea). rewrite <- Ea. apply SH. lia.
Qed.

Lemma gzv_wr_at_imgA : forall P n, 0 <= P -> 0 < n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz P n)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at DASImg.psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz P n)).
Proof.
  intros P n HP Hn HT W.
  apply (DrvAgree.wr_at_magree DASImg.psegsAS Pr m m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz P n)) AG W).
  intros a Ha. destruct (GlobShzTopSA.sh_coverSA P n a HP Hn Ha) as (a0 & Ha0 & Ea). rewrite <- Ea. apply SH. lia.
Qed.

Lemma gzv_shz_imgA : forall P n, 0 <= P -> 0 < n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz DASImg.psegsAS m P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz DASImg.psegsAS m' P n.
Proof.
  intros P n HP Hn HT (r & Hr & U). exists r. split; [exact Hr|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro in *.
  apply (gzv_bytes_at_imgA P n); [exact HP| exact Hn| exact HT| | exact U].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz_pos P n HP Hn). lia.
Qed.

Lemma gzv_shz0_imgA : forall P n, 0 <= P -> 0 < n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0 DASImg.psegsAS m P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0 DASImg.psegsAS m' P n.
Proof.
  intros P n HP Hn HT U. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro in *.
  apply (gzv_bytes_at_imgA P n); [exact HP| exact Hn| exact HT| apply repeat_length| exact U].
Qed.

Lemma gzv_shw_imgA : forall P n, 0 <= P -> 0 < n -> P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw DASImg.psegsAS m P n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw DASImg.psegsAS m' P n.
Proof. intros P n HP Hn HT W. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw in *. exact (gzv_wr_at_imgA P n HP Hn HT W). Qed.
End AgreeImgA.

Local Ltac gzv_img_bound := first [ lia | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in *; lia)
                            | (vm_compute; discriminate) | (vm_compute; congruence) ].

 
Lemma gzv_glob_shz_imgA : forall (Pr : Z -> Prop) (m m' : word -> option byte),
  DrvAgree.magree DASImg.psegsAS Pr m m' ->
  (forall y, 0 <= y < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI -> Pr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of y)) ->
  ArmStmtSA.glob_shzSA m -> ArmStmtSA.glob_shzSA m'.
Proof.
  intros Pr m m' AG SH (G & S & W).
  destruct G as (F & W1 & W2 & W3).
  split; [split|split].
  - apply Forall_forall. intros g Ig. cbv beta.
    pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.asan_globals_rowsA as RW. rewrite Forall_forall in F, RW.
    destruct (RW g Ig) as (R1 & R2 & R3 & R4).
    destruct (F g Ig) as [Rg|Hz]; [left; exact Rg| right].
    apply (gzv_shz_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| exact Hz].
  - split; [apply (gzv_shw_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| exact W1]|].
    split; [apply (gzv_shw_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| exact W2]|].
    apply (gzv_shw_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| exact W3].
  - unfold ArmStmtSA.glob_stat_shzSA in *.
    destruct S as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & strerror_table).
    unfold DASImg.PAEF_BLOCK, DASImg.PAEF_EXT, DASImg.PAEF_EXT_MAX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.RERRNO_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
    repeat match goal with |- _ /\ _ => split end;
      first [ apply (gzv_shz_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| assumption]
            | apply (gzv_shz0_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| assumption] ].
  - unfold ArmStmtSA.A_DSLC_LO, ArmStmtSA.A_DSLC_HI in *.
    apply (gzv_shw_imgA Pr m m' AG SH); [gzv_img_bound| gzv_img_bound| gzv_img_bound| exact W].
Qed.

Section FkwrA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  

  Definition gzv_fk_safeA (sp a : Z) : Prop :=
    a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= a /\ sp <= a)
    \/ (exists y, (0 <= y < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= y < 2 ^ 47) /\ a = AsanEmbed.shad y).

  Lemma gzv_fk_outsideA : forall L RNG s LBs m lo sp W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + GzCallA.GZA_PAGE <= lo ->
    GzPrintfFkA.gz_fk_okA L lo sp W -> forall a, gzv_fk_safeA sp a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof.
    intros L RNG s LBs m lo sp W H LA WR a SA. pose proof (@GzCallInstSA.gzc_img_below rc) as IB.
    assert (IP : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_layout AI L RNG s LBs m H) as (_ & _ & _ & _ & _ & _ & FL1 & FL2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_fakez AI L RNG s LBs m H) as FZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.sclr in FZ.
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_range rc) as AR. assert (T47 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_MAX <= 2 ^ 47) by (vm_compute; discriminate).
    assert (SHI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB) by (vm_compute; discriminate).
    assert (FA8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L mod 8 = 0).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake. replace (4096 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 406%nat) with ((512 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_V L 406%nat) * 8) by lia.
      apply Z.mod_mul. discriminate. }
    unfold GzCallA.GZA_PAGE in LA. unfold GzPrintfFkA.gz_fk_okA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in WR.
    induction WR as [|iv W' OK WR' IH]; [exact I|]. destruct iv as [l h]. cbn [fst snd] in OK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. split; [|exact IH].
    destruct OK as [[O1 O2] | [[O1 O2] | [O1 O2]]].
    - destruct SA as [SA | [SA | (y & Hy & ->)]]; [lia | lia |].
      pose proof (@GzCallInstSA.gzc_shad_below rc y ltac:(lia)). lia.
    - destruct SA as [SA | [SA | (y & Hy & ->)]]; [lia | lia |].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.shad_in_band y ltac:(lia)) as SB. lia.
    - rewrite !GzCallInstSA.gzc_shadow_of_shad in O1, O2.
      unfold AsanEmbed.shad in O1, O2. rewrite !Z.shiftr_div_pow2 in O1, O2 by lia. change (2 ^ 3) with 8 in O1, O2.
      destruct SA as [SA | [SA | (y & Hy & ->)]].
      + assert (E : AsanEmbed.ASHOFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB) by reflexivity. Z.div_mod_to_equations. lia.
      + pose proof (@GzCallInstSA.gzc_shad_below rc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + 11571200) ltac:(lia)) as SBF.
        unfold AsanEmbed.shad in SBF. rewrite Z.shiftr_div_pow2 in SBF by lia. change (2 ^ 3) with 8 in SBF.
        Z.div_mod_to_equations. lia.
      + unfold AsanEmbed.shad. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        destruct Hy as [Hy | Hy]; Z.div_mod_to_equations; lia.
  Qed.

  Lemma gzv_fk_magreeA : forall L RNG s LBs m m' lo sp W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + GzCallA.GZA_PAGE <= lo -> GzPrintfFkA.gz_fk_okA L lo sp W ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono GzCallInstSA.gzc_psegsA m m' ->
    DrvAgree.magree GzCallInstSA.gzc_psegsA (gzv_fk_safeA sp) m m'.
  Proof.
    intros L RNG s LBs m m' lo sp W H LA WR MU WM a Ha SA.
    exact (DrvAgree.magree_of_munch _ W m m' MU WM a Ha (gzv_fk_outsideA L RNG s LBs m lo sp W H LA WR a SA)).
  Qed.

  Lemma gzv_rauxv_fkwrA : GzPrintfFkA.GZA_RAUXV_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_rauxv_okA.
  Proof.
    unfold GzPrintfFkA.GZA_RAUXV_FKWR. intros L RNG s LBs m m' lo sp W B H HH LA S47 SB MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.RTlsA.rauxv_okA in *. destruct H as (av & vs & r & rnd & H1 & H2 & H3 & H4).
    exists av, vs, r, rnd.
    split; [|split; [|split; [|exact H4]]].
    - refine (DrvAgree.rw_cells_magree _ _ m m' _ _ MG H1 _). intros a Ha. left.
      match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate) end. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H2 _). intros a Ha. right. left. lia.
    - refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG H3 _). intros a Ha. right. left. lia.
  Qed.

  Lemma gzv_sched_fkwrA : GzPrintfFkA.GZA_SCHED_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_sched_repA.
  Proof.
    unfold GzPrintfFkA.GZA_SCHED_FKWR. intros L RNG s LBs m m' lo sp W d H HH LA S47 MU WM WR.
    refine (SchedRepSA.sched_repSA_magree _ m m' d (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. left. unfold SchedRepSA.sched_fpSA in Ha.
    destruct Ha as [Ha|Ha];
      (match type of Ha with _ <= _ < ?Bd => assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate) end; lia).
  Qed.

  Lemma gzv_sys_fkwrA : GzPrintfFkA.GZA_SYS_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_sys_cellsA.
  Proof.
    unfold GzPrintfFkA.GZA_SYS_FKWR. intros L RNG s LBs m m' lo sp W z H HH LA S47 MU WM WR.
    assert (SE : TrampSysStmt.SYS_END AddrAS.d_fabsent <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    refine (SysCellsP.sys_cells_magree _ _ _ m m' z (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros a Ha. left. lia.
  Qed.

  Lemma gzv_errno_fkwrA : GzPrintfFkA.GZA_ERRNO_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA.
  Proof.
    unfold GzPrintfFkA.GZA_ERRNO_FKWR. intros L RNG s LBs m m' lo sp W tp errv H HH LA S47 TP MU WM WR. subst tp.
    assert (TU : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) + (-164) + 4 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    cbv beta in *.
    remember (bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP)) as E eqn:HE. clear HE.
    refine (DrvAgree.rw_cells_magree _ _ m m' _ _ (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) H _).
    intros a Ha. left. cbn in Ha. lia.
  Qed.

  Lemma gzv_rt_fkwrA : GzPrintfFkA.GZA_RT_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_rt_cellsA.
  Proof.
    unfold GzPrintfFkA.GZA_RT_FKWR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (gzv_fk_outsideA L RNG s LBs m lo sp W HH LA WR) as OUT.
    assert (AO : MemRel.agree_out (GzCallInstSA.gzc_fr W) m m').
    { intros x NI. apply MU. apply GzCallInstSA.gzc_fr_outside. exact NI. }
    destruct H as (H & cnt & HB). split; [|exists cnt].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_asan_mem, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shbase_ok, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.uar_on in *.
      destruct H as ((S1 & S2) & U & G & (C1 & C2 & C3 & C4) & (L1 & L2)).
      refine (conj (conj _ _) (conj _ (conj _ (conj (conj _ (conj _ (conj _ _))) (conj _ _))))).
      1-4, 9-10: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
                  let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha; left;
                  match type of Ha with _ <= _ < ?Bd =>
                    let HB := fresh "HB" in assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
      all: (eapply MemRel.cell_agree_out; [exact AO | | | | eassumption];
            [ let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply GzCallInstSA.gzc_outside_fr; apply OUT; left;
              match type of Hx with _ <= _ < ?Bd =>
                let HB := fresh "HB" in assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate); lia end
            | vm_compute; discriminate | vm_compute; discriminate ]).
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StrErrorStmtSA.strerror_cellsSA in HB |- *. destruct HB as (B1 & B2 & B3 & B4).
      refine (conj _ (conj _ (conj _ B4))).
      all: (eapply (DrvAgree.rw_cells_magree _ _ m m'); [exact MG | eassumption |];
            let a := fresh "a" in let Ha := fresh "Ha" in intros a Ha;
            left; match type of Ha with _ <= _ < ?Bd =>
              let HB := fresh "HB" in assert (HB : Bd <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate); lia end).
  Qed.

  Lemma gzv_glob_fkwrA : GzPrintfFkA.GZA_GLOB_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_glob_shzA.
  Proof.
    unfold GzPrintfFkA.GZA_GLOB_FKWR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    refine (gzv_glob_shz_imgA (gzv_fk_safeA sp) m m' (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) _ H).
    intros y Hy. right. right. exists y. split; [left; exact Hy | apply GzCallInstSA.gzc_shadow_of_shad].
  Qed.

  Lemma gzv_stksh_fkwrA : GzPrintfFkA.GZA_STKSH_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Proof.
    unfold GzPrintfFkA.GZA_STKSH_FKWR. intros L RNG s LBs m m' lo sp W D SZ SW HH LA S47 LD MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    pose proof (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP_lo rc) as ALO. unfold GzCallA.GZA_PAGE in LA.
    split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StackA.stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro in *.
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG SZ _). intros a Ha. right. right.
      rewrite repeat_length in Ha.
      exists (8 * (a - AsanEmbed.ASHOFF)). split; [right|symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.shad_unshad].
      assert (E : AsanEmbed.ASHOFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB) by reflexivity.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
      Z.div_mod_to_equations. lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.stk_shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw in *. destruct SW as (W0 & W1 & Wr).
      split; [exact W0|]. split; [exact W1|].
      intros i Hi. apply WM. apply Wr. exact Hi.
  Qed.

  Lemma gzv_locale_fkwrA : GzPrintfFkA.GZA_LOCALE_FKWR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) GzCallInstSA.gzc_RATPA.
  Proof.
    unfold GzPrintfFkA.GZA_LOCALE_FKWR. intros L RNG s LBs m m' lo sp W H HH LA S47 MU WM WR.
    pose proof (gzv_fk_magreeA L RNG s LBs m m' lo sp W HH LA WR MU WM) as MG.
    unfold GzLocaleP.LOCALE_OK in *. destruct H as (T & Lc & c & H1 & H2 & H3).
    assert (TU : bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP) - 48 + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    remember (bv_unsigned (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP)) as E eqn:HE. clear HE.
    split; [exact T|]. exists Lc, c.
    split; [|split; [|exact H3]].
    - destruct H1 as [WF BA]. split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. left.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ WF) in Ha. cbn in Ha. lia.
    - pose proof H2 as H2'. destruct H2' as [WF BA]. pose proof BA as (B0 & B1 & _).
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ WF) in B1. cbn in B1.
      assert (L7 : bv_unsigned Lc + 40 + 7 < AddrAS.img_hi).
      { destruct (Z_lt_le_dec (bv_unsigned Lc + 40 + 7) AddrAS.img_hi) as [Q|Q]; [exact Q|]. exfalso.
        apply (H3 7 ltac:(lia)). apply DASImg.ref_seg_rom_none. right.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia. exact Q. }
      split; [exact WF|].
      refine (DrvAgree.bytes_at_magree _ _ m m' _ _ MG BA _). intros a Ha. left.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ WF) in Ha. cbn in Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI. lia.
  Qed.
End FkwrA.
