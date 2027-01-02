(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS A_dikitFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA ZcStmtA ZcIInitKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplAKit DeflPremA GlobRelroA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_zallocA A_minvA ExitAS ArmKeepKitSAU ShzArithA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS HookStateAU A_i2wStmt A_i2wKitA ZiInitCellA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS A_d2wStmt ZdInitLibZcA ZdInitMidZcA0 ZdInitTopZcA1 ZdInitPostZcA A_diZcFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

Lemma zc_split2Z : forall (m : mem) pv (j0 j1 : list byte),
  rw_cells psegsAUS m pv (ZcHkStmtA.zc_strm0A j0 j1) ->
  rw_cells psegsAUS m pv [CB 48 (A_diStmtS.sl j0 0 48)]
  /\ rw_cells psegsAUS m (pv + 48) (A_diStmtS.adi_strm (A_i2wKitA.bv8 j0 48) (A_i2wKitA.bv8 j0 56) 0 0 0)
  /\ rw_cells psegsAUS m (pv + 88) [CB 24 j1]
  /\ 0 <= A_i2wKitA.bv8 j0 48 < 2 ^ 64 /\ 0 <= A_i2wKitA.bv8 j0 56 < 2 ^ 64.
Proof.
  intros m pv j0 j1 H. unfold ZcHkStmtA.zc_strm0A in H.
  apply A_i2wKitA.unglueA in H. destruct H as [HJ0 H]. apply A_i2wKitA.unglueA in H. destruct H as [HZA H].
  apply A_i2wKitA.unglueA in H. destruct H as [HZF H]. apply A_i2wKitA.unglueA in H. destruct H as [HOP HJ1].
  cbn [csize] in HZA, HZF, HOP, HJ1.
  repeat match goal with
  | Hx : context [Z.of_nat ?n] |- _ => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in Hx
  end.
  assert (L0 : length j0 = 64%nat) by (destruct HJ0 as [[[W _] _] _]; exact W).
  rewrite <- L0 in HJ0.
  pose proof (A_i2wKitA.piece_cbA m pv j0 0 48 HJ0 ltac:(rewrite L0; lia)) as C0.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv j0 48 8 HJ0 ltac:(rewrite L0; lia))) as C48.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv j0 56 8 HJ0 ltac:(rewrite L0; lia))) as C56.
  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in C0, C48, C56.
  split; [at_addr C0|].
  split.
  { unfold A_diStmtS.adi_strm.
    eapply A_i2wKitA.glueA; [at_addr C48| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply A_i2wKitA.glueA; [at_addr C56| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply A_i2wKitA.glueA; [at_addr HZA| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    eapply A_i2wKitA.glueA; [at_addr HZF| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
    at_addr HOP. }
  split; [at_addr HJ1|].
  split; apply ZcIInitKitA.bv8_range; rewrite L0; lia.
Qed.

Lemma sd_alloc_n_self0Z : forall (d : DS), sd_alloc_n d (d_alloc_n d) = d.
Proof. intros []; reflexivity. Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdEndWalkU.



Lemma d2z_errno_goodA : forall (d : DS) (level wb ml st0 : Z) (errv : word),
  Deflate.di_bad level Z_DEFLATED wb ml st0 = false ->
  ZcHkStmtAE.d2z_errnoA level wb ml st0 d errv
  = ZdInitLibZcA.zd_errbA errv (aef_bit (d_sched32 d) (sched_ext (d_cfg d))) (d_alloc_n d).
Proof.
  intros d level wb ml st0 errv DB. unfold ZcHkStmtAE.d2z_errnoA, ZdInitLibZcA.zd_errbA.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. cbv beta.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelHzU.dinit_run_r req_zc G0 (mkZCall [] 0 zstrm0) level wb ml st0 (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
  cbn [zg_log]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.has_deny_rev.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.anyd with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.anyd.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelHzU.di_log_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.anyd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelHzU.zev_of_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.ob, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdEndWalkU.oZF.
  set (bit := aef_bit (d_sched32 d) (sched_ext (d_cfg d))). set (n := d_alloc_n d).
  destruct (bit n); [reflexivity|].
  destruct (bit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.tk1 n)), (bit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.tk2 n)), (bit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.tk3 n)), (bit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.tk4 n));
    reflexivity.
Qed.

 
Lemma d2z_errno_badA : forall (d : DS) (level wb ml st0 : Z) (errv : word),
  Deflate.di_bad level Z_DEFLATED wb ml st0 = true -> ZcHkStmtAE.d2z_errnoA level wb ml st0 d errv = errv.
Proof.
  intros d level wb ml st0 errv DB. unfold ZcHkStmtAE.d2z_errnoA.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. cbv beta. unfold Deflate.deflateInit2_m. rewrite DB.
  reflexivity.
Qed.

Section Top.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis FISHZ : AFreeIshzSAU.AFREE_ISHZ AI.

  Hypothesis ACI_ERRNO : (exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A + 4 <= snd iv).

  Hypothesis ACI_RO : exists iv, In iv CI /\ fst iv <= AddrAUS.img_lo /\ (AddrAUS.seg1_lo + 0x1000) <= snd iv.

  Hypothesis HFKB : forall L RNG st LB (m : mem) c F n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.

  Lemma w1_keepZ : forall L RNG' st (LH LBc : list ablock) (m m' : mem) pv SP,
    AHEAPa L RNG' st LH m' -> amem_rng pv 112 ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LBc SP a ->
       ~ ZcHkStmtAE.writes pv a ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.trees_tab_shz m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.trees_tab_shz m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.dcfg_okA m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m'.
  Proof.
    intros L RNG' st LH LBc m m' pv SP HP PVR KP TT CK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP) as AC.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP) as HR.
    destruct ACI_RO as (jv & IJ & J1 & J2).

    assert (AGR : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges [(AddrAUS.img_lo, (AddrAUS.seg1_lo + 0x1000))] a ->
                  m' (wa (shadow_of a)) = m (wa (shadow_of a))
                  /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)).
    { intros a (iv & [<-|[]] & A1). cbn [fst snd] in A1.
      apply KP.
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - right; right; right. exists a. split.
        + right; left. exists jv. split; [exact IJ| lia].
        + symmetry. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of.
      - unfold ZcHkStmtAE.writes, PAEF_BLOCK, RERRNO_A.
        unfold amem_rng, SHB, HIGHMEM_LO in PVR. unfold shadow_of, SHB.
        rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (same_byte : forall a, AddrAUS.img_lo <= a < AddrAUS.seg1_lo + 4096 ->
      m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a bounds. refine (proj1 (AGR a _)).
      exists (AddrAUS.img_lo, AddrAUS.seg1_lo+4096). split; [left; reflexivity|exact bounds]. }
    Local Ltac tab0 old new same_byte :=  eapply (GzStateAU.shz0_agreeA psegsAUS old new); [lia|lia|eassumption|intros; apply same_byte; lia].
    Local Ltac tab old new same_byte :=  eapply (GzStateAU.shz_agreeA psegsAUS old new); [lia|eassumption|apply same_byte; lia|intros; apply same_byte; lia].
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
    split; [| split].
    - destruct TT as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & _).
      pose proof (GlobRelroA.relro_desc_shz_artA m' AC) as (DL & DD & DB).
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in DL, DD, DB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.TreesApiF6a.trees_tab_shz. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
      repeat match goal with |- _ /\ _ => split end; first [exact DL|exact DD|exact DB|tab0 m m' same_byte|tab m m' same_byte].
    - split; [exact HR|]. pose proof (GlobRelroA.cfg_shz_artA m' AC) as CF.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in CF. exact CF.
    - destruct CK as (C1 & C2 & C3).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
      repeat match goal with |- _ /\ _ => split end; tab0 m m' same_byte.
  Qed.

  Theorem deflateInit2_zcA_e_ok : ZcHkStmtAE.deflateInit2_zcA_e AI RESV.
  Proof.
    unfold ZcHkStmtAE.deflateInit2_zcA_e.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv level
      wb ml strat vp j0 j1 errv HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ERR ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0
      TT DC CK U2 TRS VPI VER VSH ZSF PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS SLE LR WR MR SR.

    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono RNG _ s
             (ZdInitPostZcA.d2z_post0AE AI (ZcHkStmtAE.d2z_errnoA level wb ml strat d errv) FR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv m)).
    2: { intros r s' RNG' ms' P. eapply (ZdInitPostZcA.post0E_postE AI); [exact P|].
         intros NL m' HP' KP'.
         exact (w1_keepZ L RNG' (psa_m s') _ _ m m' pv (bv_unsigned sp) HP' PVR KP' TT CK). }

    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS, SZ.
    change (pv + 112 <= lo) in PVS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.ZSTRM_SIZE_A in *.
    pose proof (proj1 ST) as LO0.
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    destruct PVB as (bz & IZ & Z1 & Z2).
    destruct VSH as (vk & VSK & VOK & VKR).
    destruct (zc_split2Z m pv j0 j1 ZSF) as (ZS0 & ZSW & ZS88 & MSGR & STR0).
    assert (AEF0 : ZdInitLibZcA.aefV m d errv) by exact (conj AEF ERR).
    assert (HCIZ : ZdInitLibZcA.hook_ciZ CI) by exact (conj HCI ACI_ERRNO).

    assert (FIMG' : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of vp) 1).
    { eapply rng_sub; [exact FIMGS| |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (FV : rng RNG vp 1) by (eapply rng_sub; [exact FIMG'| lia| lia]).
    assert (GEO : A_diStmtS.adiA_geo spZ lo pv).
    { unfold A_diStmtS.adiA_geo, HIGHMEM_LO.
      refine (conj _ (conj SP16 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVR (conj (or_introl PVS) (conj PVI _))))))))); lia. }
    assert (FP : A_diStmtS.adiA_fp RNG spZ pv).
    { refine (conj FIMG' (conj _ (conj FPV FPVS'))). eapply rng_sub; [exact FSTK| lia| lia]. }

    assert (FW : Forall (fun iv => (pv + 40 <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= spZ))
                   [(spZ - 176, spZ); (pv + 48, pv + 56); (pv + 64, pv + 88)]).
    { apply Forall_cons; [right; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; lia|]. apply Forall_nil. }
    assert (DJ : forall X k, 0 <= k -> (X + k <= pv + 48 \/ pv + 88 <= X) -> X + k <= lo ->
                 disjoint_from [(spZ - 176, spZ); (pv + 48, pv + 56); (pv + 64, pv + 88)] X k)
      by (intros X k K0 HX HL; cbn [disjoint_from]; repeat split; try exact I; lia).
    destruct (Deflate.di_bad level Z_DEFLATED wb ml strat) eqn:DB.
    - rewrite (d2z_errno_badA d level wb ml strat errv DB).
      assert (RUN : Deflate.deflateInit2_m (hooksD req_zc G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_getDS. cbv beta. rewrite RUN. cbn [zg_log zg_tick rev replayD].
      apply HookStateAU.implMDA_ret_then. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS.
      eapply (A_diZcFS.adiZ_bad_ok RNG FR fc spZ lo pv _ m level wb ml strat vp vk (A_i2wKitA.bv8 j0 48)
                (A_i2wKitA.bv8 j0 56) ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| exact MSGR| exact STR0
        | exact LR| exact WR| exact MR| exact SR| exact DB| exact VPI| exact VER| exact VSK| exact VOK
        | exact VKR| exact FV| exact FVS| ].
      intros m1 t1' t2' a1' a2' a3' a4' a5' a6' a7' MU1 WM1 MI1 RT1 ST1 ZSW1 SHZ1.
      pose proof (proj1 (stk_split psegsAUS m1 lo (spZ - 176) spZ ST1 ltac:(lia))) as ST1'.
      pose proof (ZdInitMidZcA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1' SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      pose proof MID as (HP1 & SO1 & _ & _ & _ & _ & SZ1 & _ & _ & _ & KEEP1).
      assert (AEF1 : ZdInitLibZcA.aefV m1 d errv).
      { apply (ZdInitLibZcA.aefV_munchI _ m m1 _ _ AEF0 MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegsAUS _ m m1 _ _ ZS0 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS0_1.
      pose proof (rw_cells_transport psegsAUS _ m m1 _ _ ZS88 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS88_1.
      unfold ZdInitPostZcA.d2z_post0AE. cbv beta iota zeta. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_STACK_A.
      rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl _ RNG)|].
      do 14 eexists. exists fc, m1, (@nil (N * (aptrA * Z))), (@nil ablk3).
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [reflexivity|].
      split; [cbn [d_alloc_n sd_alloc_n]; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP1|].
      split; [exact SO1|].
      split; [rewrite sd_alloc_n_self0Z; exact (proj1 AEF1)|].
      split; [exact MI1|]. split; [exact RT1|]. split; [exact (proj2 AEF1)|]. split; [exact ST1|]. split; [exact SZ1|].
      split; [exact KEEP1|].
      split; [exact (ZdInitLibZcA.strm_wr_atZ m1 pv _ _ _ _ _ _ _ ZS0_1 ZSW1 ZS88_1)|].
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_STREAM_ERROR]; lia|].
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_STREAM_ERROR Z_OK]; lia|].
      split; reflexivity.
    - rewrite (d2z_errno_goodA d level wb ml strat errv DB).
      assert (DHO : forall ds zr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelU.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d)))
                                    (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d) (Deflate.di_wrap wb)
                                    (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                    forall t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds).
      { intros ds zr E t.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp.A_deffInitU.def_hdr_ok_init _ (hooksD req_zc G0)
                  (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
        rewrite ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelHzU.dinit_run_r req_zc) G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d)
                   (d_cfg d) DB).
        rewrite E. reflexivity. }
      unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_getDS. cbv beta.
      rewrite ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelHzU.dinit_run_r req_zc) G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d)
                 (d_cfg d) DB).
      cbn [zg_log zg_tick]. rewrite rev_involutive.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitModelHzU.di_log_r with
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelHzU.di_log_r. rewrite ZdInitTopZcA1.di_log_consA.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      eapply (A_diZcFS.adiZ_enter_ok RNG FR fc spZ lo pv _ m level wb ml strat vp vk (A_i2wKitA.bv8 j0 48)
                (A_i2wKitA.bv8 j0 56) ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| exact MSGR| exact STR0
        | exact LR| exact WR| exact MR| exact SR| exact DB| exact VPI| exact VER| exact VSK| exact VOK
        | exact VKR| exact FV| exact FVS| ].
      intros m1 jf0 jf8 jf16 jf24 jf32 t2' a6' a7' MU1 WM1 MI1 RT1 ST1 FR1 ZSW1 SHZ1.
      apply evtF_done.
      pose proof (ZdInitMidZcA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1 SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      assert (AEF1 : ZdInitLibZcA.aefV m1 (sd_alloc_n d (d_alloc_n d)) errv).
      { rewrite sd_alloc_n_self0Z. apply (ZdInitLibZcA.aefV_munchI _ m m1 _ _ AEF0 MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegsAUS _ m m1 _ _ ZS0 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS0_1.
      pose proof (rw_cells_transport psegsAUS _ m m1 _ _ ZS88 MU1 WM1
                    ltac:(apply DJ; cbn [cells_size csize]; lia)) as ZS88_1.
      exact (ZdInitTopZcA1.after_sA AI RESV FISHZ HFKB L RNG RNG d s s LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               FR fc lo spZ pv level wb ml strat jf0 jf8 jf16 jf24 jf32 bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ errv
               DB AN0 AN1 IDS LREL SCH CFG GEO FP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCIZ U2 TRS IZ Z1 Z2 MID AEF1 FR1
               ZS0_1 ZSW1 ZS88_1 STR0 SLE DHO).
  Qed.

End Top.
