(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_S0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ModifyReturn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import FreeShadowLaw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.

 

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require HookStateAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dibStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_di7FS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitMidA0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitTopA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdInitModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 

Lemma fresh_splitDA : forall (m : word -> option byte) pv,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA <->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.adi_strm 0 0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook 0)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 88) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m pv.
  assert (E : rw_cells psegsAUS m pv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA <->
              rw_cells psegsAUS m pv ([CB 48 (repeat (Z_to_bv 8 0) 48)]
                                   ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.adi_strm 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0
                                   ++ [CB 24 (repeat (Z_to_bv 8 0) 24)])).
  { split; intros H; (eapply Stdio_pure.rw_cells_recast; [exact H| | |]); cbn; repeat split; reflexivity. }
  rewrite E, !Startup_kit.rw_cells_app. cbn [cells_size csize OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.adi_strm app length Nat.add].
  replace (pv + Z.of_nat 48 + Z.of_nat 40) with (pv + 88) by lia. replace (pv + Z.of_nat 48) with (pv + 48) by lia.
  reflexivity.
Qed.

Lemma sd_alloc_n_self0A : forall (d : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_alloc_n d) = d.
Proof. intros []; reflexivity. Qed.

Section Top.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Context `{!FreeShadowLaw AI}.
  Variable RESV : list (Z * Z).

  Theorem deflateInit2_A : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
   
  Proof using rc AI FreeShadowLaw0 RESV.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.deflateInit2_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv level
      wb ml strat HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0 U2 U1 TRS VER VSH
      ZSF PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS LR WR MR SR.
     
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.ZSTRM_SIZE_A in *.
    pose proof (proj1 ST) as LO0.
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    destruct PVB as (bz & IZ & Z1 & Z2).
    destruct VSH as (vk & VSK & VOK & VKR).
    apply fresh_splitDA in ZSF. destruct ZSF as (ZS0 & ZSW & ZS88).
     
    assert (FIMG' : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A) 1).
    { eapply rng_sub; [exact FIMGS| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (FV : rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A 1)
      by (eapply rng_sub; [exact FIMG'| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A; lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A; lia]).
    assert (GEO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.adiA_geo spZ lo pv).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.adiA_geo, HIGHMEM_LO.
      refine (conj _ (conj SP16 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVR (conj PVS (conj PVI _))))))))); lia. }
    assert (FP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diStmtS.adiA_fp RNG spZ pv).
    { refine (conj FIMG' (conj _ (conj FPV FPVS'))). eapply rng_sub; [exact FSTK| lia| lia]. }
     
    assert (FW : Forall (fun iv => (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= spZ))
                   [(spZ - 176, spZ); (pv + 48, pv + 56)]).
    { apply Forall_cons; [right; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; lia|]. apply Forall_nil. }
    destruct (Deflate.di_bad level Z_DEFLATED wb ml strat) eqn:DB.
    -  
      assert (RUN : Deflate.deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_fr_S0.implMDA_getDS. cbv beta. rewrite RUN. cbn [zg_log zg_tick rev replayD].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.HookStateAU.implMDA_ret_then. apply modify_then_return.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_di7FS.adiA_bad_ok RNG FR fc spZ lo pv _ m level wb ml strat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk 0 0
                AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0 ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| lia| lia
        | exact LR| exact WR| exact MR| exact SR| exact DB| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK
        | exact VOK| exact VKR| exact FV| exact FVS| ].
      intros m1 t1' t2' a1' a2' a3' a4' a5' a6' a7' MU1 WM1 MI1 RT1 ST1 ZSW1 SHZ1.
      pose proof (proj1 (stk_split psegsAUS m1 lo (spZ - 176) spZ ST1 ltac:(lia))) as ST1'.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitMidA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1' SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      pose proof MID as (HP1 & SO1 & _ & _ & _ & _ & SZ1 & _ & _ & _ & KEEP1).
      assert (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m1 d).
      { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.aef_cells_munchI _ m m1 _ AEF MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.d2w_postA. cbv beta iota zeta. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_STACK_A.
      rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl _ RNG)|].
      do 14 eexists. exists FR, fc, m1, (@nil (N * (aptrA * Z))), (@nil ablk3).
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [reflexivity|].
      split; [cbn [d_alloc_n sd_alloc_n]; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP1|].
      split; [exact SO1|].
      split; [rewrite sd_alloc_n_self0A; exact AEF1|].
      split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|]. split; [exact SZ1|].
      split; [exact KEEP1|].
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_STREAM_ERROR]; lia|].
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_STREAM_ERROR Z_OK]; lia|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [exists 0; split; [left; split; reflexivity| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitLibA.cells_takeA m1 _ _ 1 _ ZSW1 eq_refl)]|].
      left; reflexivity.
    -  
      assert (DHO : forall ds zr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d)))
                                    (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d) (Deflate.di_wrap wb)
                                    (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                    forall t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds).
      { intros ds zr E t.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_deffInitU.def_hdr_ok_init _ (hooksD req_fa G0)
                  (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.dinit_run G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d) (d_cfg d)
                   DB).
        rewrite E. reflexivity. }
      unfold zliftD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_fr_S0.implMDA_getDS. cbv beta.
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdInitModelU.dinit_run G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
      cbn [zg_log zg_tick]. rewrite rev_involutive, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitTopA1.di_log_consA.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_diFS.adiA_enter_ok RNG FR fc spZ lo pv _ m level wb ml strat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk 0 0
                AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0 ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| reflexivity| lia| lia
        | exact LR| exact WR| exact MR| exact SR| exact DB| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK
        | exact VOK| exact VKR| exact FV| exact FVS| ].
      intros m1 j0 j8 j16 j24 j32 t2' a6' a7' MU1 WM1 MI1 RT1 ST1 FR1 ZSW1 SHZ1.
      apply evtF_done.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitMidA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1 SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      assert (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m1 (sd_alloc_n d (d_alloc_n d))).
      { rewrite sd_alloc_n_self0A. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitOkA2.aef_cells_munchI _ m m1 _ AEF MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegsAUS _ m m1 _ _ ZS0 MU1 WM1
                    ltac:(cbn [disjoint_from cells_size csize]; repeat split; try exact I; lia)) as ZS0_1.
      pose proof (rw_cells_transport psegsAUS _ m m1 _ _ ZS88 MU1 WM1
                    ltac:(cbn [disjoint_from cells_size csize]; repeat split; try exact I; lia)) as ZS88_1.
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitTopA1.after_sA AI RESV L RNG RNG d s s LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc
               lo spZ pv level wb ml strat j0 j8 j16 j24 j32 bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               DB AN0 AN1 IDS LREL SCH CFG GEO FP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS IZ Z1 Z2 MID AEF1 FR1
               ZS0_1 ZSW1 ZS88_1 DHO).
  Qed.
End Top.
