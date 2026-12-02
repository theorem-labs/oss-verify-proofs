(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(*        (                ), seat of              (lent by             ),             the BOTH twin of                     
   (template md5                                 ; rule 4c): the Require lines and the whole-path names of bound texts
   are re-bound to their Both twins. ONE NUMBER inside a proof: the image range (on the AU: AddrAU.img_hi;                     
   the 11-15 numbers that stood here are removed, symbol + offset only). The template's head follows. *)
(* reloc14 15a4982c47e8c84f65718740be578bc3 *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): THE PROOF of A_d2wStmt.deflateInit2_stmtA (r2),
   deflateInit2_ on the set-16 dsl ASan image as ONE call of the model (U's ZdInit2U.init2_U, A_i2wA's form):
   - refused parameters (Deflate.di_bad): the model returns Z_STREAM_ERROR with an empty log; the machine is
     A_di7F.adiA_bad (msg := NULL, the epilogue), nothing granted;
   - accepted: the model's run is ZdInitModelU.dinit_run (its log split at the state's event, ZdInitTopA1.di_log_consA);
     the machine A_diF.adiA_enter to the state's zalloc, ZdInitMidA0.inv_startA, then ZdInitTopA1.after_sA. The fresh
     state's DEF facts are A_deffInitU.def_hdr_ok_init of the same run. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dibStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_di7F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitTopA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the fresh z_stream in three pieces (A_i2wA.fresh_splitA, with A_diStmt's field list) *)
Lemma fresh_splitDA : forall (m : word -> option byte) pv,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.fresh_zstreamA <->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zfree_hook 0)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m pv.
  assert (E : rw_cells psegs m pv A_i2wStmt.fresh_zstreamA <->
              rw_cells psegs m pv ([CB 48 (repeat (Z_to_bv 8 0) 48)]
                                   ++ A_diStmt.adi_strm 0 0 AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0
                                   ++ [CB 24 (repeat (Z_to_bv 8 0) 24)])).
  { split; intros H; (eapply Stdio_pure.rw_cells_recast; [exact H| | |]); cbn; repeat split; reflexivity. }
  rewrite E, !Startup_kit.rw_cells_app. cbn [cells_size csize A_diStmt.adi_strm app length Nat.add].
  replace (pv + Z.of_nat 48 + Z.of_nat 40) with (pv + 88) by lia. replace (pv + Z.of_nat 48) with (pv + 48) by lia.
  reflexivity.
Qed.

Lemma sd_alloc_n_self0A : forall (d : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = d.
Proof. intros []; reflexivity. Qed.

Section Top.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).

  Theorem deflateInit2_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.deflateInit2_stmtA AI RESV.
  (*           the     's        PROOF-USING PIN (AU_A03 / rows 05-08 apply deflateInit2_A positionally at AI RESV) *)
  Proof using rc AI RESV.
    unfold A_d2wStmt.deflateInit2_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv level
      wb ml strat HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ TP RA2 FRM0 U2 U1 TRS VER VSH
      ZSF PV8 PV0 SHZ PVR PVI PVS PVB FSTK FSTKS FIMG FIMGS FPV FPVS LR WR MR SR.
    (* sp as a number *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS, SZ. unfold A_i2wStmt.ZSTRM_SIZE_A in *.
    pose proof (proj1 ST) as LO0.
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    destruct PVB as (bz & IZ & Z1 & Z2).
    destruct VSH as (vk & VSK & VOK & VKR).
    apply fresh_splitDA in ZSF. destruct ZSF as (ZS0 & ZSW & ZS88).
    (* the footprint and the geometry of the entry pieces *)
    assert (FIMG' : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    unfold HIGHMEM_LO in *.
    assert (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1).
    { eapply rng_sub; [exact FIMGS| |];
        unfold A_i2wStmt.A_ZLIB_VERSION_A, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (FV : rng RNG A_i2wStmt.A_ZLIB_VERSION_A 1)
      by (eapply rng_sub; [exact FIMG'| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia]).
    assert (GEO : A_diStmt.adiA_geo spZ lo pv).
    { unfold A_diStmt.adiA_geo, HIGHMEM_LO.
      refine (conj _ (conj SP16 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVR (conj PVS (conj PVI _))))))))); lia. }
    assert (FP : A_diStmt.adiA_fp RNG spZ pv).
    { refine (conj FIMG' (conj _ (conj FPV FPVS'))). eapply rng_sub; [exact FSTK| lia| lia]. }
    (* the stores of the entry pieces: the frame and strm->msg *)
    assert (FW : Forall (fun iv => (pv <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= spZ))
                   [(spZ - 176, spZ); (pv + 48, pv + 56)]).
    { apply Forall_cons; [right; cbn [fst snd]; lia|].
      apply Forall_cons; [left; cbn [fst snd]; lia|]. apply Forall_nil. }
    destruct (Deflate.di_bad level Z_DEFLATED wb ml strat) eqn:DB.
    - (* ===== refused parameters: Z_STREAM_ERROR, nothing granted ===== *)
      assert (RUN : Deflate.deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat
                      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                    = Prog.MRet ((None, zret_of_cs (Deflate.cs_init (mkZCall [] 0 zstrm0)) Z_STREAM_ERROR),
                                 mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        by (unfold Deflate.deflateInit2_m; rewrite DB; reflexivity).
      unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta. rewrite RUN. cbn [zg_log zg_tick rev replayD].
      apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret.
      eapply (A_di7F.adiA_bad_ok RNG FR fc spZ lo pv _ m level wb ml strat A_i2wStmt.A_ZLIB_VERSION_A vk 0 0
                AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0 ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| lia| lia
        | exact LR| exact WR| exact MR| exact SR| exact DB| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK
        | exact VOK| exact VKR| exact FV| exact FVS| ].
      intros m1 t1' t2' a1' a2' a3' a4' a5' a6' a7' MU1 WM1 MI1 RT1 ST1 ZSW1 SHZ1.
      pose proof (proj1 (stk_split psegs m1 lo (spZ - 176) spZ ST1 ltac:(lia))) as ST1'.
      pose proof (ZdInitMidA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1' SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      pose proof MID as (HP1 & SO1 & _ & _ & _ & _ & SZ1 & _ & _ & _ & KEEP1).
      assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
      { apply (ZdInitOkA2.aef_cells_munchI _ m m1 _ AEF MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      unfold A_d2wStmt.d2w_postA. cbv beta iota zeta. unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A.
      rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl _ RNG)|].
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
      split; [exists 0; split; [left; split; reflexivity| exact (ZdInitLibA.cells_takeA m1 _ _ 1 _ ZSW1 eq_refl)]|].
      left; reflexivity.
    - (* ===== accepted parameters: to the state's zalloc, then ZdInitTopA1.after_sA ===== *)
      assert (DHO : forall ds zr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res G0 (aef_bit (d_sched32 d) (sched_ext (d_cfg d)))
                                    (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d) (Deflate.di_wrap wb)
                                    (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                    forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds).
      { intros ds zr E t.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffInitU.def_hdr_ok_init _ (hooksD req_fa G0)
                  (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml strat (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.dinit_run G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d) (d_cfg d)
                   DB).
        rewrite E. reflexivity. }
      unfold zliftD. apply A_zallocA.implMDA_getD. cbv beta.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.dinit_run G0 (mkZCall [] 0 zstrm0) level wb ml strat (d_alloc_n d) (d_sched32 d) (d_cfg d) DB).
      cbn [zg_log zg_tick]. rewrite rev_involutive, ZdInitTopA1.di_log_consA.
      apply A_zallocA.implMDA_prefix.
      eapply (A_diF.adiA_enter_ok RNG FR fc spZ lo pv _ m level wb ml strat A_i2wStmt.A_ZLIB_VERSION_A vk 0 0
                AddrAU.f_fa_zalloc_hook AddrAU.f_fa_zfree_hook 0 ra gp (wz RATP_A) t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6);
        [exact GEO| exact FP| exact ST| exact MI| exact RT| exact ZSW| exact SHZ| lia| lia| lia| reflexivity| lia| lia
        | exact LR| exact WR| exact MR| exact SR| exact DB| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK
        | exact VOK| exact VKR| exact FV| exact FVS| ].
      intros m1 j0 j8 j16 j24 j32 t2' a6' a7' MU1 WM1 MI1 RT1 ST1 FR1 ZSW1 SHZ1.
      apply evtF_done.
      pose proof (ZdInitMidA0.inv_startA AI L RNG s LB LBL FK m m1 spZ lo pv bz _ HP MI1 RT1 ST1 SZ SHZ1 MU1 WM1
                    FW IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) ltac:(lia)) as MID.
      assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 (sd_alloc_n d (d_alloc_n d))).
      { rewrite sd_alloc_n_self0A. apply (ZdInitOkA2.aef_cells_munchI _ m m1 _ AEF MU1 WM1).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I; lia. }
      pose proof (rw_cells_transport psegs _ m m1 _ _ ZS0 MU1 WM1
                    ltac:(cbn [disjoint_from cells_size csize]; repeat split; try exact I; lia)) as ZS0_1.
      pose proof (rw_cells_transport psegs _ m m1 _ _ ZS88 MU1 WM1
                    ltac:(cbn [disjoint_from cells_size csize]; repeat split; try exact I; lia)) as ZS88_1.
      exact (ZdInitTopA1.after_sA AI RESV L RNG RNG d s s LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc
               lo spZ pv level wb ml strat j0 j8 j16 j24 j32 bz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               DB AN0 AN1 IDS LREL SCH CFG GEO FP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS IZ Z1 Z2 MID AEF1 FR1
               ZS0_1 ZSW1 ZS88_1 DHO).
  Qed.
End Top.
