(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2 DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcAllocA ZcHkStmtIA ZcStmtA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS HookStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS A_dikitFS A_di2FS A_d2wStmt ZdRepA ZdEndA2S ZdEndA4S ZdInitLibZcA ZdInitHookZcA1 ZdInitMidZcA0 ZdInitOkA2 ZdInitMidZcA1 ZdInitMidZcA4 ZdStmtA ZdInitPostZcA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA A_drk2FS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelU ZdInitHookU ZdEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (aef_bit (d_sched32 d) (sched_ext (d_cfg d))).

Definition di_restA (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  [(ZdInitModelHzU.zev_of_r req_zc) (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n) ws 2;
   (ZdInitModelHzU.zev_of_r req_zc) (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n) ws 2;
   (ZdInitModelHzU.zev_of_r req_zc) (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n) hs 2;
   (ZdInitModelHzU.zev_of_r req_zc) (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) lbs 4]
  ++ (if ZdInitModelU.anyd bit n
      then ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)]
      else []).

Lemma di_log_consA : forall bit n ws hs lbs,
  (ZdInitModelHzU.di_log_r req_zc) bit n ws hs lbs
  = (ZdInitModelHzU.zev_of_r req_zc) (bit n) n 1 5968 :: (if bit n then [] else di_restA bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold ZdInitModelHzU.di_log_r, di_restA. destruct (bit n); reflexivity. Qed.

Lemma zbody_bor0Z : forall b a, length b = 5968%nat -> 8 <= a ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitCellU.bor (A_diStmtS.adi_zbody b) a = 0.
Proof.
  intros b a L Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitCellU.bor.
  destruct ((0 <=? a) && (a <? Z.of_nat (length (A_diStmtS.adi_zbody b)))) eqn:E; [|reflexivity].
  unfold A_diStmtS.adi_zbody. rewrite app_nth2 by (rewrite length_firstn, L; lia).
  rewrite nth_repeat. reflexivity.
Qed.

Lemma zbody_ss0Z : forall b, length b = 5968%nat ->
  ZIface.init_u32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitCellU.bor (A_diStmtS.adi_zbody b)) 172 0 = 0.
Proof.
  intros b L. unfold ZIface.init_u32, ZIface.init_u16. rewrite !(zbody_bor0Z b _ L) by lia. reflexivity.
Qed.

Lemma zbody_mt0Z : forall b, length b = 5968%nat ->
  ZIface.init_u32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdInitCellU.bor (A_diStmtS.adi_zbody b)) 5928 0 = 0.
Proof.
  intros b L. unfold ZIface.init_u32, ZIface.init_u16. rewrite !(zbody_bor0Z b _ L) by lia. reflexivity.
Qed.

Section StateHook.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis FISHZ : AFreeIshzSAU.AFREE_ISHZ AI.
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

  Hypothesis HFKB : forall L RNG st LB (m : mem) c F n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.

  Theorem after_sA {jz0 jz1 : list byte} {st0 : Z} : forall (L : alayout) (RNG0 RNG1 : footprint) (d : DS) (ps0 ps1 : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m1 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (j0 j8 j16 j24 j32 : list byte) (bz : ablock)
      (y5 y6 y7 y10 y13 y14 y15 y16 y17 y18 y25 y28 y29 y30 y31 errv : word),
    Deflate.di_bad level Z_DEFLATED wb ml strat = false ->
    0 <= d_alloc_n d -> d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> ids_ok (d_blocks d) (d_alloc_n d) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (d_blocks d) LBL -> 0 <= d_sched32 d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    A_diStmtS.adiA_geo sp lo pv -> A_diStmtS.adiA_fp RNG1 sp pv ->
    ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> frm0 fc ->
    rng RNG0 lo (al_top L - lo) -> rng RNG0 (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV -> ZdInitLibZcA.hook_ciZ CI ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; r] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) ZcStmtA.ZC_DMALLOCS ->

    Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_FREE_RAS ->
    In bz (map to_ablock (LB ++ LBL) ++ FK) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size bz ->

    ZdInitMidZcA0.midA AI L RNG0 RNG1 ps0 ps1 LB LBL FK [] m m1 sp lo pv ->
    ZdInitLibZcA.aefV m1 (sd_alloc_n d (d_alloc_n d)) (ZdInitLibZcA.zd_errcA errv []) ->
    A_diStmtS.adiA_frame sp m1 (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (C8 (wz strat))
      (C8 (wz (Deflate.di_level level))) (C8 (wz ml)) (C8 (wz pv)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    rw_cells psegsAUS m1 pv [CB 48 jz0] ->
    rw_cells psegsAUS m1 (pv + 48) (A_diStmtS.adi_strm 0 st0 AddrAUS.f_zcalloc AddrAUS.f_zcfree 0) ->
    rw_cells psegsAUS m1 (pv + 88) [CB 24 jz1] -> 0 <= st0 < 2 ^ 64 ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG0 m pv 112 ->
    (forall ds zr, ZdInitModelU.di_res G0 (BITx d) (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d)
                     (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat = (Some ds, zr) ->
                   forall t, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds) ->
    implMDA RNG1
      (bindD (RP ((ZdInitModelHzU.zev_of_r req_zc) (BITx d (d_alloc_n d)) (d_alloc_n d) 1 5968
                  :: (if BITx d (d_alloc_n d) then []
                      else di_restA (BITx d) (d_alloc_n d) (WSx wb) (HSx ml) (LBSx ml))))
             (fun _ => bindD (DslPrimD.modify (fun d0 => sd_alloc_n d0 (if BITx d (d_alloc_n d)
                                                                       then ZdInitModelU.tk1 (d_alloc_n d)
                                                                       else ZdInitModelU.tk5 (d_alloc_n d))))
                             (fun _ => DslPrimD.ret (ZdInitModelU.di_res G0 (BITx d)
                                                       (Deflate.cs_init (mkZCall [] 0 zstrm0)) (d_alloc_n d)
                                                       (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml
                                                       (Deflate.di_level level) strat)))
         d)
      ps1
      (ZdInitPostZcA.d2z_post0AE AI (ZdInitLibZcA.zd_errbA errv (BITx d) (d_alloc_n d)) FR ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK
         lo pv m)
      (MS (mkR (wz A_diStmtS.A_DI_RA_S) (wz (sp - 176)) gp (wz RATP_A) y5 y6 y7 (wz (pv + 48)) (wz (pv + 64)) y10
               (wz 1) (wz A_diStmtS.DI_SIZE) y13 y14 y15 y16 y17
               y18 (wz A_diStmtS.DI_SIZE) (wz (pv + 80)) (wz (shadow_of (pv + 80))) (wz (Deflate.di_wrap wb)) (wz (Deflate.di_wb9 wb))
               (wz (shadow_of (pv + 64))) y25 (wz SHB) (wz (shadow_of (pv + 48))) y28 y29 y30 y31)
          FR (wz ZcAllocA.A_ZCALLOC) fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros L RNG0 RNG1 d ps0 ps1 LB LBL FK m m1 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat j0 j8 j16 j24 j32 bz y5 y6 y7 y10 y13 y14 y15 y16 y17 y18 y25 y28 y29 y30 y31 errv
      DB AN0 AN1 IDS LREL SCH CFGd GEO FP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 TRS IZ Z1 Z2 MID AEF1 FR1 ZS0 ZSW
      ZS88 ST0R SLE DHO.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibZcA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    set (n := d_alloc_n d) in *.
    destruct (A_dikitFS.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    assert (WRR : 0 <= Deflate.di_wrap wb <= 2)
      by (unfold Deflate.di_wrap; destruct (wb <? 0); [|destruct (15 <? wb)]; lia).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS.
    pose proof MID as (HP1 & SO1 & LE1 & MI1 & RT1 & ST1 & SZ1 & CFG1 & SHE1 & SHZ1 & KEEP1).
    set (LH1 := map to_ablock ([] ++ LB ++ LBL) ++ FK) in *.
    assert (BZ : In bz LH1) by exact (ZdInitMidZcA0.in_bzA [] LB LBL FK bz IZ).

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP1 BZ)
      as (_ & _ & BZA).
    assert (PVL : pv + 112 <= lo) by lia.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).

    unfold A_diStmtS.adiA_frame in FR1.
    match type of FR1 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 176, FC); (pv, [CB 48 jz0]);
                   (pv + 48, A_diStmtS.adi_strm 0 st0 AddrAUS.f_zcalloc AddrAUS.f_zcfree 0);
                   (pv + 88, [CB 24 jz1])]) end.
    assert (FCL : Forall (fun c => rw_cells psegsAUS m1 (fst c) (snd c)
                                   /\ ((exists blk, In blk LH1 /\ ab_addr blk <= fst c
                                                    /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                                       \/ (sp - 176 <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL).
    { unfold CL.
      apply Forall_cons; [split; [exact FR1| right; cbn; lia]|].
      apply Forall_cons; [split; [exact ZS0| left; exists bz; split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [split; [exact ZSW| left; exists bz; split; [exact BZ| cbn; lia]]|].
      apply Forall_cons; [split; [exact ZS88| left; exists bz; split; [exact BZ| cbn; lia]]|].
      apply Forall_nil. }
    eapply (ZdInitHookZcA1.hook_stepS AI RESV n errv [] L RNG1 d ps1 LH1 m1) with (CL := CL) (SH := [(pv, 112)]).
    - exact HP1.
    - exact RV.
    - exact HCI.
    - exact MI1.
    - exact ST1.
    - exact LOA.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK. lia.
    - clear - SP16. Z.div_mod_to_equations. lia.
    - lia.
    - exact U2.
    - exact (proj1 ZdInitHookZcA1.di_ras_inZ).
    - rewrite unsigned_lit by (unfold amem_rng, SHB, HIGHMEM_LO in PVR; lia). lia.
    - lia.
    - exact RT1.
    - exact AEF1.
    - exact SCH.
    - lia.
    - exact CFGd.
    - lia.
    - unfold A_diStmtS.DI_SIZE. lia.
    - unfold A_diStmtS.DI_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX. lia.
    - unfold A_diStmtS.DI_SIZE. lia.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE1 FSTK).
    - exact (proj1 FP).
    - exact FCL.
    - apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. split; [exact SHZ1|].
      split; [exists bz; split; [exact BZ| lia]|]. split; [lia| lia].
    -
      intros og ps2 RNG2 m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOS LE12 HP2 SO2 OBS AEF2 MI2 ST2 RT2 HPR FCL2 FSH2.
      pose proof (ZdInitMidZcA0.inv_hookA AI L RNG0 RNG1 RNG2 ps0 ps1 ps2 LB LBL FK []
                    (ZdInitLibZcA.onlA og ((1 * A_diStmtS.DI_SIZE))) m m1 m2 sp lo pv bz MID HP2 SO2 LE12 MI2 RT2 ST2 HPR
                    IZ Z1 Z2 PV8 ltac:(lia) LOA ltac:(lia) SP47 SP16) as MID2.
      unfold CL in FCL2.
      apply Forall_cons_iff in FCL2 as [FR2 FCa]. apply Forall_cons_iff in FCa as [ZS0_2 FCa].
      apply Forall_cons_iff in FCa as [ZSW2 FCa]. apply Forall_cons_iff in FCa as [ZS88_2 _].
      apply Forall_cons_iff in FSH2 as [SHZ2 _]. cbn [fst snd] in FR2, ZS0_2, ZSW2, ZS88_2, SHZ2.
      assert (FP2 : A_diStmtS.adiA_fp RNG2 sp pv).
      { destruct FP as (F1 & F2 & F3 & F4).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F1) (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F2)
                 (conj (ITreeAU2.rng_fp_le _ _ _ _ LE12 F3) (ITreeAU2.rng_fp_le _ _ _ _ LE12 F4)))). }
      rewrite (ret_pc_even A_diStmtS.A_DI_RA_S) by (unfold A_diStmtS.A_DI_RA_S; lia).
      destruct og as [[[p0 A0] body0]|].
      +
        assert (B0 : BITx d n = false) by (rewrite <- BOS; reflexivity).
        rewrite B0.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p0 A0
                      ((1 * A_diStmtS.DI_SIZE)) HP2 (or_introl eq_refl))
          as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
        unfold req_zc, A_diStmtS.DI_SIZE in ABK, ATP, R1, R2, ASH, N0.

        assert (APV : pv + 112 <= A0 \/ A0 + 5968 <= pv).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          apply NoDup_cons_iff in ND as [NI _].
          assert (NE : to_ablock (p0, A0, (1 * A_diStmtS.DI_SIZE)) <> bz) by (intros E; apply NI; rewrite E; exact BZ).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                        (or_introl eq_refl) (or_intror BZ) NE) as DJ.
          unfold to_ablock, A_diStmtS.DI_SIZE in DJ. cbn in DJ. lia. }
        assert (SGEO2 : A_diStmtS.adiA_sgeo sp lo pv (A0)).
        { unfold A_diStmtS.adiA_sgeo, A_diStmtS.DI_SIZE, amem_rng, SHB, HIGHMEM_LO.
          refine (conj _ (conj _ (conj _ (conj _ (conj APV _))))); [lia| clear - A16; Z.div_mod_to_equations; lia
                                                                   | lia| left; lia| lia]. }
        assert (SFP2 : A_diStmtS.adiA_sfp RNG2 (A0)).
        { unfold A_diStmtS.adiA_sfp, A_diStmtS.DI_SIZE. split.
          - eapply rng_sub; [exact R1| lia| lia].
          - eapply rng_sub; [exact R2| |];
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB;
              rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
        assert (SHS2 : shz0 psegsAUS m2 (A0) 5968).
        { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA2S.shz0_of_ablockA m2 A0 (1 * 5968) (A0) 5968 ASH); try lia; clear - A16; Z.div_mod_to_equations; lia. }
        destruct OBS as [BODY LEN0].

        pose proof MID2 as (_ & _ & LE2 & _ & _ & _ & SZ2 & _).
        pose proof LOH as LOH'. unfold HIGHMEM_LO in LOH'.
        assert (MGEO : A_diStmtS.adiA_mgeo sp lo)
          by (unfold A_diStmtS.adiA_mgeo, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI L RNG2 (psa_m ps2) _ m2 p0 A0
                    (1 * A_diStmtS.DI_SIZE) A0 A_diStmtS.DI_SIZE HP2 (or_introl eq_refl)
                    ltac:(lia) ltac:(unfold A_diStmtS.DI_SIZE; lia) ltac:(unfold A_diStmtS.DI_SIZE; lia))
          as (_ & AWS2 & _ & WSS2).
        assert (MFP2 : A_diStmtS.adiA_mfp RNG2 sp (A0)).
        { unfold A_diStmtS.adiA_mfp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. split; [| exact WSS2].
          eapply ITreeAU2.rng_fp_le; [exact LE2|]. eapply rng_sub; [exact FSTK| lia| lia]. }
        assert (SSK2 : stk_shz0 psegsAUS m2 (sp - 176) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK).
        { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *.
          apply (ShadowKitA.shz0_sub psegsAUS m2 (sp - 8192) 8192); [lia| lia| lia| lia| lia| exact SZ2]. }
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
        eapply (A_di2FS.adiA_sS_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                  RNG2 FR fc sp lo pv (A0) _ m2 st0 AddrAUS.f_zcalloc AddrAUS.f_zcfree 0
                  (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) body0 j0 j8 j16 j24 j32
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact GEO| exact FP2| exact SGEO2| exact SFP2| exact MGEO| exact MFP2| exact ST2| exact MI2| exact RT2
          | exact SSK2| exact FR2| exact ZSW2| exact SHZ2| exact BODY| exact LEN0| exact SHS2| exact AWS2
          | lia| lia| reflexivity| lia| exact WRR| unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia| exact MLR| ].
        intros m3 a4 t0' t1' t2' a7' t3' t4' t5' t6' MU3s WM3 MI3 RT3 ST3 SSK3 FR3 ZSW3 SHZ3 DS3 SHS3.

        assert (MU3 : munch [(sp - 176 - 4096, sp); (pv + 56, pv + 64); (A0, A0 + A_diStmtS.DI_SIZE)] m2 m3).
        { unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SSK2, SSK3, MU3s.
          assert (H0 : 0 <= sp - 128 - 48 - 4096) by lia.
          destruct (A_drk2FS.win_nshz (sp - 128) ltac:(clear - SP16; Z.div_mod_to_equations; lia) H0) as (NW & EW).
          replace (sp - 128 - 48 - 4096) with (sp - 176 - 4096) in NW, EW by lia.
          replace (sp - 128 - 48) with (sp - 176) in EW by lia.
          apply (ZdLiftKitA.munch_drop_shA _ m2 m3 (sp - 176 - 4096) 4096); [| exact SSK2| exact SSK3| lia| lia| lia].
          eapply munch_weaken; [| exact MU3s]. intros x Hx.
          unfold ZdLiftKitA.sh_ivl in Hx. rewrite NW in Hx. rewrite EW.
          cbn [app outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _). repeat split; assumption. }
        apply evtF_done.
        assert (INS : In (p0, A0, (1 * A_diStmtS.DI_SIZE)) (ZdInitLibZcA.onlA (Some (p0, A0, body0)) ((1 * A_diStmtS.DI_SIZE)) ++ []))
          by (left; reflexivity).
        assert (FW3 : Forall (fun iv => (exists p A k, In (p, A, k) (ZdInitLibZcA.onlA (Some (p0, A0, body0))
                                                                       ((1 * A_diStmtS.DI_SIZE)) ++ [])
                                                       /\ A <= fst iv /\ snd iv <= A + k)
                                        \/ (pv + 40 <= fst iv /\ snd iv <= pv + 112) \/ (lo <= fst iv /\ snd iv <= sp))
                         [(sp - 176 - 4096, sp); (pv + 56, pv + 64); (A0, A0 + A_diStmtS.DI_SIZE)]).
        { apply Forall_cons; [right; right; cbn [fst snd]; lia|].
          apply Forall_cons; [right; left; cbn [fst snd]; lia|].
          apply Forall_cons; [left; exists p0, A0, ((1 * A_diStmtS.DI_SIZE)); split; [exact INS|];
                              unfold req_zc, A_diStmtS.DI_SIZE; cbn [fst snd]; lia|].
          apply Forall_nil. }
        pose proof (ZdInitMidZcA0.inv_munchA AI L RNG0 RNG2 ps0 ps2 LB LBL FK _ m m2 m3 sp lo pv bz _ MID2 MU3 WM3 MI3 RT3
                      ST3 FW3 IZ Z1 Z2 PVR ltac:(lia) LOA LOH ltac:(lia) SP47) as MID3.
        assert (AEF2' : ZdInitLibZcA.aefV m2 (sd_alloc_n d (ZdInitModelU.tk1 n)) (ZdInitLibZcA.zd_errcA errv []))
          by exact AEF2.
        assert (AEF3 : ZdInitLibZcA.aefV m3 (sd_alloc_n d (ZdInitModelU.tk1 n)) (ZdInitLibZcA.zd_errcA errv [])).
        { apply (ZdInitLibZcA.aefV_munchI _ m2 m3 _ _ AEF2' MU3 WM3).
          intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. unfold A_diStmtS.DI_SIZE. cbn [disjoint_from].
          repeat split; try exact I; lia. }
        pose proof (rw_cells_transport psegsAUS _ m2 m3 _ _ ZS0_2 MU3 WM3
                      ltac:(cbn [disjoint_from cells_size csize]; unfold id in PVS; unfold A_diStmtS.DI_SIZE;
                            repeat split; try exact I; lia)) as ZS0_3.
        pose proof (rw_cells_transport psegsAUS _ m2 m3 _ _ ZS88_2 MU3 WM3
                      ltac:(cbn [disjoint_from cells_size csize]; unfold id in PVS; unfold A_diStmtS.DI_SIZE;
                            repeat split; try exact I; lia)) as ZS88_3.
        exact (ZdInitMidZcA4.after_wA AI RESV FISHZ HFKB L RNG0 RNG2 d ps0 ps2 LB LBL FK m m3 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 FR fc lo sp pv level wb ml strat p0 A0 (A_diStmtS.adi_zbody body0) j0 j24 bz
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ errv
                 DB B0 AN0 AN1 IDS LREL SCH CFGd GEO FP2 SGEO2 SFP2 LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 TRS
                 IZ Z1 Z2 MID3 AEF3 FR3 ZS0_3 ZSW3 ZS88_3 DS3 (A_dikitFS.adi_zbody_len body0 LEN0)
                 (zbody_ss0Z body0 LEN0) (zbody_mt0Z body0 LEN0) SHS3 SLE DHO).
      +
        assert (B0 : BITx d n = true) by (rewrite <- BOS; reflexivity).
        rewrite (ZdInitLibZcA.zd_errb_denyA _ _ errv B0).
        rewrite B0. cbn [replayD]. apply HookStateAU.implMDA_ret_then. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndA1S.implMDA_modify_retS.
        unfold ZdInitModelU.di_res. rewrite B0.
        eapply (A_di2FS.adiA_s0_ok RNG2 FR fc sp lo pv _ m2 j0 j8 j16 j24 j32 _ _ _ _ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11); [exact GEO| exact FP2| exact ST2| exact MI2| exact FR2| ].
        intros ST3.
        pose proof MID2 as (HP2' & SO2' & LE2 & _ & _ & _ & SZ2 & _ & _ & _ & KEEP2).
        unfold ZdInitPostZcA.d2z_post0AE. cbv beta iota zeta. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_TICKS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_d2wStmt.D2W_STACK_A.
        rewrite USP.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le _ _ _ LE2)|].
        do 14 eexists. exists fc, m2, (@nil (N * (aptrA * Z))), (@nil ablk3).
        split; [reflexivity|].
        split; [exact FRM0|].
        split; [reflexivity|].
        split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK1; change (d_alloc_n d) with n; lia|].
        split; [intros b []|]. split; [constructor|]. split; [exact I|].
        split; [exact HP2'|].
        split; [exact SO2'|].
        split; [exact (proj1 AEF2)|].
        split; [exact MI2|]. split; [exact RT2|]. split; [exact (proj2 AEF2)|]. split; [exact ST3|]. split; [exact SZ2|].
        split; [exact KEEP2|].
        split; [exact (ZdInitLibZcA.strm_wr_atZ m2 pv _ _ _ _ _ _ _ ZS0_2 ZSW2 ZS88_2)|].
        split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR]; lia|].
        split; [cbn [zr_rc zret_of_cs]; cbv [Z_MEM_ERROR Z_OK]; lia|].
        split; reflexivity.
  Qed.
End StateHook.
