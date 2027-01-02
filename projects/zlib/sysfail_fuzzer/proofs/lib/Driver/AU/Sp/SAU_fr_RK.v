(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsA RtCellsHeapA CalleeF6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_zallocAW A_zsiteSAU RelroLawsAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitSAU ASpKitFSAU ASpPresSAU ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ShzArithA ASpKitBSAU A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require StepF.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SAU_fr_R KeepDefsSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Import SAU_fr_R.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA.
#[local] Abbreviation ablkA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.

#[local] Abbreviation EQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.eqon.



Definition astr_keepSAU {rc : runConstT} (m m' : mem) : Prop :=
  forall x, AddrAUS.d_sc_astr <= x < AddrAUS.d_sc_astr + 40001 -> EQ m m' x.
Lemma astr_keep_reflSAU : forall {rc : runConstT} (m : mem), astr_keepSAU m m.
Proof. intros rc m x _. split; [reflexivity| intros W; exact W]. Qed.
Lemma astr_keep_transSAU : forall {rc : runConstT} (m1 m2 m3 : mem),
  astr_keepSAU m1 m2 -> astr_keepSAU m2 m3 -> astr_keepSAU m1 m3.
Proof.
  intros rc m1 m2 m3 H1 H2 x Hx. destruct (H1 x Hx) as [E1 W1]. destruct (H2 x Hx) as [E2 W2].
  split; [rewrite E2; exact E1| intros W; exact (W2 (W1 W))].
Qed.
 
Lemma astr_ok_keepSAU : forall {rc : runConstT} (m m' : mem),
  astr_keepSAU m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU m'.
Proof.
  intros rc m m' K H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU in *.
  destruct H as (sa & RW & OK). exists sa. split; [| exact OK].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact RW|].
  intros a Ha. apply K. rewrite cb_size_40001SAU in Ha. exact Ha.
Qed.
 
Lemma astr_keep_munchSAU : forall {rc : runConstT} W (m m' : mem), munch W m m' -> wmono psegsAUS m m' ->
  (forall x, AddrAUS.d_sc_astr <= x < AddrAUS.d_sc_astr + 40001 -> outside W x) -> astr_keepSAU m m'.
Proof.
  intros rc W m m' MU WM O x Hx. split; [apply MU; rewrite Mem.wa_unsigned by lia; apply O; exact Hx| apply WM].
Qed.

Section FrRKSAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m -> (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a)) /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) -> glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB', actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' -> AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.

  

  Lemma r_zallocKSAU : forall F K SPE RNG (d : DS) st (m m0 : mem) s sv c LA armed w1 w2 w3 w4 (n ra : Z)
      (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSAU F K SPE -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    4096 <= ra < 2^47 -> ra mod 2 = 0 ->
    0 <= n <= Z.of_N (DSL_BUF_MAX DslZlib.Lz) -> 0 <= d_live d -> d_live d + (16 + n) <= Z.of_N (DSL_LIVE_MAX DslZlib.Lz) ->
    RstabSAU F SPE RNG d st m s sv LA (mv_arena c) armed ->
    (forall b, In b LA -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
    VAT psegsAUS m (V_A F) c -> vmc_wf c -> mv_live c = d_live d ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz w1)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz w2)] ->
    rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz w3)] -> rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz w4)] ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    presFA AI F (winFSAU F SPE) m0 m ->
    (forall (p : aptrA) (A : Z) (st1 : PStateA) (RNG1 : footprint) (m1 : mem)
            (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       fp_le RNG RNG1 -> psa_so st1 = psa_so st ->
       RstabSAU F SPE RNG1 (zgrantA d p (16 + n)) st1 m1 s sv ((p, A, 16 + n) :: LA) A armed ->
       (forall b, In b ((p, A, 16 + n) :: LA) -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
       VAT psegsAUS m1 (V_A F) (set_arena c A (mv_live c + (16 + n))) ->
       rw_cells psegsAUS m1 AddrAUS.d_sc_in [C8 (wz w1)] -> rw_cells psegsAUS m1 AddrAUS.d_sc_out [C8 (wz w2)] ->
       rw_cells psegsAUS m1 AddrAUS.d_sc_dict [C8 (wz w3)] -> rw_cells psegsAUS m1 AddrAUS.d_sc_win [C8 (wz w4)] ->
       AHEAPa (ac_L F) RNG1 (psa_m st1) (map to_ablock (ac_lb F ++ (p, A, 16 + n) :: LA) ++ ac_fk F) m1 ->
       presFA AI F (winFSAU F SPE) m0 m1 -> mem_inv psegsAUS m1 -> astr_keepSAU m m1 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG1 (Q1 (true, zgrantA d p (16 + n)) st1 RNG1)
         (MState.MS (lregsSAU F SPE (wz ra) t0 t1 t2 (wz (A + 16)) a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6)
             FR (wz ra) fc None m1 (seg_rom psegsAUS))) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) st Q1
      (MState.MS (rzregsSAU F SPE ra n y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31) FR
          (wz SAU_DSL_ZALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros F K SPE RNG d st m m0 s sv c LA armed w1 w2 w3 w4 n ra y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30
      y31 FR fc Q1 SP FP RSV RA1 RA2 NR L0 LOK RS BLA V WFC ELIVE SC1 SC2 SC3 SC4 HP PR0 KC.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof RS as (CH & PZ & AR & ARMC & FAR & IH & SZV & BASE & VHU & SPR).
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & PENV & EV & SYS & SBUF).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FKF.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FKF.
    assert (ALS' : ac_lo F + ARM_STACK_A <= ac_sp F) by exact ALS.
    unfold ARM_STACK_A in ALS.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, SAU_V_OFF in *; lia).
    set (LB := map to_ablock (ac_lb F ++ LA) ++ ac_fk F) in *.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)) LB)
      by (subst LB; apply in_or_app; right; exact FK5).
    assert (VINF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.v_in_fake LB (V_A F)).
    { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
      split; [subst LB; apply in_or_app; right; exact INF|]. unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *. lia. }
     
    unfold rzregsSAU, lregsSAU, SAU_DSL_ZALLOC.
    eapply implMDA_thenSAU.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.dsl_zalloc_specA AI
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok RESV
                RNG (ac_L F) (ac_sp F) (V_A F) n (ac_lo F) c d st LB m FR fc).
      all: first [ exact V | exact WFC | exact ELIVE | exact HP | exact VINF | exact RV | exact MEMI | exact STK | exact ALO
                 | exact UZ2 | exact UZ1 | exact RSV | exact RTC | exact SZV | exact FP1 | exact FP3 | exact FP6
                 | exact FP7
                 | (unfold V_A, SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia)
                 | (clear - A32; Z.div_mod_to_equations; lia)
                 | (rewrite ELIVE; cbn in LOK; lia)
                 | (cbn in NR; lia)
                 | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.ZALLOC_STACK_A,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in *; lia)
                 | (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.ZALLOC_STACK_A,
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A;
                    lia)
                 | lia ]. }
    cbv beta. intros [b d'] s' RNG' ms' [FPLE PO].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & -> & MI1 & ST1 & SOE
                    & RT1 & SZV1 & ZP & CASE).
     
    destruct b; [| exfalso; destruct CASE as (BIG & _); rewrite ELIVE in BIG; cbn in LOK; lia].
    destruct CASE as (p & A & -> & -> & BR & LV & HA2 & BLK & V1 & RA & RAS).
    replace (MState.ret_pc (wz ra)) with (wz ra) by (symmetry; apply MState.ret_pc_even; lia).
    pose proof BR as (BKa & BN0 & BTOP & BM16).
    pose proof BKa as BK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
     
    assert (KP : forall a, 0 <= a < 2^64 ->
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB (ac_sp F) a ->
                   ~ (V_A F + 176 <= a < V_A F + 192) -> EQ m m1 a) by exact ZP.
    assert (NVA : forall a, (a < ac_fr F \/ ac_fr F + 2048 <= a) -> ~ (V_A F + 176 <= a < V_A F + 192))
      by (intros a Ha; unfold V_A, SAU_V_OFF; lia).
    assert (SHN : forall a', 0 <= a' < 2^47 -> shadow_of a' < ac_fr F \/ ac_fr F + 2048 <= shadow_of a').
    { intros a' Ha'. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds a') as H. unfold SHB. clear - FKF Ha' H. lia. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> EQ m m1 x)
      by (intros x Hx; apply KP; [lia| left; lia| apply NVA; lia]).
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> EQ m m1 x).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      apply KP; [lia| right; left; exists iv; split; [exact IN| lia]| apply NVA; lia]. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> ~ (V_A F + 176 <= x < V_A F + 192) -> EQ m m1 x).
    { intros x Hx NV. apply KP; [lia| | exact NV]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU. lia. }
    assert (KF' : forall x, ac_fr F <= x < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                    ~ (V_A F <= x < V_A F + SAU_V_SIZE) -> EQ m m1 x).
    { intros x Hx NV. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in Hx.
      apply KF; [lia|]. intros H. apply NV. unfold SAU_V_SIZE. lia. }
     
    assert (BLB : forall b, In b (ac_lb F ++ LA) -> ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr b).
    { intros b Hb. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size. cbn [fst snd].
      assert (NE : to_ablock (q, A0, n0) <>
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC)
                     (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN FK5' NE) as D.
      cbn in D. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in D. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA) -> ab3_addr b <= x < ab3_addr b + ab3_size b -> EQ m m1 x).
    { intros b x Hb Hx. assert (IN : In (to_ablock b) LB) by (subst LB; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (BB0 & _ & BB1).
      pose proof (BLB b Hb) as DF.
      destruct b as [[q A0] n0]. unfold ab3_addr, ab3_size in Hx, DF. cbn [to_ablock fst snd
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BB0.
      apply KP; [lia| | apply NVA; lia]. right. right. left. exists (to_ablock (q, A0, n0)). split; [exact IN| cbn; lia]. }
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a'
                  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a') -> EQ m m1 (shadow_of a')).
    { intros a' R H. apply KP;
        [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
         pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds a'); unfold SHB; lia
        | | apply NVA; exact (SHN a' R)].
      right. right. right. exists a'. split; [exact H| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of]. }
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> EQ m m1 (shadow_of a')).
    { intros a' Ha. apply KH; [lia|]. right. right.
      exists SAU_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC).
      split; [exact FK5'| rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU; lia]. }
    assert (KHF' : forall a', ac_fr F <= a' < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                     EQ m m1 (shadow_of a')).
    { intros a' Ha. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in Ha. apply KHF. lia. }
    assert (KHI : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
              m1 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
              /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m1 (Mem.wa (shadow_of a)) <> None)).
    { intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      apply (KH a); [lia|]. right. left. exists iv. split; [exact Hiv| exact Hr]. }
    assert (KHS : forall a', ac_sp F <= a' < 2^47 -> EQ m m1 (shadow_of a')) by (intros a' Ha; apply KH; [lia| left; lia]).
     
    assert (KSH : forall x, shadow_of (ac_sp F - ARM_STACK_A) <= x < shadow_of (ac_sp F - ARM_STACK_A)
                              + (ac_sp F - (ac_sp F - ARM_STACK_A)) / 8 -> EQ m m1 x).
    { apply (eqon_shadow_spanSAU m m1 (ac_sp F - ARM_STACK_A) (ac_sp F)).
      - unfold ARM_STACK_A. lia.
      - unfold ARM_STACK_A. clear - A32. Z.div_mod_to_equations. lia.
      - intros a' Ha'. apply KH; [unfold ARM_STACK_A in Ha'; lia| left; unfold ARM_STACK_A in Ha'; lia]. }
    assert (SZ01 : stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shz0_eqon; [exact SZ0|]. intros a Ha.
      apply KSH. eapply shadow_span_inSAU; [| | | | | | exact Ha]; unfold ARM_STACK_A; try lia; clear - A32; Z.div_mod_to_equations; lia. }
    assert (SW1 : stk_shw psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold stk_shw in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.shw_eqon; [exact SW|]. intros a Ha.
      apply KSH. eapply shadow_span_inSAU; [| | | | | | exact Ha]; unfold ARM_STACK_A; try lia; clear - A32; Z.div_mod_to_equations; lia. }
    assert (RR1 : forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i
                            < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI -> m1 (Mem.wa i) = None)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HA2).
    assert (PEN1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG' m1).
    { destruct PENV as (PM & PRG). split.
      - exact (PENV_ZK F LB (ac_sp F) m m1 _ _ _ _ _ _ _ _ (actx_okA_site F AOK) ZP HP HA2 PM).
      - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.penvA_rng_mono RNG RNG' FPLE PRG). }
     
    assert (RS1 : RstabSAU F SPE RNG' d s' m1 s sv LA (mv_arena c) armed).
    { exact (rstab_keepSAU AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
               F K SPE RNG RNG' d st s' m m1 s sv LA (mv_arena c) armed SP
               (fun b Hb => proj2 (BLA b Hb)) RS KS (fun iv x IN Hx _ => KI iv x IN Hx) KF' KB KHS KHF' KHI
               MI1 ST1 RT1 RR1 PEN1 SZ01 SW1 SOE FPLE). }
    pose proof RS1 as (CH' & PZ' & AR' & ARMC' & FAR' & IH' & SZV' & BASE' & VHU' & SPR').
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.rw_cells_takeSAU _ _ _ 2 BLK) as HD.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitBSAU.rw_cells_skipSAU _ _ _ 2 BLK) as PL.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in HD, PL.
     
    assert (KSC : forall A0 w, rw_cells psegsAUS m A0 [C8 w] -> A_DSLC_LO <= A0 -> A0 + 8 <= A_DSLC_HI ->
                    rw_cells psegsAUS m1 A0 [C8 w]).
    { intros A0 w H L1 L2. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.rw_cells_eqon; [exact H|].
      destruct ACI_DSLC as (iv & IN & I1 & I2). intros x Hx. apply (KI iv x IN). cbn in Hx. lia. }
    pose proof (zgrantA_fieldsSAU d p (16 + n)) as (EAR & _).
    eapply KC.
    - exact FPLE.
    - exact SOE.
    -  
      split.
      { rewrite EAR. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [cbn in NR; lia|]. exists (mv_arena c). split; [exact HD| exact CH']. }
      split.
      { constructor; [| exact PZ']. cbn [ab3_addr ab3_size fst snd].
        replace (16 + n - 16) with n by lia. exact PL. }
      split; [exact AR'|]. split; [exact ARMC'|]. split; [exact FAR'|]. split; [exact IH'|]. split; [exact SZV'|].
      split; [exact BASE'|]. split; [exact VHU'| exact SPR'].
    - intros b0 [<-|Hb]; [| exact (BLA b0 Hb)]. unfold ab3_addr, ab3_size. cbn [fst snd]. split; [exact BKa| lia].
    - exact V1.
    - apply KSC; [exact SC1| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    - apply KSC; [exact SC2| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    - apply KSC; [exact SC3| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    - apply KSC; [exact SC4| unfold A_DSLC_LO, A_DSLC_HI; lia| unfold A_DSLC_LO, A_DSLC_HI; lia].
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm; [| exact HA2].
      subst LB. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle.
    -  
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR0|].
      intros a Ha HC. unfold aclientA, winFSAU in HC.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU in HC.
      destruct HC as [[H1 H2]|[(b0 & Hb & Hr)|[(b0 & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      + apply ZP; [exact Ha| left; lia| apply NVA; lia].
      + pose proof (BLB b0 ltac:(apply in_or_app; left; exact Hb)) as DF.
        apply ZP; [exact Ha| | apply NVA; destruct b0 as [[q A0] n0]; unfold ab3_addr, ab3_size in *; cbn [fst snd] in *; lia].
        right. right. left. exists (to_ablock b0).
        split; [subst LB; apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
        destruct b0 as [[q A0] n0]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
      + apply ZP; [exact Ha| | apply NVA; lia].
        right. right. left. exists b0. split; [subst LB; apply in_or_app; right; exact Hb| exact Hr].
      + destruct Hi as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
        apply ZP; [exact Ha| right; left; exists iv; split; [exact Hiv| exact Hr]| apply NVA; lia].
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X|(b0 & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK. lia. }
        destruct Ha' as [X|(b0 & Hb & Hr)].
        * apply ZP; [exact Ha| | apply NVA; exact (SHN a' A47)].
          right. right. right. exists a'. split; [left; lia| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of].
        * destruct b0 as [[q|cl0] A0 n0].
          -- assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap q) A0 n0) LB)
               by (subst LB; apply in_or_app; right; exact Hb).
             cbn in Hr.
             destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A0 n0 a' HP INb HA2
                         (or_intror INb) Hr) as [E W]. split; [exact E| intros _; exact W].
          -- apply ZP; [exact Ha| | apply NVA; exact (SHN a' A47)].
             right. right. right. exists a'. split; [| symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmKeepKitSAU.shad_shadow_of].
             right. right. exists cl0, A0, n0. split; [subst LB; apply in_or_app; right; exact Hb| cbn in Hr; exact Hr].
    - exact MI1.
    -  
      intros x Hx. destruct ACI_DSLC as (iv & IN & I1 & I2). apply (KI iv x IN). unfold A_DSLC_LO, A_DSLC_HI in *. lia.
  Qed.

  

  Definition RentKSAU (F : actxA) (K : spconstSAU) (SPE : Z) (s : trslotsSAU) (sv : svregsSAU) (m0 : mem) (RNG0 : footprint)
      (ra n L : Z) (LA : list ablk3) (w1 w2 w3 w4 armed : Z) (d : DS) (st : PStateA) (RNG : footprint)
      (ms : machine_state) : Prop :=
    fp_le RNG0 RNG /\ fpA F RNG /\ d_live d = L
    /\ exists (c : vmc) (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32)
              (m : mem),
      ms = MState.MS (rzregsSAU F SPE ra n y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31) FR
              (wz SAU_DSL_ZALLOC) fc None m (seg_rom psegsAUS)
      /\ frm0 fc
      /\ RstabSAU F SPE RNG d st m s sv LA (mv_arena c) armed
      /\ (forall b, In b LA -> ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b)
      /\ VAT psegsAUS m (V_A F) c /\ vmc_wf c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz w1)] /\ rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz w2)]
      /\ rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz w3)] /\ rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz w4)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ presFA AI F (winFSAU F SPE) m0 m
      /\ astr_keepSAU m0 m.

  

  Lemma r_stepkKSAU : forall (k : Z) F K SPE (s : trslotsSAU) sv (m0 : mem) RNG0 armed (d : DS) st RNG ms L LA w1 w2 w3 w4 (n : Z)
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    k = 1 \/ k = 2 \/ k = 3 ->
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invSAU F K s ->
    0 <= n <= Z.of_N (DSL_BUF_MAX DslZlib.Lz) -> 0 <= L -> L + (16 + n) <= Z.of_N (DSL_LIVE_MAX DslZlib.Lz) ->
    RentKSAU F K SPE s sv m0 RNG0 (if k =? 1 then SAU_TR_RZ1 else if k =? 2 then SAU_TR_RZ2 else SAU_TR_RZ3) n L LA
      w1 w2 w3 w4 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' ms',
       RentKSAU F K SPE s sv m0 RNG0 (if k =? 1 then SAU_TR_RZ2 else if k =? 2 then SAU_TR_RZ3 else SAU_TR_RZ4)
         (if k =? 1 then 16384 else 32768) (L + (16 + n)) ((p, A, 16 + n) :: LA)
         (if k =? 1 then A + 16 else w1) (if k =? 2 then A + 16 else w2) (if k =? 3 then A + 16 else w3) w4 armed
         (zgrantA d p (16 + n)) st' RNG' ms' ->
       Q1 (true, zgrantA d p (16 + n)) st' RNG' ms') ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) st Q1 ms.
  Proof.
    intros k F K SPE s sv m0 RNG0 armed d st RNG ms L LA w1 w2 w3 w4 n Q1 HK SP RSV SLI NR L0 LOK RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & x20 & x22 & x24 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR & AK).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    set (ra := if k =? 1 then SAU_TR_RZ1 else if k =? 2 then SAU_TR_RZ2 else SAU_TR_RZ3) in *.
    assert (RAB : 4096 <= ra < 2^47 /\ ra mod 2 = 0)
      by (subst ra; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; unfold SAU_TR_RZ1, SAU_TR_RZ2, SAU_TR_RZ3;
          (split; [lia| reflexivity])).
    set (SC := sc_ofSAU k) in *.
    assert (SCB : AddrAUS.d_sc_in <= SC /\ SC <= AddrAUS.d_sc_win)
      by (subst SC; unfold sc_ofSAU; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; lia).
    eapply (r_zallocKSAU F K SPE RNG d st m m0 s sv c LA armed w1 w2 w3 w4 n ra
              y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 FR fc Q1 SP FP RSV);
      [exact (proj1 RAB)| exact (proj2 RAB)| exact NR| lia| lia| exact RS| exact BLA| exact V| exact WFC| exact ELIVE
      | exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 BLA1 V1 S1 S2 S3 S4 HP1 PR1 MI1 AK1.
     
    pose proof (fpA_monoSAU F RNG RNG1 LE1 FP) as FP1'.
    pose proof FP1' as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof SPR1 as (_ & SLOTS & _).
    pose proof (slots_scSAU m1 (ac_sp F) s SLOTS) as FRW.
    pose proof SLI as (SCX & _).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ESCW & ESCD & ESCO & ESCI & _).
    rewrite ESCW, ESCD, ESCO, ESCI in FRW.
    assert (CWk : rw_cells psegsAUS m1 SC [C8 (wz (if k =? 1 then w1 else if k =? 2 then w2 else w3))])
      by (subst SC; unfold sc_ofSAU; destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; assumption).
    apply (tr_ZblkSAU k RNG1 _ F SPE (A + 16) (wz (if k =? 1 then w1 else if k =? 2 then w2 else w3)) m1 FR fc
             t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6).
    - exact HK.
    - lia.
    - lia.
    - exact FI1.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FS1| lia| lia].
    - exact FRW.
    - exact CWk.
    - exact MI1.
    - intros m' y10 y11 E10 E11 CW' MU' WM' MI'. subst y10 y11. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (rstab_scSAU AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF F K SPE RNG1 (zgrantA d p (16 + n)) st1 m1 m' s sv ((p, A, 16 + n) :: LA) A armed SC
                  SP (proj1 SCB) (proj2 SCB) BLA1 RS1 HP1 MU' WM' MI') as (RS2 & HP2 & PR2).
      pose proof (zgrantA_fieldsSAU d p (16 + n)) as (_ & ELV).
      pose proof (BLA1 (p, A, 16 + n) (or_introl eq_refl)) as (BKA & _).
      unfold ab3_addr, ab3_size in BKA. cbn [fst snd] in BKA.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKA.
      assert (DJ : forall A0, (A0 + 8 <= SC \/ SC + 8 <= A0) -> disjoint_from [(SC, SC + 8)] A0 8)
        by (intros A0 H0; cbn [disjoint_from]; split; [lia| exact I]).
      assert (AK2 : astr_keepSAU m1 m').
      { eapply astr_keep_munchSAU; [exact MU'| exact WM'|]. intros x Hx. cbn [outside]. split; [| exact I].
        subst SC. unfold sc_ofSAU. destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; lia. }
      apply (KQ p A). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption|].
      split; [exact FP1'|]. split; [rewrite ELV, DL; reflexivity|].
      exists (set_arena c A (mv_live c + (16 + n))),
        t0, t1, t2, a2, a3, a4, a5, a6, a7, x20, x22, x24, t3, t4, t5, t6, FR, fc, m'.
      split; [unfold rzregsSAU; reflexivity|]. split; [exact FRM|]. split; [exact RS2|]. split; [exact BLA1|].
      split.
      { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact V1| exact MU'|].
        rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE. split; [| exact I].
        subst SC. unfold sc_ofSAU. destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb]; unfold V_A, SAU_V_OFF in *; lia. }
      split; [apply set_arena_wfSAU; [exact WFC| unfold zu64; lia| unfold zu64; cbn in LOK; lia]|].
      split; [exact (zgrowSAU_rel hp _ _ d c p A (16 + n) REL)|].
      split; [apply zgrowSAU_wf; [exact WF| lia| lia]|].
      subst SC. unfold sc_ofSAU in *.
      destruct HK as [-> | [-> | ->]]; cbn [Z.eqb Pos.eqb] in CW', MU', DJ |- *.
      all: (split; [first [exact CW' | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                                       [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [first [exact CW' | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                                       [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [first [exact CW' | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                                       [eassumption| exact MU'| apply DJ; lia])]|]).
      all: (split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [eassumption| exact MU'| apply DJ; lia]|]).
      all: (split; [exact HP2| split; [exact (PR2 m0 PR1)| exact (astr_keep_transSAU _ _ _ AK (astr_keep_transSAU _ _ _ AK1 AK2))]]).
  Qed.

  

  Lemma r_step4KSAU : forall F K SPE (s : trslotsSAU) sv (m0 : mem) RNG0 armed (d : DS) st RNG ms (p1 p2 p3 : aptrA) A1 A2 A3
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invSAU F K s ->
    RentKSAU F K SPE s sv m0 RNG0 SAU_TR_RZ4 32768 (SAU_ZSZ_A + SAU_ZSZ_B + SAU_ZSZ_C)
      [(p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] (A1 + 16) (A2 + 16) (A3 + 16) 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' (c' : vmc)
            (y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 : word) (FR : bvmap 5 word) (fc : bv 32) (m' : mem),
       fp_le RNG0 RNG' -> fpA F RNG' -> frm0 fc ->
       RstabSAU F SPE RNG' (zgrantA d p SAU_ZSZ_C) st' m' s sv
         [(p, A, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] A armed ->
       (forall b, In b [(p, A, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] ->
          ablkA (ab3_addr b) (ab3_addr b + ab3_size b) /\ 16 <= ab3_size b) ->
       VAT psegsAUS m' (V_A F) c' -> mv_arena c' = A -> vmc_wf c' ->
       vm_rel hp (ac_pay F) (ac_cfg F) (zgrantA d p SAU_ZSZ_C) c' -> vm_wf (zgrantA d p SAU_ZSZ_C) ->
       rw_cells psegsAUS m' AddrAUS.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegsAUS m' AddrAUS.d_sc_out [C8 (wz (A2 + 16))] ->
       rw_cells psegsAUS m' AddrAUS.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegsAUS m' AddrAUS.d_sc_win [C8 (wz (A + 16))] ->
       AHEAPa (ac_L F) RNG' (psa_m st')
         (map to_ablock (ac_lb F ++ [(p, A, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)])
          ++ ac_fk F) m' ->
       presFA AI F (winFSAU F SPE) m0 m' -> astr_keepSAU m0 m' ->
       Q1 (true, zgrantA d p SAU_ZSZ_C) st' RNG'
         (MState.MS (lregsSAU F SPE (wz SAU_TR_RRESET) y5 y6 y7 (wz (A + 16)) (wz SAU_SCW_BASE) y12 y13 y14 y15 y16 y17
                       x20 x22 x24 y28 y29 y30 y31)
             FR (wz SAU_SYSM_RESET) fc None m' (seg_rom psegsAUS))) ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N 32768) d) st Q1 ms.
  Proof.
    intros F K SPE s sv m0 RNG0 armed d st RNG ms p1 p2 p3 A1 A2 A3 Q1 SP RSV SLI RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y12 & y13 & y14 & y15 & y16 & y17 & x20 & x22 & x24 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR & AK).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_speSAU F K SPE SP) as (HFR & S16 & S47).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SP) as (ES1 & S32).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
    pose proof SP as (AOK & FK5 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
    eapply (r_zallocKSAU F K SPE RNG d st m m0 s sv c [(p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)] armed
              (A1 + 16) (A2 + 16) (A3 + 16) 0 32768 SAU_TR_RZ4
              y5 y6 y7 y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31 FR fc Q1 SP FP RSV);
      [unfold SAU_TR_RZ4; lia| unfold SAU_TR_RZ4; reflexivity| cbn; lia
      | rewrite DL; unfold SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C; lia
      | rewrite DL; unfold SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C; cbn; lia
      | exact RS| exact BLA| exact V| exact WFC| exact ELIVE
      | exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 BLA1 V1 S1 S2 S3 S4 HP1 PR1 MI1 AK1.
    replace (16 + 32768) with SAU_ZSZ_C in * by reflexivity.
    pose proof (fpA_monoSAU F RNG RNG1 LE1 FP) as FP1'.
    pose proof FP1' as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof SPR1 as (_ & SLOTS & _).
    pose proof (slots_scSAU m1 (ac_sp F) s SLOTS) as FRW.
    pose proof SLI as (SCX & _).
    pose proof SCX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ESCW & ESCD & ESCO & ESCI & _).
    rewrite ESCW, ESCD, ESCO, ESCI in FRW.
    apply (tr_Z4SAU RNG1 _ F SPE (A + 16) (wz 0) m1 FR fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6).
    - lia.
    - lia.
    - exact FI1.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FS1| lia| lia].
    - exact FRW.
    - exact S4.
    - exact MI1.
    - intros m' y11 E11 CW' MU' WM' MI'. subst y11. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      destruct (rstab_scSAU AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF F K SPE RNG1 (zgrantA d p SAU_ZSZ_C) st1 m1 m' s sv
                  ((p, A, SAU_ZSZ_C) :: [(p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]) A armed AddrAUS.d_sc_win
                  SP ltac:(lia) ltac:(lia) BLA1 RS1 HP1 MU' WM' MI') as (RS2 & HP2 & PR2).
      pose proof (BLA1 (p, A, SAU_ZSZ_C) (or_introl eq_refl)) as (BKA & _).
      unfold ab3_addr, ab3_size in BKA. cbn [fst snd] in BKA.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BKA.
      assert (DJ : forall A0, (A0 + 8 <= AddrAUS.d_sc_win \/ AddrAUS.d_sc_win + 8 <= A0) ->
                     disjoint_from [(AddrAUS.d_sc_win, AddrAUS.d_sc_win + 8)] A0 8)
        by (intros A0 H0; cbn [disjoint_from]; split; [lia| exact I]).
      assert (AK2 : astr_keepSAU m1 m').
      { eapply astr_keep_munchSAU; [exact MU'| exact WM'|]. intros x Hx. cbn [outside]. split; [lia| exact I]. }
      eapply (KQ p A st1 RNG1 (set_arena c A (mv_live c + SAU_ZSZ_C)) t0 t1 t2 a2 a3 a4 a5 a6 a7 x20 x22 x24 t3 t4 t5 t6 FR fc m').
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_trans; eassumption.
      + exact FP1'.
      + exact FRM.
      + exact RS2.
      + exact BLA1.
      + unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact V1| exact MU'|].
        rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE. split; [| exact I]. unfold V_A, SAU_V_OFF in *. lia.
      + reflexivity.
      + apply set_arena_wfSAU; [exact WFC| unfold zu64, SAU_ZSZ_C in *; lia| unfold zu64, SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C in *; lia].
      + exact (zgrowSAU_rel hp _ _ d c p A SAU_ZSZ_C REL).
      + apply zgrowSAU_wf; [exact WF| unfold SAU_ZSZ_C; lia| rewrite DL; unfold SAU_ZSZ_A, SAU_ZSZ_B, SAU_ZSZ_C; cbn; lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact S1| exact MU'| apply DJ; lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact S2| exact MU'| apply DJ; lia].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact S3| exact MU'| apply DJ; lia].
      + exact CW'.
      + exact HP2.
      + exact (PR2 m0 PR1).
      + exact (astr_keep_transSAU _ _ _ AK (astr_keep_transSAU _ _ _ AK1 AK2)).
  Qed.
End FrRKSAU.
