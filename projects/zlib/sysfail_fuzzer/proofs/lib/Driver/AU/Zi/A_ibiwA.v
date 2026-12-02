(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA ArmKeepKitSAU A_zsiteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iinitStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibewA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibiF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookFWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FBk c A k := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) A k).
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.
Local Ltac gl X := eapply glueA; [at_addr X| reflexivity| cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]].
Definition ibz0 : zstrm := zs_set_msg MSG_NULL zstrm0.
Definition ibst (wb : Z) (g : Z -> Z) (b : Prog.blk) : inflate_state :=
  iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax
    (is_of_oracle (iv_lay ivar_ref) g b) 32768) wb) (shl32 1 wb)) None) (arr_make 0 0)) 0) 0) 1.
Definition ibk (wb : Z) {St : Type} (r : option (Prog.blk * (Z -> Z))) (hooks : zhooks St)
    : SM St (option inflate_state * zstrm * Z) :=
  match r with
  | None => sret (None, ibz0, Z_MEM_ERROR)
  | Some (b, g) => sret (Some (ibst wb g b), ibz0, Z_OK)
  end.
Definition ibk_res (wb : Z) (r : option (Prog.blk * (Z -> Z))) : option inflate_state * zstrm * Z :=
  match r with
  | None => (None, ibz0, Z_MEM_ERROR)
  | Some (b, g) => (Some (ibst wb g b), ibz0, Z_OK)
  end.
Lemma ibk_runA : forall (req garb : Z -> Z -> Z) wb r t sc cf l,
  ibk wb r (hooksD req garb) (mkG t sc cf l) = Prog.MRet (ibk_res wb r, mkG t sc cf l).
Proof. intros req garb wb r t sc cf l. destruct r as [[b g]|]; reflexivity. Qed.
Lemma shl32_powA : forall wb, 0 <= wb <= 15 -> shl32 1 wb = 2 ^ wb.
Proof.
  intros wb W. unfold shl32, wrap32. rewrite Z.shiftl_1_l.
  assert (P : 0 < 2 ^ wb <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg| apply Z.pow_le_mono_r]; lia).
  change (2 ^ 15) with 32768 in P.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
Section IbiwA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Hypothesis ENT : A_ibiStmt.abiA_enter.
  Hypothesis ZA0 : A_ibiStmt.abiA_za0.
  Hypothesis ZAS : A_ibiStmt.abiA_zaS.
  Theorem inflateBackInit_A : A_ibiwStmt.inflateBackInit_stmtA AI RESV.
  Proof.
    unfold A_ibiwStmt.inflateBackInit_stmtA.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo pv wb w HP RV HCI LREL AEF SCH AN0 AN1 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 VER VSH
           ZSF PV8 PV0 SHZ PVR PVI PVS FKL FSTK FSTKS FIMG FIMGS FPV FPVS WBR WR.
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    pose proof (proj1 ST) as LO0.
    unfold A_ibiwStmt.IBIW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK
      in LOS, SZ0.
    unfold InflateBackStmtA.ZSTRM_SIZE_BA in *.
    unfold amem_rng, HIGHMEM_LO, SHB in PVR. unfold HIGHMEM_LO in LOH.
    destruct FKL as (cF & AF & kF & INF & F1 & F2).
    assert (INF0 : forall LB', In (FBk cF AF kF) (LB' ++ FK)) by (intros LB'; apply in_or_app; right; exact INF).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                  (INF0 (map to_ablock (LB ++ LBL)))) as (FB1 & FB2 & FB3).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]
      in FB1, FB2, FB3.
    assert (PVL : pv + 112 <= lo) by lia.
    assert (STC : forall LB' SP x, In (FBk cF AF kF) LB' -> pv <= x < pv + 112 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI LB' SP x
              /\ ~ A_hookStmt.hook_XA x).
    { intros LB' SP x IN Hx. split.
      - right; right; left. exists (FBk cF AF kF). split; [exact IN| cbn; lia].
      - unfold A_hookStmt.hook_XA, PAEF_BLOCK. intros [X|X]; lia. }
    apply fresh_splitA in ZSF. destruct ZSF as (ZS0 & ZSW & ZS88).
    destruct VSH as (vk & VSK & VOK & VKR).
    assert (FIMG' : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)) by exact FIMG.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (FPVS' : rng RNG (shadow_of pv) 14) by (rewrite <- NZP; exact FPVS).
    assert (FVS : rng RNG (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) 1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
        unfold A_i2wStmt.A_ZLIB_VERSION_A, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia. }
    assert (GEO : A_ibiStmt.abiA_geo spZ lo pv).
    { unfold A_ibiStmt.abiA_geo, amem_rng, HIGHMEM_LO, SHB. lia. }
    assert (FPm : forall RNG', ITreeAU2.fp_le RNG RNG' -> A_ibiStmt.abiA_fp RNG' spZ pv).
    { intros RNG' LE. unfold A_ibiStmt.abiA_fp.
      split; [exact (ITreeAU2.rng_fp_le _ _ _ _ LE FIMG)|].
      split; [eapply rng_sub; [exact (ITreeAU2.rng_fp_le _ _ _ _ LE FSTK)| lia| lia]|].
      split; [exact (ITreeAU2.rng_fp_le _ _ _ _ LE FPV)| exact (ITreeAU2.rng_fp_le _ _ _ _ LE FPVS')]. }
    unfold InfBack.inflateBackInit_m.
    replace (wb <? 8) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (15 <? wb) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [orb].
    eapply (ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_fa G0
              (fun hk : zhooks zghost => zalloc hk 1 SIZEOF_inflate_state) (fun r (hk : zhooks zghost) => ibk wb r hk)).
    { intros t sc cf b g E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b t sc cf l a g E. cbv beta in E |- *. rewrite ibk_runA in E |- *. injection E as <- <-. cbn. reflexivity. }
    { intros b t sc cf l N a g _. exact (N _ _ (ibk_runA req_fa G0 wb b t sc cf [])). }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply (ENT RNG FR fc spZ lo pv _ m A_i2wStmt.A_ZLIB_VERSION_A vk 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0
              wb w);
      [ exact GEO| exact (FPm RNG (ITreeAU2.fp_le_refl RNG))| exact ST| exact MI| exact RT| exact ZSW| exact SHZ
      | lia| lia| lia| reflexivity| lia| lia| exact WBR| exact WR
      | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia| exact VER| exact VSK| exact VOK| exact VKR
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG| unfold A_i2wStmt.A_ZLIB_VERSION_A; lia
                                                                  | unfold A_i2wStmt.A_ZLIB_VERSION_A; lia]
      | exact FVS
      | ].
    intros m1 jk t0' a4' a5' a6' a7' MU1 WM1 MI1 RT1 ST1 FRM1 ZSW1 SHZ1.
    apply evtF_done.
    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      apply Forall_cons; [cbn [fst snd]; left; left; lia|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (FBk cF AF kF).
      split; [exact (INF0 _)| cbn; lia]. }
    assert (AEF1 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; LiaFastL.lia_fast. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    {
      eapply (A_hookFWS.zalloc_hookA_ok AI RESV G0 L RNG d s (map to_ablock (LB ++ LBL) ++ FK) m1);
        [ exact HP1| exact RV| exact HCI| exact MI1| exact ST1| exact LOA
        | unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK; lia
        | Z.div_mod_to_equations; lia| lia| exact U2| exact U1| exact RT1| exact AEF1| exact SCH| lia| exact CFG| lia
        | cbv [A_ibiStmt.IBI_STATE_SIZE SIZEOF_inflate_state]; lia
        | cbv [A_hookStmt.HOOK_HDR_A OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX SIZEOF_inflate_state
               A_ibiStmt.IBI_STATE_SIZE]; lia
        | exact FSTK| exact FIMG']. }
    intros o d1 st1 RNG1 ms1 HPOST.
    unfold A_hookStmtS.zalloc_hook_postA in HPOST. cbv beta iota in HPOST.
    destruct HPOST as (FPLE1 & t0'' & t1' & t2' & a1' & a2' & a3' & a4'' & a5'' & a6'' & a7'' & t3' & t4' & t5' & t6' & m2 & nb
                       & NL & EMS & ED1 & HNB & HP2 & PSO & HBLK & AEF2 & MI2 & ST2 & RT2 & HPR).
    subst ms1.
    apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => ibk wb o hk) d1 _ _ RNG1 st1 _ _ (ibk_runA req_fa G0 wb o _ _ _ []))).
    cbn [zg_log zg_tick rev].
    apply (implMDA_nolog_retA RESV).
    unfold A_ibiStmt.abiA_frame in *.
    assert (FRM2 : rw_cells psegsAUS m2 (spZ - 48) [CB 8 jk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact FRM1|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; lia| unfold A_hookStmt.hook_XA, PAEF_BLOCK; lia]. }
    assert (FP1 : A_ibiStmt.abiA_fp RNG1 spZ pv) by exact (FPm _ FPLE1).
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; lia).
    assert (UZA : ret_pc (wz A_ibiStmt.A_IBI_RA_ZA) = wz A_ibiStmt.A_IBI_RA_ZA)
      by (apply ret_pc_even; vm_compute; intuition congruence).
    rewrite UZA.
    assert (KEEP2 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
              ~ A_ibiwStmt.ibiwX pv a ->
              m2 (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m2 (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold A_ibiwStmt.ibiwX, LibRepA.fp_strmA in NX.
      assert (O1 : outside [(spZ - 40, spZ); (pv + 48, pv + 56)] a).
      { destruct (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd]; repeat split; try exact I; lia. }
      destruct (HPR a Ha (aclient_lowerA AI _ spZ (spZ - 48) a ltac:(lia) HC) ltac:(intros X; apply NX; right; exact X))
        as [E2 W2].
      split; [rewrite E2; exact (munch_keepA _ _ _ _ MU1 Ha O1)| intros X; apply W2, WM1, X]. }
    assert (SZ02 : stk_shz0 psegsAUS m2 spZ (48 + (32 + 4096))).
    { unfold stk_shz0 in *. eapply ZiRepLawsA.shz0_keepK; [lia| Z.div_mod_to_equations; lia| lia| exact SZ0|].
      intros a Ra. pose proof (shadow_clientA AI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 48) a ltac:(lia)) as SC.
      assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      destruct (HPR (shadow_of a) ltac:(unfold SHB in SR; lia) SC ltac:(unfold A_hookStmt.hook_XA, PAEF_BLOCK; unfold SHB in SR; lia))
        as [E2 _].
      rewrite E2. apply (munch_keepA _ _ _ _ MU1); [unfold SHB in SR; lia|].
      cbn [outside fst snd]. unfold SHB in SR. repeat split; try exact I; lia. }
    assert (ZS0_2 : rw_cells psegsAUS m2 pv [CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS0| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. apply STC; [exact (INF0 _)| lia]. }
    assert (ZSW_2 : rw_cells psegsAUS m2 (pv + 48) (A_iinitStmtS.aii_strm 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact ZSW1|].
      intros x Hx. cbn [cells_size csize A_iinitStmtS.aii_strm Nat.add] in Hx. apply STC; [exact (INF0 _)| lia]. }
    assert (ZS88_2 : rw_cells psegsAUS m2 (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZS88| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; lia.
      + intros x Hx. cbn [cells_size csize] in Hx. apply STC; [exact (INF0 _)| lia]. }
    assert (SHZ2 : shz0 psegsAUS m2 pv 112).
    { unfold shz0, u8ro in SHZ1 |- *. eapply LibRepAP.bytes_at_agreeL; [exact SHZ1|]. intros x Hx.
      rewrite repeat_length in Hx.
      destruct (A_ibewA.shadow_byte_ofA pv 112 x ltac:(lia) PV8 Hx ltac:(lia)) as (XR & XE).
      assert (XB : 0 <= x < 2 ^ 64)
        by (clear - XR F2 FB3 AH PV0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in XR; lia).
      refine (proj1 (HPR x XB _ _)).
      - right; right; right. exists (8 * (x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
        split; [right; right; exists cF, AF, kF; split; [exact (INF0 _)| lia]| symmetry; exact XE].
      - unfold A_hookStmt.hook_XA, PAEF_BLOCK. clear - XR XE PV0 PVR.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in XR. intros [X|X]; lia. }
    destruct o as [[b gr]|].
    2: {
      destruct HNB as [-> ->]. cbv beta iota.
      eapply (ZA0 RNG1 FR fc spZ lo pv _ m2 jk ra s0 s1 s2 s3); [exact GEO| exact FP1| exact ST2| exact MI2| exact FRM2| ].
      intros STF.
      unfold A_ibiwStmt.ibiw_postA, ibk_res. cbv beta iota zeta. rewrite USP.
      split; [exact FPLE1|].
      do 14 eexists. exists FR, fc, m2, [], [].
      split; [reflexivity|]. split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
      split; [intros b0 []|]. split; [constructor|]. split; [exact I|].
      split; [exact HP2|]. split; [exact PSO|]. split; [exact AEF2|].
      split; [exact MI2|]. split; [exact RT2|]. split; [exact STF|].
      split; [unfold A_ibiwStmt.IBIW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK;
              exact SZ02|].
      split; [exact KEEP2|].
      split; [exact SHZ2|].
      split; [cbv [Z_MEM_ERROR]; lia|].
      split; [cbv [Z_MEM_ERROR Z_OK]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      apply fresh_splitA. exact (conj ZS0_2 (conj ZSW_2 ZS88_2)). }
    destruct HNB as (EB & p & A & -> & ->).
    destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS.
    unfold req_fa in *. cbv [SIZEOF_inflate_state A_ibiStmt.IBI_STATE_SIZE] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A (32 + 1 * 7176) HP2 (or_introl eq_refl))
      as (NB & (ABK & N0 & ATP & A16) & R1 & R2 & ASH & WRA & CHK & RRG).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    assert (APV : pv + 112 <= A \/ A + 7208 <= pv).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                    (or_introl eq_refl) (or_intror (INF0 _)) ltac:(discriminate)) as DJ.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ.
      lia. }
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr]. unfold A_hookStmt.HOOK_HDR_A in *.
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY.
    remember (A + 32) as S eqn:ES.
    assert (SHS : shz0 psegsAUS m2 S 7176).
    { eapply (shz0_of_ablockA m2 A (32 + 1 * 7176) S 7176 ASH); lia. }
    assert (NEWX : forall a, A <= a < A + 7208 ->
              ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - lia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B. lia.
      - destruct X as (bb & Hbb & R).
        assert (NE2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p)
                        A (32 + 1 * 7176) <> bb).
        { intros E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
          assert (ND' : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)
                                   :: map to_ablock (LB ++ LBL) ++ FK)) by exact ND.
          apply List.NoDup_cons_iff in ND'. destruct ND' as [NI _]. apply NI. rewrite E. exact Hbb. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror Hbb) NE2) as DJ.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in DJ. lia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [lia| |].
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B. lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B0. lia. }
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by lia. Z.div_mod_to_equations. lia. }
    destruct (aii_cellsA m2 (pv + 48) 0 0 AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0 ZSW_2)
      as (W48 & W56 & W64 & W72 & W80).
    replace (pv + 48 + 8) with (pv + 56) in W56 by lia. replace (pv + 48 + 16) with (pv + 64) in W64 by lia.
    replace (pv + 48 + 24) with (pv + 72) in W72 by lia. replace (pv + 48 + 32) with (pv + 80) in W80 by lia.
    cbv beta iota.
    eapply (ZAS RNG1 FR fc spZ lo pv S _ m2 0 wb w body jk ra s0 s1 s2 s3);
      [ exact GEO| exact FP1| exact ST2| exact MI2| exact FRM2| exact W56| exact SHZ2| exact WBR| exact WR
      | subst S; exact BODY| exact SHS| LiaFastL.lia_fast| subst S; Z.div_mod_to_equations; LiaFastL.lia_fast
      | unfold amem_rng, HIGHMEM_LO, SHB, A_ibiStmt.IBI_STATE_SIZE; LiaFastL.lia_fast
      | LiaFastL.lia_fast| unfold A_ibiStmt.IBI_STATE_SIZE; LiaFastL.lia_fast| unfold A_ibiStmt.IBI_STATE_SIZE; LiaFastL.lia_fast
      | unfold A_ibiStmt.IBI_STATE_SIZE; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FRB| LiaFastL.lia_fast| LiaFastL.lia_fast]
      | unfold A_ibiStmt.IBI_STATE_SIZE;
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FRBS| |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, shadow_of, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; LiaFastL.lia_fast
      | ].
    intros m3 t0x t1x t2x b1x b2x b3x b4x b5x b6x b7x t3x t4x t5x t6x MU3 WM3 MI3 ST3 C56 (j0 & j1 & jp & j3 & j3' & j4 & SC)
           SHZ3 SHS3.
    assert (HP3 : AHEAPa L RNG1 (psa_m st1) (map to_ablock (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL) ++ FK) m3).
    { assert (HP3' : AHEAPa L RNG1 (psa_m st1)
                       ([OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                        ++ map to_ablock (LB ++ LBL) ++ FK) m3).
      { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
        apply Forall_cons; [cbn [fst snd]; right; left; exists (FBk cF AF kF); split; [exact (or_intror (INF0 _))| cbn; lia]|].
        repeat (apply Forall_cons; [cbn [fst snd]; right; left;
                                    exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A (32 + 1 * 7176));
                                    split; [left; reflexivity| cbn; lia]|]).
        apply Forall_nil. }
      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP3').
      rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
    unfold A_ibiwStmt.ibiw_postA, ibk_res. cbv beta iota zeta. rewrite USP.
    split; [exact FPLE1|].
    do 14 eexists. exists FR, fc, m3, [(b, (p, 32 + 1 * 7176))], [(p, A, 32 + 1 * 7176)].
    split; [reflexivity|].
    split; [exact FRM0|].
    split; [subst d1; reflexivity|].
    split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by lia; lia|].
    split.
    { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB. subst d1. cbn [d_alloc_n sd_alloc_n].
      rewrite m32_smallA by lia. rewrite Z2N.id by lia. lia. }
    split; [cbn [map fst]; constructor; [intros []| constructor]|].
    split; [cbn; repeat split|].
    split; [exact HP3|].
    split; [exact PSO|].
    split.
    { eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; LiaFastL.lia_fast. }
    split; [exact MI3|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP3 RT)|].
    split; [exact ST3|].
    split.
    { unfold stk_shz0, A_ibiwStmt.IBIW_STACK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in *.
      eapply (shz0_munch_amemA _ m2 m3); [exact SZ02| exact MU3| | lia| Z.div_mod_to_equations; lia| lia| lia].
      repeat (apply Forall_cons; [cbn [fst snd]; unfold amem_rng, HIGHMEM_LO, SHB; LiaFastL.lia_fast|]). apply Forall_nil. }
    split.
    { intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
      assert (NA : ~ (A <= a < A + 7208)) by (intros R; exact (NEWX a R HC)).
      assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
      split; [rewrite <- E2; apply (munch_keepA _ _ _ _ MU3 Ha); cbn [outside fst snd]; repeat split; try exact I;
              LiaFastL.lia_fast|].
      intros X. apply WM3, W2, X. }
    split; [exact SHZ3|].
    split; [cbv [Z_OK]; lia|].
    split; [reflexivity|].
    assert (ESB : is_self_blk (ibst wb gr b) = b) by reflexivity.
    assert (EWB : is_window_blk (ibst wb gr b) = None) by reflexivity.
    assert (WSZ : is_wsize (ibst wb gr b) = 2 ^ wb) by (rewrite <- shl32_powA by lia; reflexivity).
    split; [unfold LibRepA.inf_blksA; rewrite ESB, EWB; cbn [LibRepA.oblkA map fst app]; apply Permutation_refl|].
    split; [rewrite WSZ; unfold InflateBackStmtA.WIN_A; split; [apply Z.pow_pos_nonneg; lia|];
            change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia|].
    split; [reflexivity|]. split; [reflexivity|].
    exists S, (cells_bytes [CB 48 (repeat (Z_to_bv 8 0) 48); C8 (wz 0)]), (repeat (Z_to_bv 8 0) 24).
    split.
    { unfold InflateBackStmtA.brep_infA. rewrite ESB, EWB.
      split; [exists (p, A, 32 + 1 * 7176); cbn [LibRepA.bmapA app]; rewrite N.eqb_refl; cbn [fst snd];
              unfold InflateBackStmtA.ISTATE_SIZE_A, A_hookStmt.HOOK_HDR_A; split; [reflexivity| split; lia]|].
      split; [reflexivity|].
      split; [exists j0, j1, jp, j3, j3', j4;
              replace (InflateBackStmtA.bstate_cellsA j0 j1 jp j3 j3' j4 w (ibst wb gr b))
                with (A_ibiStmt.abi_state_cells j0 j1 jp j3 j3' j4 wb w); [exact SC|];
              unfold InflateBackStmtA.bstate_cellsA, A_ibiStmt.abi_state_cells; rewrite WSZ; reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact SHS3|].
      split; [unfold amem_rng, HIGHMEM_LO, SHB, InflateBackStmtA.ISTATE_SIZE_A; lia|].
      split; [lia| subst S; Z.div_mod_to_equations; lia]. }
    split; [| unfold InflateBackStmtA.ISTATE_SIZE_A, InflateBackStmtA.ZSTRM_SIZE_BA; lia].
    assert (DJ3 : forall X n, pv <= X -> X + n <= pv + 112 -> (X + n <= pv + 56 \/ pv + 64 <= X) ->
                  disjoint_from [(pv + 56, pv + 64); (S + 32, S + 36); (S + 68, S + 84); (S + 88, S + 96);
                                 (S + 7160, S + 7164)] X n).
    { intros X n H1 H2 H3. cbn [disjoint_from fst snd]. repeat split; try exact I; LiaFastL.lia_fast. }
    pose proof (rw_cells_transport _ _ _ _ _ _ ZS0_2 MU3 WM3 (DJ3 pv 48 ltac:(lia) ltac:(lia) ltac:(lia))) as P0.
    pose proof (rw_cells_transport _ _ _ _ _ _ W48 MU3 WM3 (DJ3 (pv + 48) 8 ltac:(lia) ltac:(lia) ltac:(lia))) as P48.
    pose proof (rw_cells_transport _ _ _ _ _ _ W64 MU3 WM3 (DJ3 (pv + 64) 8 ltac:(lia) ltac:(lia) ltac:(lia))) as P64.
    pose proof (rw_cells_transport _ _ _ _ _ _ W72 MU3 WM3 (DJ3 (pv + 72) 8 ltac:(lia) ltac:(lia) ltac:(lia))) as P72.
    pose proof (rw_cells_transport _ _ _ _ _ _ W80 MU3 WM3 (DJ3 (pv + 80) 8 ltac:(lia) ltac:(lia) ltac:(lia))) as P80.
    pose proof (rw_cells_transport _ _ _ _ _ _ ZS88_2 MU3 WM3 (DJ3 (pv + 88) 24 ltac:(lia) ltac:(lia) ltac:(lia))) as P88.
    assert (ALL : rw_cells psegsAUS m3 pv
                    [CB 48 (repeat (Z_to_bv 8 0) 48); C8 (wz 0); C8 (wz S); C8 (wz AddrAUS.f_fa_zalloc_hook);
                     C8 (wz AddrAUS.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { gl P0. gl P48. gl C56. gl P64. gl P72. gl P80. at_addr P88. }
    eapply Stdio_pure.rw_cells_recast; [exact ALL| | |]; cbn; repeat split; reflexivity.
  Qed.
End IbiwA.
Theorem inflateBackInit_A_ok {rc : runConstT}
    (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface) (RESV : list (Z * Z)) :
  A_ibiwStmt.inflateBackInit_stmtA AI RESV.
Proof. exact (inflateBackInit_A AI RESV A_ibiF.abiA_enter_ok A_ibiF.abiA_za0_ok A_ibiF.abiA_zaS_ok). Qed.
