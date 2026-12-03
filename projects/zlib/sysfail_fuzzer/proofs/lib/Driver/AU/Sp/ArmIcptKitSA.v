(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA A_strlenA A_zallocA ShadowKitA ShzArithA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).



Lemma shz0_join3A {rc : runConstT} : forall W (m m' : mem) SP N,
  4320 < N -> N mod 8 = 0 -> SP mod 8 = 0 -> N <= SP -> SP <= 2^47 ->
  shz0 psegsAUS m (SP - N) N -> munch W m m' ->
  disjoint_from W (shadow_of (SP - N)) (Z.of_nat (nshz (SP - N) (N - 4320))) ->
  disjoint_from W (shadow_of (SP - 224)) (Z.of_nat (nshz (SP - 224) 224)) ->
  shz0 psegsAUS m' (SP - 224 - 4096) 4096 -> shz0 psegsAUS m' (SP - N) N.
Proof.
  intros W m m' SP N HN N8 S8 SB S47 Z0 MU D1 D3 Z2.
  assert (E1 : shz0 psegsAUS m' (SP - N) (N - 4320)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact D1]; lia. }
  assert (E3 : shz0 psegsAUS m' (SP - 224) 224).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact D3]; lia. }
  assert (E12 : shz0 psegsAUS m' (SP - N) ((N - 4320) + 4096)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| clear - N8 S8; Z.div_mod_to_equations; lia| clear - N8 S8; Z.div_mod_to_equations; lia| lia
      | exact E1|].
    replace (SP - N + (N - 4320)) with (SP - 224 - 4096) by lia. exact Z2. }
  assert (E : shz0 psegsAUS m' (SP - N) (((N - 4320) + 4096) + 224)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| clear - N8 S8; Z.div_mod_to_equations; lia| clear - N8 S8; Z.div_mod_to_equations; lia| lia
      | exact E12|].
    replace (SP - N + (N - 4320 + 4096)) with (SP - 224) by lia. exact E3. }
  replace (((N - 4320) + 4096) + 224) with N in E by lia. exact E.
Qed.

Section ArmIcptKitSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma arm_close_icptSA : forall (F : actxA) (FB : Z) RNG (d : DS) s (m m' : mem) (c : vmc) LA LBL errv
      (lo mid : list byte) (sv : list word),
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    length sv = 13%nat -> dframeA F FB lo mid sv m -> dfkA FB m ->
    A_strlenA.strlen_keptA m m' (ac_s1 F) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c
    /\ dframeA F FB lo mid sv m' /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m m' c LA LBL errv lo mid sv AOK ESP FBK MO LSV FRM DFK (AG & SZ' & GR & MI').
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN & ERRV & SYS & SB & GZ).
    cbn [arm_ctxA push_fkA ac_sp ac_lo] in STK, SZ0.
    pose proof (actx_okA_site F AOK) as AOK0.
    pose proof AOK0 as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold SAU_DS_FRAME in ESPn.
    unfold ARM_STACK_A in ALS.
    assert (S8 : ac_s1 F mod 8 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (SHS : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB)
      by apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
    set (W := [(ac_s1 F - 4096, ac_s1 F); (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)]).
    assert (MU : munch W m m').
    { pose proof (A_zallocA.agree_out_munch _ m m' AG) as Xm. unfold StackA.stk_out, A_zallocA.fr_ivs in Xm.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Xm.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val in Xm by lia.
      replace (ac_s1 F - 4096 + 4096) with (ac_s1 F) in Xm by lia.
      replace ((ac_s1 F - 1) / 8 - (ac_s1 F - 4096) / 8 + 1) with 512 in Xm by (clear - S8; Z.div_mod_to_equations; lia).
      exact Xm. }
    assert (WM : wmono psegsAUS m m') by (apply (ShadowKitA.wmono_grow psegsAUS); exact GR).
    assert (WA : warmA (arm_ctxA F FB) W []).
    { subst W. apply warmA_cons_stk; [cbn [arm_ctxA push_fkA ac_lo]; lia| cbn [arm_ctxA push_fkA ac_sp]; lia|].
      apply warmA_cons_stksh; [| | apply warmA_nil]; cbn [arm_ctxA push_fkA ac_lo ac_sp];
        rewrite ?SHS, !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
        unfold SHB in *; clear - S8 ESPn A32 ALS ALO AL; Z.div_mod_to_equations; lia. }
     
    assert (DIMG : forall A0 n0, 0 <= A0 -> A0 + n0 <= AddrAUS.img_hi -> 0 <= n0 -> disjoint_from W A0 n0).
    { intros A0 n0 H1 H2 H3. subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - H1 H2 H3 S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia. }
    assert (DBLK : forall A0 n0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk A0 (A0 + n0) -> 0 <= n0 ->
                   disjoint_from W A0 n0).
    { intros A0 n0 H1 H2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in H1.
      subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - H1 H2 S8 ESPn ALS ALO AAB AB47 AL AH. repeat split; Z.div_mod_to_equations; lia. }
    assert (DFR : disjoint_from W (ac_s1 F) 224).
    { subst W. cbn [disjoint_from]. rewrite SHS. unfold SHB in *.
      clear - S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia. }
    pose proof FBK as FBK1.
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in FBK1
      by (vm_compute; reflexivity).
    assert (DFB : disjoint_from W FB 864)
      by (apply DBLK; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact FBK1| lia| lia]| lia]).
    assert (DSH : disjoint_from W (shadow_of FB) 108).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ FBK1) as (L1 & L2 & L3 & L4).
      subst W. cbn [disjoint_from].
      rewrite SHS, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div FB). unfold SHB in *.
      clear - L2 L3 L4 S8 ESPn ALS ALO AAB AB47 AL AH. repeat split; Z.div_mod_to_equations; lia. }
    assert (OUT : forall x, 0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI -> outside W x).
    { intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in Hx.
      subst W. cbn [outside]. rewrite SHS. unfold SHB in *.
      clear - Hx S8 ESPn ALS ALO AL. repeat split; try exact I; Z.div_mod_to_equations; lia. }
     
    assert (ST' : stk psegsAUS m' (ac_lo F) (ac_sp F))
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA m m' _ _ STK ltac:(lia) WM).
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply (A_hsiteSA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DIMG; lia. }
    assert (SZn : stk_shz0 psegsAUS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in SZ0, SZ' |- *. unfold ARM_STACK_A in SZ0 |- *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZ'.
      eapply (shz0_join3A W m m' (ac_sp F));
        [lia| reflexivity| clear - A32; Z.div_mod_to_equations; lia| lia| lia| exact SZ0| exact MU| | |].
      - subst W. cbn [disjoint_from].
        rewrite SHS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val,
          !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div by lia.
        unfold SHB in *. clear - S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia.
      - subst W. cbn [disjoint_from].
        rewrite SHS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val,
          !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div by lia.
        unfold SHB in *. clear - S8 ESPn ALS ALO AL. repeat split; Z.div_mod_to_equations; lia.
      - replace (ac_sp F - 224 - 4096) with (ac_s1 F - 4096) by lia. exact SZ'. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply (A_hsiteSA.scratch_okA_munchA W m m' d d LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |].
      1-4: apply DIMG; lia.
      intros b Hb.
      pose proof (blkA_range AI _ _ _ (arm_ctxA F FB) LA LBL m b HP
                    ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (BK & BS & BT).
      apply DBLK; [exact BK| lia]. }
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in VBK.
    assert (V' : VAT psegsAUS m' (V_A (arm_ctxA F FB)) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      apply DBLK; [| unfold VSIZE; lia].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_sub; [exact VBK| |];
        unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *; cbn [arm_ctxA push_fkA ac_fr]; lia. }
    exact (ArmFrameKitSA.arm_close_warm_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d d s s m m'
             W [] c c LA LBL errv lo mid sv AOK FBK MO LSV FRM DFK MU WM WA (fun iv (H : In iv []) => match H with end)
             DFR DFB DSH MI' ST' SO' eq_refl SZn SCR' V' REL WF
             eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl OUT GZ).
  Qed.
End ArmIcptKitSA.
