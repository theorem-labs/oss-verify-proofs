(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr FP RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a FrameA FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameSAU NoteKitA ASpKitFSAU PenvKeepSAU ShadowKitA ShzArithA A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Lemma ser_entW_keep_outside : forall {rc : runConstT} L lo SPF x,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 -> SPF mod 8 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  ((0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) \/ (SPF <= x < 2^47)
   \/ (exists a', ((0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) \/ (SPF <= a' < 2^47)) /\ x = shadow_of a')) ->
  outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo SPF) x.
Proof.
  intros rc L lo SPF x LOA LS SH S8 FK HX. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW. cbn [outside].

  destruct HX as [HX|[HX|(a' & HA & ->)]];
    repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma ser_entW_dj_imgL6 : forall {rc : runConstT} L lo SPF A n,
  ATOP + 4096 <= lo -> lo <= SPF -> SPF <= 2^47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
  ((AddrAUS.img_lo <= A /\ A + n <= AddrAUS.img_hi) \/ (SHB <= A /\ A + n <= SHB + AddrAUS.img_hi / 8)) -> 0 <= n ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW L lo SPF) A n.
Proof.
  intros rc L lo SPF A n LOA LS SH FK HA N0. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in FK.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW. cbn [disjoint_from].
  repeat match goal with |- _ /\ _ => split end; try exact I;
    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *; rewrite ?Z.shiftr_div_pow2 by lia;
    try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma shadow_of_rangeL6 : forall a', 0 <= a' < 2^47 -> 0 <= shadow_of a' < 2^64.
Proof. intros a' H. rewrite ShzArithA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. Qed.

Lemma heap_shadow_keepL6 : forall {rc : runConstT} (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface)
    L RNG st LB (m m' : word -> option byte) p A n a',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m' ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB ->
  A <= a' < A + n ->
  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a')).
Proof.
  intros rc AI L RNG st LB m m' p A n a' HP HP' IN HA.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
    as (_ & (_ & _ & _ & A16) & _ & _ & SH & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP' IN)
    as (_ & _ & _ & _ & SH' & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow in SH, SH'.
  assert (G0 : 0 <= (a' - A) / 8) by (Z.div_mod_to_equations; lia).
  assert (G1 : 8 * ((a' - A) / 8) < n) by (Z.div_mod_to_equations; lia).
  assert (E : shadow_of a' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A + (a' - A) / 8).
  { unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    rewrite ?Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite E. rewrite (SH' _ G0 G1), (SH _ G0 G1). reflexivity.
Qed.

Section SerBadSiteSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Theorem ser_bad_siteSAU_gen : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_bad_stmtSAU librep hp AI.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_bad_stmtSAU.
    intros F K SPE RNG d st c k ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc m SOK FP MI KR KN ESP EGP ETP ERA EA0 FRM0.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI) in MI.
    destruct MI as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    pose proof SOK as (AOK & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (RSTK & RSTKSH & RIMG & RIMGSH & RFK & RVF & RVSF).
    pose proof RT as (SHB0 & UAR0 & UGOT & RTM & RTL).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SOK) as (SC & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SOK) as ATS.
    assert (STOP : ac_sp F <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)) by lia.
    assert (AS1 : 8384 <= ARM_STACK_A) by (unfold ARM_STACK_A; lia).
    assert (AS32 : ARM_STACK_A mod 32 = 0) by (unfold ARM_STACK_A; reflexivity).
    assert (LOI : AddrAUS.img_hi <= ac_lo F) by lia.

    set (LB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F LA LBL).
    assert (HPL : AHEAPa (ac_L F) RNG (psa_m st) LB m) by exact HP.
    assert (LKB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk_LBa AI _ _ _ F LA LBL m HPL FKA).
    assert (SMF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) LB 3).
    { destruct SMF3 as (p1 & p2 & P1 & P2 & NE & N1 & N2). exists p1. split; [exact P1|].
      subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. intro IN. apply in_app_or in IN.
      destruct IN as [IN|IN]; [| exact (N1 IN)].
      apply in_map_iff in IN. destruct IN as ([[q A0] n0] & E & _). discriminate E. }
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in SHB0, UAR0, UGOT.
    subst sp tp a0.
    replace (Z_to_bv 64 SAU_DSL_SERIALIZE) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serfrSAU.A_DSL_SER) by reflexivity.
    eapply ExecF.evtF_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serfrSAU.ser_bad_rawA AI FREL RTMS HSM FFLAG RNG (ac_L F) (psa_m st) LB m
                (ac_sp F) (ac_lo F) ARM_STACK_A k
                ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc);
        try eassumption; try lia. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & ST' & SZ' & HA' & FK').
    subst ms'.

    assert (OUTK : forall x, ((0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) \/ (ac_sp F <= x < 2^47)
                     \/ (exists a', ((0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) \/ (ac_sp F <= a' < 2^47)) /\ x = shadow_of a')) ->
                     m' (Mem.wa x) = m (Mem.wa x)).
    { intros x HX. assert (X0 : 0 <= x < 2^64).
      { destruct HX as [HX|[HX|(a' & HA & ->)]];
          [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HX; lia | lia
          | apply shadow_of_rangeL6; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HA; lia ]. }
      apply MU. rewrite Mem.wa_unsigned by lia.
      assert (S8 : ac_sp F mod 8 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
      apply (ser_entW_keep_outside (ac_L F) (ac_lo F) (ac_sp F) x); [lia| lia| lia| exact S8| exact FKR| exact HX]. }
    assert (FKX : forall x, 0 <= x < 2^64 ->
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB x
                     \/ exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a' /\ x = shadow_of a') ->
                    m' (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx KB. exact (FK' x Hx KB). }
    assert (INLB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                     In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b) LB).
    { intros b Hb. subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app. left. apply in_map. exact Hb. }
    assert (INFK : forall b, In b (ac_fk F) -> In b LB).
    { intros b Hb. subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app. right. exact Hb. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_badpostSAU.
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    {
      exists c. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI). exists LA, LBL, errv.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.minv_keepA librep hp AI LR_FRAME GS_FRAME F F RNG d st m c LA LBL errv m').
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.fk_onlyA. repeat split.
      - exact (actx_okA_site F AOK).
      - exact MO.
      - intros x Hx KX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.rawkeepA.
        split; [| intros X; apply WM; exact X].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.keepA in KX.
        destruct KX as [KX|[KX|[KX|[KX|(a' & KA & ->)]]]].
        + apply OUTK. left. lia.
        + apply OUTK. right. left. exact KX.
        + apply FKX; [exact Hx|]. left. destruct KX as (b & Hb & B1 & B2).
          exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b). split; [exact (INLB b Hb)|].
          destruct b as [[q A0] n0]. cbn. unfold ab3_addr, ab3_size in *. cbn in B1, B2. lia.
        + apply FKX; [exact Hx|]. left.
          exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)).
          split; [exact (INFK _ INF)|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024 cf) as FS.
          assert (1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
            by (apply FS; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
          lia.
        + destruct KA as [KA|KA].
          * apply OUTK. right. right. exists a'. split; [left; exact KA| reflexivity].
          * apply FKX; [exact Hx|]. right. exists a'. split; [| reflexivity].
            exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
            split; [exact (INFK _ INF)|].
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024 cf) as FS.
            assert (1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
              by (apply FS; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
            lia.
      - exact MI'.
      - exact ST'.
      - exact SZ'.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw in *.
        eapply wr_at_transport; [exact SW0| exact WM].
      - exact HA'.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) m m');
          [| | exact MU| exact WM| exact (proj1 PEN)].
        + intros A n H1 H2 H3.
          apply (ser_entW_dj_imgL6 (ac_L F) (ac_lo F) (ac_sp F) A n); [lia| lia| lia| exact FKR| left; split; lia| exact H3].
        + intros A n H1 H2 H3.
          apply (ser_entW_dj_imgL6 (ac_L F) (ac_lo F) (ac_sp F) A n); [lia| lia| lia| exact FKR| right; split; lia| exact H3]. }

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    unfold aclientA in HC.
    destruct HC as [(H1 & _)|[(b & Hb & B1 & B2)|[(b & Hb & (B1 & B2) & _)|[(IR & _)|(a' & (HA1 & _ & ->))]]]].
    - apply OUTK. right. left. lia.
    - apply FKX; [exact Ha|]. left.
      exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b).
      split; [apply INLB; apply in_or_app; left; exact Hb|].
      destruct b as [[q A0] n0]. cbn. unfold ab3_addr, ab3_size in *. cbn in B1, B2. lia.
    - apply FKX; [exact Ha|]. left. exists b. split; [exact (INFK _ Hb)| lia].
    - apply OUTK. left. destruct IR as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as I1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as I0. lia.
    - destruct HA1 as [HA1|(b & Hb & B1 & B2)].
      + apply OUTK. right. right. exists a'. split; [right; lia| reflexivity].
      + destruct b as [kd A0 n0]. destruct kd as [p|cls].
        *
          cbn in B1, B2.
          exact (heap_shadow_keepL6 AI (ac_L F) RNG (psa_m st) LB m m' p A0 n0 a' HPL HA' (INFK _ Hb) ltac:(lia)).
        * apply FKX; [exact Ha|]. right. exists a'. split; [| reflexivity].
          exists cls, A0, n0. split; [exact (INFK _ Hb)| cbn in B1, B2; lia].
  Qed.
End SerBadSiteSAU.
