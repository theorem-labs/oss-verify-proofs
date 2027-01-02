(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKit25SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA DsFrameSA ShzArithA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA ArmKitSimSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_dflagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemFlagFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation flagDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.flagDA.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbg45s" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Lemma to_bytes_len45 : forall l : list Z, length (to_bytes l) = length l.
Proof.
  intros l. unfold to_bytes. induction l as [|b l IH]; cbn [map length]; [reflexivity| rewrite IH; reflexivity].
Qed.

Section Arm45SitesSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Definition io45 (F : actxA) (RNG : footprint) (m : mem) (bs : list Z) : Prop :=
    bytes_at psegsAS m AddrAS.d_sc_io (to_bytes bs) /\ Forall (fun b => 0 <= b < 256) bs
    /\ Z.of_nat (length bs) <= 32768.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma IOK45 : forall (F : actxA) (RNG : footprint) (m m' : mem) (bs : list Z),
    AddrAS.img_hi <= V_A F -> V_A F + SA_V_SIZE <= ac_s1 F - 8 ->
    io45 F RNG m bs ->
    munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584); (ac_s1 F - 8, ac_s1 F)] m m' ->
    io45 F RNG m' bs.
  Proof using Type.
    intros F RNG m m' bs VIM VS8 (BA & FA & LB) MU.
    assert (SCI : AddrAS.d_sc_io + 32769 <= AddrAS.img_hi)
      by first [ (apply Z.leb_le; vm_compute; reflexivity) ].
    split; [| split; [exact FA| exact LB]].
    eapply bytes_at_transport; [exact BA| exact MU|].
    rewrite to_bytes_len45.
    first [ (cbn [disjoint_from]; unfold SA_V_SIZE in VS8; lia) ].
  Qed.

  Lemma FLG45_of :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_dflagA.dsl_flag_spec_stmtSA ->
    forall (RET : Z) (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (zw : word) (bs : list Z)
      (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    RET = SA45_RET_FLAGA \/ RET = SA45_RET_FLAGB ->
    SA_A45_proof.ctx45 RESV F FB sv -> SA_A45_proof.st45c librep hp AI F FB RNG d s m c sv zw -> io45 F RNG m bs ->
    SA_A45_proof.room45 d0 0 d -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (SA_A45_proof.mFLG45 d) s
      (fun r s' RNG' ms' => SA_A45_proof.flg_post45 librep hp AI io45 F FB RNG d0 d m c sv zw bs RET s6 s7 s8 s9 s10
                              (fst r) (snd r) s' RNG' ms')
      (MS (arm_regsSA F FB (wz 2) (wz RET) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) a1 a2 a3 a4 a5 a6 a7
             s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz AddrAS.f_dsl_flag) fc None m (seg_rom psegsAS)).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros SITE RET F FB RNG d0 d s m c sv zw bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
           RETO CTX ST IO RM FRM.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_dflagA.dsl_flag_spec_stmtSA in SITE.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (FP & MC & ((lo & mid & DFR) & ZC) & DFK & MI0 & GLB).
    destruct RM as (AR & GZR & MF & DI & CAP).

    pose proof AR as (_ & PLP).
    rewrite <- (mf_progA 0 d0 d MF) in PLP.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG d s m c
                  ASITE MC PLP) as (WFC & PRE & RO & SHB0 & SZV & SZP & RV & RP & VIM & PLP').
    pose proof MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                      & SPC & MEMI & STK & REST).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    assert (RPX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (mv_prog c) (mv_prog_len c)
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (mv_prog c))
                       (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))))
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.prog_rngA; [exact ASITE| exact MC| exact PLP]) ].
    destruct RPX as (RPR & RPS).
    assert (VLO : V_A (arm_ctxA F FB) + SA_V_SIZE <= ac_lo (arm_ctxA F FB))
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.v_belowA; exact ASITE) ].
    assert (PBL : mv_prog c + mv_prog_len c <= ac_lo (arm_ctxA F FB))
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.prog_belowA; [exact ASITE| exact MC]) ].
    pose proof ASITE as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & UZ2 & UZ1 & RVA & VIMA & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    try change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in *.
    try change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in *.
    try change (V_A (arm_ctxA F FB)) with (V_A F) in *.
    try change (ac_pay (arm_ctxA F FB)) with (ac_pay F) in *.
    try change (ac_cfg (arm_ctxA F FB)) with (ac_cfg F) in *.
    try change (ac_L (arm_ctxA F FB)) with (ac_L F) in *.
    assert (LK : ac_lo F + 4096 <= ac_s1 F - 16)
      by first [ (unfold ARM_STACK_A, SA_DS_FRAME in *; lia) ].
    assert (SPT : ac_s1 F <= ac_sp F) by first [ (unfold SA_DS_FRAME in *; lia) ].
    destruct (stk_split psegsAS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as (STL & STH).

    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.flag_simA hp (ac_pay F) (ac_cfg F) d c REL WF)
      as (BV & R4 & W4 & K4).
    assert (LE : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as CUR; lia).
    assert (FOK : flag_ok c)
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.flag_okay; [exact REL| exact WF]) ].

    assert (RPE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc (wz RET) = wz RET).
    { destruct RETO as [E | E]; rewrite E;
        (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even; unfold SA45_RET_FLAGA, SA45_RET_FLAGB;
         [split; [apply Z.leb_le| apply Z.ltb_lt] | apply Z.eqb_eq]; vm_compute; reflexivity). }

    first [ (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.implMDA_run45) with (g := flagDA);
             [ intros s0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.mFLG45;
               apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.dsl_flag_runA | ])
          | (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.implMDA_run45);
             [ intros s0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.mFLG45;
               apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.dsl_flag_runA | ]) ].
    cbv beta.

    unfold arm_regsSA.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { eapply (SITE RNG (ac_s1 F) (V_A F) c (to_bytes (d_prog d)) (ac_lo F));
        first [ exact V | exact RO | exact MEMI | exact PRE | exact FOK | exact (proj1 PRE) | exact (proj1 (proj2 PRE))
              | exact STL | exact PBL | exact PLP' | exact SHB0 | exact SZV | exact SZP | exact RV | exact RP | exact VIM
              | exact FP3 | exact FP6 | exact FP7 | exact RPR | exact RPS
              | lia
              | (right; unfold VSIZE; unfold SA_V_SIZE in VLO; lia)
              | (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub'; [exact FP1| unfold SA_DS_FRAME in ESP; lia]) ]. }
    intros ms4 POST.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_dflagA.dsl_flag_postSA in POST. cbv beta in POST.
    destruct POST as (y1 & y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m4 & EMS & MU4 & WM4 & MI4 & V4 & RO4 & ST4
                      & SHB4 & SZV4 & SZP4).
    subst ms4.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.

    assert (MU4W : munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.read_window (V_A F) (ac_s1 F)) m m4)
      by first [ (eapply munch_weaken; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.read_window_sub2| exact MU4]) ].
    assert (EQD : d_arena (snd (flagDA d)) = d_arena d /\ d_h (snd (flagDA d)) = d_h d /\ d_t (snd (flagDA d)) = d_t d
                  /\ d_blocks (snd (flagDA d)) = d_blocks d /\ d_prog (snd (flagDA d)) = d_prog d
                  /\ d_cfg (snd (flagDA d)) = d_cfg d /\ d_sched32 (snd (flagDA d)) = d_sched32 d
                  /\ d_alloc_n (snd (flagDA d)) = d_alloc_n d).
    { clear - K4. red in K4.
      repeat match type of K4 with _ /\ _ => let H := fresh "KH" in destruct K4 as [H K4] end.
      repeat split; first [ assumption | (symmetry; assumption) ]. }
    destruct EQD as (EA & EH & ET & EB & EP & EC & ES & EN).
    assert (EST : d_steps (snd (flagDA d)) = d_steps d)
      by exact (mf_stepsA 0 d (snd (flagDA d))
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.flagDA_mf d LE)).
    assert (ECV : mv_arena (flag_vmc c (to_bytes (d_prog d))) = mv_arena c
                  /\ mv_h (flag_vmc c (to_bytes (d_prog d))) = mv_h c).
    { first [ (unfold flag_vmc; destruct c; split; reflexivity)
            | (unfold flag_vmc; vmcbn; split; reflexivity)
            | (unfold flag_vmc; split; vmcbn; reflexivity) ]. }
    destruct ECV as (EAR & EHV).
    assert (MC4 : MemInvAc librep hp AI (arm_ctxA F FB) RNG (snd (flagDA d)) s m4 (flag_vmc c (to_bytes (d_prog d)))).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.minv_reads
                 with (d := d) (m := m) (c := c) (sp := ac_s1 F); eassumption)
            | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.minv_reads librep hp AI
                       LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF (arm_ctxA F FB) RNG d (snd (flagDA d)) s m m4 c
                       (flag_vmc c (to_bytes (d_prog d))) (ac_s1 F) ASITE MC PLP LK SPT MU4W WM4 MI4 ST4 V4 R4 W4
                       EAR EHV EA EH ET EB EP EC ES EN EST) ]. }
    assert (PV : presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m4).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.presF_reads
                 with (RNG := RNG) (d := d) (s := s) (c := c) (sp := ac_s1 F); eassumption)
            | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.presF_reads librep hp AI
                       (arm_ctxA F FB) RNG d s m m4 c (ac_s1 F) ASITE MC LK SPT MU4W WM4) ]. }
    assert (PARM : presFA AI (arm_ctxA F FB) (winArmSA F FB) m m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.presFA_weaken; [exact PV|].
      intros a Ha. right. exact Ha. }
    assert (DFK4 : dfkA FB m4).
    { first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.dfk_presA; [exact AOK| exact HP| exact PV| exact DFK]) ]. }
    assert (DFR4 : dframeA F FB lo mid sv m4).
    { unfold dframeA in *.
      do 13 (destruct sv as [|? sv]; [discriminate LSV|]). destruct sv; [| discriminate LSV].
      eapply rw_cells_transport; [exact DFR| exact MU4W| exact WM4|].
      lazymatch goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in change n with v end.
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.read_window; cbn [disjoint_from];
               unfold SA_V_SIZE in VLO; lia) ]. }
    assert (ZC4 : rw_cells psegsAS m4 (ac_s1 F + 80) [C8 zw]).
    { eapply rw_cells_transport; [exact ZC| exact MU4W| exact WM4|].
      lazymatch goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in change n with v end.
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.ItemFlagFrameA.read_window; cbn [disjoint_from];
               unfold SA_V_SIZE in VLO; lia) ]. }
    assert (GLB4 : glob_shzSA m4).
    { pose proof MC4 as (LA4 & LBL4 & errv4 & V4' & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14
                         & IB24 & IB34 & ERR4 & SPC4 & MEMI4 & STK4 & AUX4 & RTC4 & SZ04 & SW4 & SHZV4 & GLOB4 & REST4).
      exact GLOB4. }

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.flg_post45.
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
    exists fc, m4, (flag_vmc c (to_bytes (d_prog d))).
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ret45.
      exists y1, y5, t1, t2, y11, y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, FR.
      unfold arm_regsSA. rewrite RPE. rewrite <- BV.
      first [ (destruct (fst (flagDA d)); reflexivity) ]. }
    split; [exact FRM|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.st45c,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.frame45.
      split; [exact FP|]. split; [exact MC4|].
      split; [split; [exists lo, mid; exact DFR4| exact ZC4]|].
      split; [exact DFK4|]. split; [exact MI4| exact GLB4]. }
    split.
    { assert (VS8 : V_A F + SA_V_SIZE <= ac_s1 F - 8) by first [ lia ].
      exact (IOK45 F RNG m m4 bs VIM VS8 IO MU4). }
    split; [exact PARM|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.room45.
      split; [exact AR|]. split; [exact GZR|].
      split; [exact (mf_transA 0 0 d0 d (snd (flagDA d)) MF
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.flagDA_mf d LE) ltac:(lia) ltac:(lia))|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitSimSA.flagDA_dinv d DI LE)| exact CAP]. }
    split; [exact EH|].
    first [ (unfold flag_vmc; destruct c; reflexivity)
          | (unfold flag_vmc; vmcbn; reflexivity)
          | (unfold pws, flag_vmc; destruct c; reflexivity) ].
  Qed.
End Arm45SitesSA.
