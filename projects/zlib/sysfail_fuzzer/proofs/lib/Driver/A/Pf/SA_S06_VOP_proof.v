(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge Cells Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ArmReadLemA A_minvA ASpKitSA ASpKitFSA ASpCloseSA AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts DslRunDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_runsiteSA A_vsiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J SA_tr_VF SA_tr_V.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S06_VOP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.
Module NSm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.

 
Lemma rw_cells_pickSA {rc : runConstT} : forall m A pre c post,
  rw_cells psegsAS m A (pre ++ c :: post) -> rw_cells psegsAS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [W2 W3]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite (cells_bytes_length _ W1) in Hb.
  rewrite cells_size_app in Hw. cbn [cells_size] in Hw.
  apply rw_cells_of_parts.
  - cbn. split; [exact W2| exact I].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - eapply wr_at_sub; [exact Hw| lia| cbn [cells_size]; lia].
Qed.



Lemma sprivSA_wordsSA {rc : runConstT} : forall F SPE k s sv m, sprivSA F SPE k s sv m ->
  rw_cells psegsAS m (ac_sp F + 88) [C8 (wz SA_FMT_UNKNOWN)] /\ rw_cells psegsAS m (ac_sp F + 96) [C8 (wz SA_VOP_TABLE)]
  /\ rw_cells psegsAS m (ac_sp F + 104) [C8 (wz SA_FMT_ALLOCS)] /\ rw_cells psegsAS m (ac_sp F + 264) [C8 (wz SA_FMT_SHORT)].
Proof.
  intros F SPE k s sv m ((X & sh & sn & st & pad & B) & _).
  split; [| split; [| split]].
  all: lazymatch goal with |- rw_cells _ _ (ac_sp ?F0 + ?o) [?c] =>
         destruct (cell_at_split (sa_tr_slot_cells (ac_fr F0) (shadow_of (ac_fr F0)) (ac_fr F0) k (ps_af s) (ps_rep s) X sh sn st pad)
                     (Z.to_nat o) c c ltac:(reflexivity)) as (pre & post & E & S & _);
         rewrite E in B; apply rw_cells_pickSA in B; rewrite S in B; rewrite Z2Nat.id in B by lia; exact B end.
Qed.

Section SegVOPSA.
Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation VPOST := (vpostSA librep hp AI).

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
   
  Hypothesis HCHK : forall sub, 1 <= sub <= 7 ->
    V_check_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI sub.
  Hypothesis HSNAP : V_snap_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
   
  Hypothesis HVNOTE : vnote_siteA_stmt librep hp AI.

  

  Lemma V_headSA : forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (k : saconst) (s : pslotsSA) (sv : svregsSA)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> dconstSA K d -> d_fe d <> d_pc d ->
    let sub := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d) in
    ExecF.evtF psegsAS RNG
      (fun ms' => exists m' : mem,
           ms' = MS (lregsSA F SPE x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
                            x16 x17 x19 x20 x21 x28 x29 x30 x31)
                    FR (wz (if sub =? 8 then SA_V_ALLOCS else if sub =? 0 then SA_V_SNAP else SA_V_CHK)) fc None m'
                    (seg_rom psegsAS)
           /\ MINV F RNG (sd_pc d (d_pc d + 1)) st m' /\ sprivSA F SPE k s sv m' /\ presFA AI F (winFSA F SPE) m m'
           /\ 0 <= sub < 256)
      (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          FR (wz SA_VOP_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC NE sub.
    destruct MI as (c & MC).
    pose proof (SA_Vkit.vop_ctx_ofSA librep hp AI F K SPE RNG d st m c SP FP MC) as VCX.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof REL as (E1 & E2 & E3 & _ & E5 & _).
    pose proof (vw_cur _ WF) as CUR.
    unfold SA_V_SIZE in VLO.
     
    destruct (VCX ltac:(lia)) as ((KVI & KVB & KV8 & KV0 & KWFC & KMEMI & KRV & KPB & KPL & KPCF & KFEL & KSZP & KRP & KFPR & KBSR
                                   & KSEPP & KSEPS & _) & _ & _).
    assert (SUBB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = sub)
      by (unfold sub; rewrite E3; apply zbyte_at_to_bytesA; [exact (vw_prog _ WF)| lia]).
    assert (SR : 0 <= sub < 256) by (unfold sub; eapply DslRunDFacts.znth_range; exact (vw_prog _ WF)).
     
    assert (CL : forall m1, VAT psegsAS m1 (V_A F) (set_pc c (mv_pc c + 1)) -> munch [(V_A F + 16, V_A F + 24)] m m1 ->
                   wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
                   MINV F RNG (sd_pc d (d_pc d + 1)) st m1 /\ sprivSA F SPE k s sv m1 /\ presFA AI F (winFSA F SPE) m m1).
    { intros m1 V1 MU1 WM1 MI1.
      assert (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_pc d (d_pc d + 1)) (set_pc c (mv_pc c + 1))).
      { clear - REL E3. rewrite E3. first [vm_rel_fromA REL| unfold set_pc; vm_rel_fromA REL]. }
      assert (WF1 : vm_wf (sd_pc d (d_pc d + 1))).
      { clear - WF CUR NE. destruct WF; constructor; dvcbnA; try assumption; lia. }
      assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 16, V_A F + 24)]).
      { constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]. }
      eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d (sd_pc d (d_pc d + 1)) st m m1
                k s sv c (set_pc c (mv_pc c + 1)) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU1 WM1 MI1);
        [ eapply stk_munchA; [exact STK| exact MU1| exact WM1| cbn; split; [lia| exact I]]
        | exact WVS | unfold ARM_STACK_A in ALS; lia | lia | exact V1 | exact REL1 | exact WF1 | reflexivity.. | first [exact GZB | exact (proj1 GZB)] ]. }
     
    change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
    eapply (SA_tr_VF RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) c (to_bytes (d_prog d)) m FR fc);
      [ exact KVI | exact KVB | exact KV0 | exact KWFC | exact KMEMI | exact KRV | exact KPB | exact KPL
      | rewrite E3, E5; clear - CUR NE; lia
      | exact KFEL | exact KSZP | exact KRP | exact KFPR | exact KBSR | exact KSEPP | exact KSEPS
      | | | ].
    - intros m1 HB V1 MU1 WM1 MI1. apply ExecF.evtF_done.
      destruct (CL m1 V1 MU1 WM1 MI1) as (MI2 & SPR2 & PR2).
      exists m1. split; [| split; [exact MI2| split; [exact SPR2| split; [exact PR2| exact SR]]]].
      rewrite SUBB in HB. unfold fregsS. rewrite E1, E3, E5, HB. reflexivity.
    - intros m1 HB V1 MU1 WM1 MI1. apply ExecF.evtF_done.
      destruct (CL m1 V1 MU1 WM1 MI1) as (MI2 & SPR2 & PR2).
      exists m1. split; [| split; [exact MI2| split; [exact SPR2| split; [exact PR2| exact SR]]]].
      rewrite SUBB in HB. unfold fregsS. rewrite E1, E3, E5, HB. reflexivity.
    - intros m1 HB8 HB0 V1 MU1 WM1 MI1. apply ExecF.evtF_done.
      destruct (CL m1 V1 MU1 WM1 MI1) as (MI2 & SPR2 & PR2).
      exists m1. split; [| split; [exact MI2| split; [exact SPR2| split; [exact PR2| exact SR]]]].
      rewrite SUBB in HB8, HB0 |- *. unfold fregsS. rewrite E1, E3, E5.
      replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact HB8).
      replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact HB0).
      reflexivity.
  Qed.

  

  Lemma V_allocsSA : forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (k : saconst) (s : pslotsSA) (sv : svregsSA)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> dconstSA K d ->
    SegBaseSA.vroomA d -> frm0 fc -> d_fe d <> d_pc d ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d) = 8 ->
    implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F SPE RNG k s sv m)
      (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          FR (wz SA_VOP_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC ROOM FRM NE S8.
    assert (CUR0 : d_pc d <= d_fe d).
    { pose proof MI as (c0 & MC0). apply MemInvAc_iff in MC0. destruct MC0 as (LA0 & LBL0 & errv0 & MO0).
      destruct MO0 as (_ & _ & WF0 & _). exact (proj1 (proj2 (vw_cur _ WF0))). }
    set (d1 := sd_pc d (d_pc d + 1)).
     
    unfold dsl_vopD.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d st
                (fun r s' RNG' ms' => r = (Z.to_N (d_fe d - d_pc d), d) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold fr_avail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros av d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d st
                (fun r s' RNG' ms' => r = (8, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold dsl_u8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. rewrite S8. auto. }
    intros sb d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS. cbn [Z.eqb Pos.eqb]. cbv iota.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d1 st
                (fun r s' RNG' ms' => r = (d1, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.getD.
      first [apply ImplAKit.implMDA_ret| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD; apply ImplAKit.implMDA_ret].
      apply ExecF.evtF_done. auto. }
    intros d2 d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
     
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headSA F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
                                     x28 x29 x30 x31 FR fc SP FP MI SPR DC NE)|].
    cbv zeta. rewrite S8. cbn [Z.eqb Pos.eqb]. cbv iota.
    intros ms1 (m1 & -> & MI1 & SPR1 & PR1 & _). fold d1 in MI1.
     
    destruct MI1 as (c & MC). pose proof MC as MCc. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    unfold SA_V_SIZE in VLO.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E21 & _).
    pose proof (vw_alloc_n _ WF) as RAN. pose proof (vw_alloc_base _ WF) as RAB. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof CNT as (_ & CNT2 & _).
    pose proof (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & FRNG).
    destruct (sprivSA_wordsSA F SPE k s sv m1 SPR1) as (WU & WT & WA & WS).
    change (lregsSA F SPE x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz 8) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
                    x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz 8) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
              x16 x17 x19 x20 x21 x28 x29 x30 x31).
    eapply (SA_tr_V8 RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (d_alloc_n d1) c (wz (d_sched32 d1)) m1 FR fc);
      [ exact VIM | unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia | exact V | exact WFC | exact MEMI | exact FP6
      | exact CNT2 | lia
      | first [ eapply ExecF.rng_sub'; [exact FP3| unfold PAEF_BLOCK; vm_compute; split; congruence]
              | eapply ExecF.rng_sub'; [exact FP2| unfold PAEF_BLOCK; vm_compute; split; congruence]
              | eapply ExecF.rng_sub'; [exact FP4| unfold PAEF_BLOCK; vm_compute; split; congruence]
              | eapply ExecF.rng_sub'; [exact FP5| unfold PAEF_BLOCK; vm_compute; split; congruence] ]
      | exact WA | eapply ExecF.rng_sub'; [exact FRNG| lia] | ].
    intros y12 Y12. apply ExecF.evtF_done.
    rewrite E21 in Y12.
    assert (ATR : 0 <= alloc_this_repeat d1 < 2^32 /\ bv_unsigned y12 mod 2^32 = alloc_this_repeat d1).
    { unfold alloc_this_repeat, m32, ones32. rewrite Y12. change 4294967295 with (Z.ones 32).
      rewrite Z.land_ones by lia. split; [apply Z.mod_pos_bound; lia| reflexivity]. }
    assert (OB1 : d_out_bytes d1 + 239 < 2^63) by (subst d1; dvcbnA; lia).
    assert (LN1 : (1 <= length (udecZ (alloc_this_repeat d1)) <= 24)%nat).
    { assert (UA : forall f v, (length (udigits_aux v f) <= f)%nat).
      { induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
        destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
      unfold udecZ, dec_fuel. destruct (alloc_this_repeat d1 =? 0) eqn:E; cbn [length]; [lia|].
      change (udigits_aux (alloc_this_repeat d1) 24)
        with (if alloc_this_repeat d1 =? 0 then [] else udigits_aux (alloc_this_repeat d1 / 10) 23 ++ [48 + alloc_this_repeat d1 mod 10]).
      rewrite E. rewrite length_app. cbn [length]. pose proof (UA 23%nat (alloc_this_repeat d1 / 10)). lia. }
     
    unfold lregs0S, SA_DSL_VNOTE.
    eapply A_uwhookA.implMDA_post_evtU.
    { eapply (HVNOTE (run_ctxSA F) RNG d1 st m1 c PFm.FMT_allocs _ [PLm.PA_u (alloc_this_repeat d1)] SA_FMT_ALLOCS (ac_sp F) []).
      - exact (run_ctx_siteSA F K SPE SP).
      - exact (fpA_runSA F K SPE RNG SP FP).
      - exact (minvc_to_runSA librep hp AI F K SPE k s sv RNG d1 st m1 c SP SPR1 MCc).
      - exact SMF0.
      - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; [exact R1| exact N1].
      - cbn [run_ctxSA ac_sp]. unfold ARM_STACK_A, NSm.NOTE_STACK_A. lia.
      - cbn [run_ctxSA ac_sp]. unfold zlength. cbn [length]. lia.
      - pose proof (proj2 (spctx_s1SA F K SPE SP)) as A32. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
      - vm_compute. reflexivity.
      - cbn [NSm.args_staticA NSm.arg_staticA app]. split; [exact ATR| exact I].
      - apply PLNm.line_allocs. exact (proj1 ATR).
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. clear - LN1. lia.
      - lazymatch goal with |- Forall _ ?l => change (KFm.bytes_ok l) end.
        repeat first [apply KFm.bytes_ok_app| apply KFm.bytes_ok_s| apply KFm.bytes_ok_udecZ| apply KFm.bytes_ok_cons; [lia|]| apply KFm.bytes_ok_nil].
      - exact OB1.
      - exact FRM. }
    cbv beta. intros [[] d3] s3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                                            & EMS & FRM3 & ED3 & MI3 & PR3 & MU3 & WM3 & KEEP3).
    cbn [snd] in ED3, MI3 |- *. subst ms3.
    assert (RP : ret_pc (wz (addr! (AddrAS.f_target_run + 0x930))) = wz (addr! (AddrAS.f_target_run + 0x930))).
    { apply ret_pc_even.
      - vm_compute. split; congruence.
      - vm_compute. reflexivity. }
    rewrite RP.
    eapply (SA_tr_J_stub RNG3 _ (addr! (AddrAS.f_target_run + 0x930))); [right; left; reflexivity|].
    apply ExecF.evtF_done.
    split; [exact LE3|].
    exists (wz (addr! (AddrAS.f_target_run + 0x930))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x19, x20, x21, (wz 1),
      t3, t4, t5, t6, FR3, fc3, m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [| split].
    - eexists.
      eapply (minvc_from_runSA librep hp AI F K SPE RNG3 d3 s3 m1 m3 _ (ac_sp F) SP ltac:(lia));
        [ exact STK | exact SZ0 | exact SW | exact MU3 | exact WM3 | exact MI3 ].
    - eapply (sprivSA_presFA AI F K SPE (winVA F) k s sv m1 m3 SP SPR1); [| exact (win_privSA_winVA F K SPE SP)].
      eapply (presFA_from_runSA AI F K SPE m1 m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3].
    - eapply presFA_trans; [exact PR1|].
      eapply presFA_weaken;
        [eapply (presFA_from_runSA AI F K SPE m1 m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3]|].
      intros a Ha. apply winVA_winFSA. exact Ha.
  Qed.

  

  Lemma V_shortSA : forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (k : saconst) (s : pslotsSA) (sv : svregsSA)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> dconstSA K d ->
    SegBaseSA.vroomA d -> frm0 fc -> d_fe d = d_pc d ->
    implMDA RNG (dsl_vopD psa_so set_so_psa TGT d) st (VPOST F SPE RNG k s sv m)
      (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          FR (wz SA_VOP_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC ROOM FRM EQ.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    unfold SA_V_SIZE in VLO.
    pose proof REL as (_ & _ & E3 & _ & E5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK. pose proof (vw_n_fail _ WF) as RFAIL. pose proof (vw_out_bytes _ WF) as ROB.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & FRNG).
    destruct (sprivSA_wordsSA F SPE k s sv m SPR) as (WU & WT & WA & WS).
     
    unfold dsl_vopD.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d st
                (fun r s' RNG' ms' => r = (Z.to_N (d_fe d - d_pc d), d) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold fr_avail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros av d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with true by (symmetry; apply N.eqb_eq; rewrite EQ, Z.sub_diag; reflexivity).
    set (d1 := sd_n_chk d (d_n_chk d + 1)).
    set (d2 := sd_failed (sd_n_fail d1 (d_n_fail d1 + 1)) true).
    unfold chk_enter, chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
    lazymatch goal with |- implMDA _ _ _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG _ _ d st (fun r s' RNG' ms' => r = (tt, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. subst d1. auto. }
    intros [] d' s' RNG' ms' (E1 & -> & -> & ->). injection E1 as E1. subst d'. cbv beta.
    lazymatch goal with |- implMDA _ _ _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG _ _ d1 st (fun r s' RNG' ms' => r = (tt, d2) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. subst d2. auto. }
    intros [] d' s' RNG' ms' (E2 & -> & -> & ->). injection E2 as E2. subst d'. cbv beta.
     
    apply A_zallocA.implMDA_prefix.
    change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
    eapply (SA_tr_VH RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) c m FR fc);
      [ exact VIM | unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia | exact V | exact WFC | exact MEMI | exact FP6
      | exact WS | eapply ExecF.rng_sub'; [exact FRNG| lia] | right; unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia
      | rewrite E3, E5; exact EQ | rewrite E18; lia | rewrite E19; lia | ].
    intros m1 V1 MU1 WM1 MI1. apply ExecF.evtF_done.
     
    assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (fail_vmcSA (chk_vmcSA c))).
    { clear - REL. subst d2 d1. unfold fail_vmcSA, chk_vmcSA. vm_rel_fromA REL. }
    assert (WF2 : vm_wf d2).
    { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by lia. assert (C2 : 0 <= d_n_fail d + 1 < 2^63) by lia.
      clear - WF C1 C2. subst d2 d1. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 120, V_A F + 140)]).
    { constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]. }
    assert (CL : MemInvA librep hp AI F RNG d2 st m1 /\ sprivSA F SPE k s sv m1 /\ presFA AI F (winFSA F SPE) m m1).
    { eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m1
                k s sv c (fail_vmcSA (chk_vmcSA c)) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU1 WM1 MI1);
        [ eapply stk_munchA; [exact STK| exact MU1| exact WM1| cbn; split; [lia| exact I]]
        | exact WVS | unfold ARM_STACK_A in ALS; lia | lia | exact V1 | exact REL2 | exact WF2 | reflexivity.. | first [exact GZB | exact (proj1 GZB)] ]. }
    destruct CL as ((c2 & MC2) & SPR1 & PR1).
    pose proof MC2 as MO2. apply MemInvAc_iff in MO2. destruct MO2 as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK2 & _ & _ & SZ02 & SW2 & _).
    assert (OB2 : d_out_bytes d2 + 239 < 2^63) by (subst d2 d1; dvcbnA; lia).
     
    unfold lregs0S, SA_DSL_VNOTE.
    eapply A_uwhookA.implMDA_post_evtU.
    { eapply (HVNOTE (run_ctxSA F) RNG d2 st m1 c2 PFm.FMT_expect_short _ [] SA_FMT_SHORT (ac_sp F) []).
      - exact (run_ctx_siteSA F K SPE SP).
      - exact (fpA_runSA F K SPE RNG SP FP).
      - exact (minvc_to_runSA librep hp AI F K SPE k s sv RNG d2 st m1 c2 SP SPR1 MC2).
      - exact SMF0.
      - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; [exact R1| exact N1].
      - cbn [run_ctxSA ac_sp]. unfold ARM_STACK_A, NSm.NOTE_STACK_A. lia.
      - cbn [run_ctxSA ac_sp]. unfold zlength. cbn [length]. lia.
      - pose proof (proj2 (spctx_s1SA F K SPE SP)) as A32. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
      - vm_compute. reflexivity.
      - exact I.
      - apply PLNm.line_expect_short.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
      - lazymatch goal with |- Forall _ ?l => change (KFm.bytes_ok l) end.
        repeat first [apply KFm.bytes_ok_app| apply KFm.bytes_ok_s| apply KFm.bytes_ok_cons; [lia|]| apply KFm.bytes_ok_nil].
      - exact OB2.
      - exact FRM. }
    cbv beta. intros [[] d3] s3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                                            & EMS & FRM3 & ED3 & MI3 & PR3 & MU3 & WM3 & KEEP3).
    cbn [snd] in ED3, MI3 |- *. subst ms3.
    assert (RP : ret_pc (wz (addr! (AddrAS.f_target_run + 0x73c))) = wz (addr! (AddrAS.f_target_run + 0x73c))).
    { apply ret_pc_even.
      - vm_compute. split; congruence.
      - vm_compute. reflexivity. }
    rewrite RP.
    eapply (SA_tr_J_stub RNG3 _ (addr! (AddrAS.f_target_run + 0x73c))); [left; reflexivity|].
    apply ExecF.evtF_done.
    split; [exact LE3|].
    exists (wz (addr! (AddrAS.f_target_run + 0x73c))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x19, x20, x21, (wz 1),
      t3, t4, t5, t6, FR3, fc3, m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [| split].
    - eexists.
      eapply (minvc_from_runSA librep hp AI F K SPE RNG3 d3 s3 m1 m3 _ (ac_sp F) SP ltac:(lia));
        [ exact STK2 | exact SZ02 | exact SW2 | exact MU3 | exact WM3 | exact MI3 ].
    - eapply (sprivSA_presFA AI F K SPE (winVA F) k s sv m1 m3 SP SPR1); [| exact (win_privSA_winVA F K SPE SP)].
      eapply (presFA_from_runSA AI F K SPE m1 m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3].
    - eapply presFA_trans; [exact PR1|].
      eapply presFA_weaken;
        [eapply (presFA_from_runSA AI F K SPE m1 m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3]|].
      intros a Ha. apply winVA_winFSA. exact Ha.
  Qed.

  

  Lemma V_unknownSA : forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (k : saconst) (s : pslotsSA) (sv : svregsSA) (sub : Z)
      (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> dconstSA K d ->
    d_out_bytes d + 239 < 2^63 -> d_n_fail d + 2 < 2^63 -> frm0 fc -> 9 <= sub < 256 ->
    implMDA RNG (bindD (vop_checkD psa_so set_so_psa TGT sub) (fun ok => if ok then DslPrimD.ret tt else chk_fail) d) st
      (VPOST F SPE RNG k s sv m)
      (MS (lregsSA F SPE x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          FR (wz SA_V_UNKNOWN) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m k s sv sub x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR DC OB NF FRM SB.
    destruct MI as (c & MC). pose proof MC as MCc. apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & FRNG).
    destruct (sprivSA_wordsSA F SPE k s sv m SPR) as (WU & WT & WA & WS).
    assert (LN1 : (1 <= length (udecZ sub) <= 24)%nat).
    { assert (UA : forall f v, (length (udigits_aux v f) <= f)%nat).
      { induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
        destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
      unfold udecZ, dec_fuel. destruct (sub =? 0) eqn:E; cbn [length]; [lia|].
      change (udigits_aux sub 24) with (if sub =? 0 then [] else udigits_aux (sub / 10) 23 ++ [48 + sub mod 10]).
      rewrite E. rewrite length_app. cbn [length]. pose proof (UA 23%nat (sub / 10)). lia. }
     
    eapply (KillKeepSA.implMDA_bindDS RNG _ _ d st
              (fun r s' RNG' ms' => chk_midSA librep hp AI F SPE RNG k s sv m r s' RNG' ms' /\ dconstSA K (snd r))).
    2:{ intros ok d3 s3 RNG3 ms3 (H3 & DC3).
        exact (chk_finishSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG k s sv m ok d3 s3 RNG3 ms3 SP FP DC3 H3). }
    unfold vop_checkD.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d st
                (fun r s' RNG' ms' => r = (Z.to_N (d_fe d - d_pc d), d) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold fr_avail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros av d1 s1 RNG1 ms1 (E1 & -> & -> & ->). injection E1 as -> ->. cbv beta zeta.
    unfold DSL_VOP_DIGEST, DSL_VOP_COUNT, DSL_VOP_LAST, DSL_VOP_LIVE, DSL_VOP_SLOT, DSL_VOP_OBJ, DSL_VOP_ALLOC.
    do 7 (replace (sub =? _) with false by (symmetry; apply Z.eqb_neq; lia)).
     
    apply A_zallocA.implMDA_prefix.
    change (lregsSA F SPE x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 (wz sub) x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
    eapply (SA_tr_VU RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) m FR fc);
      [ exact MEMI | exact WU | eapply ExecF.rng_sub'; [exact FRNG| lia] | ].
    apply ExecF.evtF_done.
    unfold lregs0S, SA_DSL_VNOTE.
     
    eapply KillKeepSA.implMDA_bindDS.
    { eapply (HVNOTE (run_ctxSA F) RNG d st m c PFm.FMT_expect_unknown _ [PLm.PA_u sub] SA_FMT_UNKNOWN (ac_sp F) []).
      - exact (run_ctx_siteSA F K SPE SP).
      - exact (fpA_runSA F K SPE RNG SP FP).
      - exact (minvc_to_runSA librep hp AI F K SPE k s sv RNG d st m c SP SPR MCc).
      - exact SMF0.
      - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; [exact R1| exact N1].
      - cbn [run_ctxSA ac_sp]. unfold ARM_STACK_A, NSm.NOTE_STACK_A. lia.
      - cbn [run_ctxSA ac_sp]. unfold zlength. cbn [length]. lia.
      - pose proof (proj2 (spctx_s1SA F K SPE SP)) as A32. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
        split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
      - vm_compute. reflexivity.
      - cbn [NSm.args_staticA NSm.arg_staticA app]. split; [split; [lia| rewrite unsigned_lit by lia; apply Z.mod_small; lia]| exact I].
      - apply PLNm.line_expect_unknown; lia.
      - vm_compute. reflexivity.
      - unfold zlength. rewrite !length_app. cbn [length DslBytes.s]. lia.
      - lazymatch goal with |- Forall _ ?l => change (KFm.bytes_ok l) end.
        repeat first [apply KFm.bytes_ok_app| apply KFm.bytes_ok_s| apply KFm.bytes_ok_udecZ| apply KFm.bytes_ok_cons; [lia|]| apply KFm.bytes_ok_nil].
      - exact OB.
      - exact FRM. }
    cbv beta. intros [] d3 s3 RNG3 ms3 (LE3 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
                                          & EMS & FRM3 & ED3 & MI3 & PR3 & MU3 & WM3 & KEEP3).
    cbn [snd] in ED3, MI3. subst ms3.
    apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done.
    assert (RP : ret_pc (wz SA_FAIL_TAIL) = wz SA_FAIL_TAIL).
    { apply ret_pc_even.
      - unfold SA_FAIL_TAIL. vm_compute. split; congruence.
      - unfold SA_FAIL_TAIL. vm_compute. reflexivity. }
    rewrite RP.
    split; [split|].
    - exact LE3.
    - exists (wz SA_FAIL_TAIL), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, x19, x20, (wz 1), t3, t4, t5, t6, FR3, fc3, m3.
      split; [reflexivity|]. split; [exact FRM3|]. split; [| split; [| split]].
      + eexists.
        eapply (minvc_from_runSA librep hp AI F K SPE RNG3 d3 s3 m m3 _ (ac_sp F) SP ltac:(lia));
          [ eassumption | eassumption | eassumption | exact MU3 | exact WM3 | exact MI3 ].
      + eapply (sprivSA_presFA AI F K SPE (winVA F) k s sv m m3 SP SPR); [| exact (win_privSA_winVA F K SPE SP)].
        eapply (presFA_from_runSA AI F K SPE m m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3].
      + eapply presFA_weaken;
          [eapply (presFA_from_runSA AI F K SPE m m3 (ac_sp F)); [exact SP| lia| exact PR3| exact MU3| exact WM3| exact KEEP3]|].
        intros a Ha. apply winVA_winFSA. exact Ha.
      + cbn [snd]. rewrite ED3. unfold NSm.vnote_dA. cbv zeta.
        destruct (d_terse d); [| destruct (262144 <? _)]; dvcbnA; lia.
    - cbn [snd]. rewrite ED3. unfold dconstSA in *. unfold NSm.vnote_dA. cbv zeta.
      destruct (d_terse d) eqn:ET; [| destruct (262144 <? _)]; dvcbnA; rewrite ?ET; exact DC.
  Qed.

  

  Lemma V_chkSA : forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
      (k : saconst) (s : pslotsSA) (sv : svregsSA) (sub : Z)
      (x1 x5 x6 x7 x10 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSA F SPE k s sv m -> slots_invSA F K k -> dconstSA K d ->
    dinv d -> SegBaseSA.vroomA d -> frm0 fc ->
    1 <= d_pc d -> 1 <= sub < 256 -> sub <> 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d - 1) = sub ->
    implMDA RNG
      (bindD chk_enter (fun _ => bindD (vop_checkD psa_so set_so_psa TGT sub) (fun ok => if ok then DslPrimD.ret tt else chk_fail)) d) st
      (VPOST F SPE RNG k s sv m)
      (MS (lregsSA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                  x16 x17 x19 x20 x21 x28 x29 x30 x31) FR (wz SA_V_CHK) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE RNG d st m k s sv sub x1 x5 x6 x7 x10 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM PC1 SB S8 SUBE.
    pose proof MI as MI0. destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    close_ctxSA F K SPE SP.
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    unfold SA_V_SIZE in VLO.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19 & _).
    pose proof (vw_n_chk _ WF) as RCHK.
    destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5).
    pose proof (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & FRNG).
    destruct (sprivSA_wordsSA F SPE k s sv m SPR) as (WU & WT & WA & WS).
    set (d2 := sd_n_chk d (d_n_chk d + 1)).
     
    unfold chk_enter, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
    lazymatch goal with |- implMDA _ _ _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG _ _ d st (fun r s' RNG' ms' => r = (tt, d2) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. subst d2. auto. }
    intros [] d' s' RNG' ms' (E & -> & -> & ->). injection E as E2. subst d'.
     
    assert (CLOSE : forall m1, VAT psegsAS m1 (V_A F) (chk_vmcSA c) -> munch [(V_A F + 120, V_A F + 128)] m m1 ->
                      wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
                      MemInvA librep hp AI F RNG d2 st m1 /\ sprivSA F SPE k s sv m1 /\ presFA AI F (winFSA F SPE) m m1).
    { intros m1 V1 MU1 WM1 MI1.
      assert (REL2 : vm_rel hp (ac_pay F) (ac_cfg F) d2 (chk_vmcSA c)).
      { clear - REL. subst d2. unfold chk_vmcSA. vm_rel_fromA REL. }
      assert (WF2 : vm_wf d2).
      { assert (C1 : 0 <= d_n_chk d + 1 < 2^63) by lia.
        clear - WF C1. subst d2. destruct WF; constructor; dvcbnA; try assumption; lia. }
      assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 120, V_A F + 128)]).
      { constructor; [left; cbn; unfold SA_V_SIZE; lia| constructor]. }
      eapply (frag_closeSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d d2 st m m1
                k s sv c (chk_vmcSA c) LA LBL errv _ (ac_sp F - 16) SP MO SPR MU1 WM1 MI1);
        [ eapply stk_munchA; [exact STK| exact MU1| exact WM1| cbn; split; [lia| exact I]]
        | exact WVS | unfold ARM_STACK_A in ALS; lia | lia | exact V1 | exact REL2 | exact WF2 | reflexivity.. | first [exact GZB | exact (proj1 GZB)] ]. }
    assert (POST : forall m1, presFA AI F (winFSA F SPE) m m1 ->
                     forall r s' RNG' ms', VPOST F SPE RNG k s sv m1 r s' RNG' ms' -> VPOST F SPE RNG k s sv m r s' RNG' ms').
    { intros m1 PR1 r s' RNG' ms' (LE & y1 & y5 & y6 & y7 & z10 & y11 & z12 & y13 & y14 & y15 & z16 & y17 & y19 & y20 & y21 & y27
                                   & y28 & y29 & y30 & y31 & FR' & fc' & m' & EMS & FRM' & MI' & SPR' & PR').
      split; [exact LE|].
      exists y1, y5, y6, y7, z10, y11, z12, y13, y14, y15, z16, y17, y19, y20, y21, y27, y28, y29, y30, y31, FR', fc', m'.
      split; [exact EMS|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact SPR'|].
      eapply presFA_trans; [exact PR1| exact PR']. }
    assert (DC2 : dconstSA K d2) by (clear - DC; subst d2; unfold dconstSA in *; dvcbnA; exact DC).
     
    apply A_zallocA.implMDA_prefix.
    change (lregsSA F SPE x1 x5 x6 x7 x10 (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
                    x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 (wz (ac_pay F)) (wz sub) (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              x16 x17 x19 x20 x21 x28 x29 x30 x31).
    eapply (SA_tr_VC RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) sub c m FR fc);
      [ exact VIM | unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia | exact V | exact WFC | exact MEMI | exact FP6
      | exact WT | eapply ExecF.rng_sub'; [exact FRNG| lia] | right; unfold VSIZE, SA_V_SIZE, ARM_STACK_A in *; lia | exact FP3
      | rewrite E18; lia | lia | lia | lia | | ].
     
    { intros m1 y10 y16 H9 V1 MU1 WM1 MI1.
      destruct (CLOSE m1 V1 MU1 WM1 MI1) as (MI2 & SPR1 & PR1).
      apply ExecF.evtF_done.
      eapply ImplAKit.implMDA_mono; [| exact (POST m1 PR1)].
      eapply (V_unknownSA F K SPE RNG d2 st m1 k s sv sub x1 x5 x6 x7 y10 (wz (ac_pay F)) (wz (d_fe d)) (wz (d_pc d - 1))
                (wz (d_pc d)) y16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc SP FP MI2 SPR1 DC2);
        [ subst d2; dvcbnA; lia | subst d2; dvcbnA; lia | exact FRM | lia ]. }
     
    intros m1 y10 y12 y16 HK V1 MU1 WM1 MI1.
    destruct (CLOSE m1 V1 MU1 WM1 MI1) as (MI2 & SPR1 & PR1).
    apply ExecF.evtF_done.
    pose proof (HCHK sub HK) as HC. unfold V_check_stmtSA in HC.
    eapply ImplAKit.implMDA_mono; [| exact (POST m1 PR1)].
    eapply (HC F K SPE RNG d2 st m1 k s sv x1 x5 x6 x7 y10 (wz (ac_pay F)) y12 (wz (d_fe d)) (wz (d_pc d - 1)) (wz (d_pc d))
              y16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc);
      [ exact SP | exact FP | exact MI2 | exact SPR1 | exact SINV | exact DC2
      | clear - DI RM1; subst d2; destruct DI as [W L A H0 HB HID]; constructor;
          [destruct W; constructor; dvcbnA; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]
      | unfold aroomSA; subst d2; dvcbnA; lia
      | exact FRM
      | subst d2; dvcbnA; exact PC1
      | subst d2; dvcbnA; exact SUBE
      | reflexivity | reflexivity | reflexivity | reflexivity ].
  Qed.

  

  Lemma frag_VOP_proofSA : frag_VOP_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
  Proof.
    unfold frag_VOP_stmtSA.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR SINV DC DI ROOM FRM.
    destruct (Z.eq_dec (d_fe d) (d_pc d)) as [EQ|NE].
    { exact (V_shortSA F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
               SP FP MI SPR DC ROOM FRM EQ). }
    destruct (Z.eq_dec (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d)) 8) as [S8|N8].
    { exact (V_allocsSA F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
               SP FP MI SPR DC ROOM FRM NE S8). }
    assert (CUR0 : 0 <= d_pc d <= d_fe d).
    { pose proof MI as (c0 & MC0). apply MemInvAc_iff in MC0. destruct MC0 as (LA0 & LBL0 & errv0 & MO0).
      destruct MO0 as (_ & _ & WF0 & _). pose proof (vw_cur _ WF0) as CU. lia. }
    set (sub :=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth (d_prog d) (d_pc d)) in *.
    set (d1 := sd_pc d (d_pc d + 1)).
    assert (DC1 : dconstSA K d1) by (subst d1; unfold dconstSA in *; dvcbnA; exact DC).
    assert (DI1 : dinv d1).
    { subst d1. destruct DI as [W L A H0 HB HID]. constructor;
        [destruct W; constructor; dvcbnA; try assumption; lia| exact L| exact A| exact H0| exact HB| exact HID]. }
    assert (ROOM1 : SegBaseSA.vroomA d1) by (subst d1; unfold SegBaseSA.vroomA in *; dvcbnA; exact ROOM).
     
    unfold dsl_vopD.
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d st
                (fun r s' RNG' ms' => r = (Z.to_N (d_fe d - d_pc d), d) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold fr_avail, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros av d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    replace (Z.to_N (d_fe d - d_pc d) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    lazymatch goal with |- implMDA _ (bindD ?MA _ _) _ _ ?M0 =>
      eapply (KillKeepSA.implMDA_bindDS RNG MA _ d st
                (fun r s' RNG' ms' => r = (sub, d1) /\ s' = st /\ RNG' = RNG /\ ms' = M0)) end.
    { unfold dsl_u8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.pureD.
      replace (d_fe d <=? d_pc d) with false by (symmetry; apply Z.leb_gt; lia).
      apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. auto. }
    intros sb d0 s0 RNG0 ms0 (E0 & -> & -> & ->). injection E0 as -> ->. cbv beta.
    unfold DSL_VOP_SNAP, DSL_VOP_ALLOCS.
    replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact N8).
     
    apply A_zallocA.implMDA_prefix.
    eapply ExecF.evtF_cut; [exact (V_headSA F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
                                     x28 x29 x30 x31 FR fc SP FP MI SPR DC NE)|].
    cbv zeta. fold sub. replace (sub =? 8) with false by (symmetry; apply Z.eqb_neq; exact N8).
    intros ms1 (m1 & -> & MI1 & SPR1 & PR1 & SR). fold d1 in MI1.
    apply ExecF.evtF_done.
    assert (POST : forall r s' RNG' ms', VPOST F SPE RNG k s sv m1 r s' RNG' ms' -> VPOST F SPE RNG k s sv m r s' RNG' ms').
    { intros r s' RNG' ms' (LE & y1 & y5 & y6 & y7 & z10 & y11 & z12 & y13 & y14 & y15 & z16 & y17 & y19 & y20 & y21 & y27
                            & y28 & y29 & y30 & y31 & FR' & fc' & m' & EMS & FRM' & MI' & SPR' & PR').
      split; [exact LE|].
      exists y1, y5, y6, y7, z10, y11, z12, y13, y14, y15, z16, y17, y19, y20, y21, y27, y28, y29, y30, y31, FR', fc', m'.
      split; [exact EMS|]. split; [exact FRM'|]. split; [exact MI'|]. split; [exact SPR'|].
      eapply presFA_trans; [exact PR1| exact PR']. }
    destruct (Z.eq_dec sub 0) as [S0|N0].
    -  
      rewrite S0. cbn [Z.eqb]. cbv iota.
      eapply ImplAKit.implMDA_mono; [| exact POST].
      eapply (HSNAP F K SPE RNG d1 st m1 k s sv x1 x5 x6 x7 (wz 8) (wz (ac_pay F)) (wz 0) (wz (d_fe d)) (wz (d_pc d)) (wz (d_pc d + 1))
                x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc SP FP MI1 SPR1 SINV DC1 DI1); [| exact FRM].
      unfold aroomSA. subst d1. unfold SegBaseSA.vroomA in ROOM. dvcbnA. destruct ROOM as (RM1 & RM2 & RM3 & RM4 & RM5). lia.
    -  
      replace (sub =? 0) with false by (symmetry; apply Z.eqb_neq; exact N0). cbv iota.
      eapply ImplAKit.implMDA_mono; [| exact POST].
      replace (wz (d_pc d)) with (wz (d_pc d1 - 1)) by (subst d1; dvcbnA; f_equal; lia).
      eapply (V_chkSA F K SPE RNG d1 st m1 k s sv sub x1 x5 x6 x7 (wz 8) x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
                SP FP MI1 SPR1 SINV DC1 DI1 ROOM1 FRM);
        [ subst d1; dvcbnA; lia | lia | exact N8 | subst d1 sub; dvcbnA; f_equal; lia ].
  Qed.

   
  Theorem SA_S06_VOP_proof : frag_VOP_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI.
  Proof using HCHK HSNAP HVNOTE LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF. exact frag_VOP_proofSA. Qed.
End SegVOPSA.
