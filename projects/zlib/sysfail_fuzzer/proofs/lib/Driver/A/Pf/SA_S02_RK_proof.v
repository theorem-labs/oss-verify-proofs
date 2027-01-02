(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S02_R SA_S02_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitSA ASpPresSA RelroLawsAS KillKeepSA ExitAS SA_tr_J SA_tr_R A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ZGrantKitSA SA_fr_R SA_fr_R2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section FragsRKProofSA.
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
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.RelroLawsAS.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  

  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zsiteSA.zpresSA AI LB sp (V_A F) m m' ->
    AHEAPa L RNG st LB0 m -> AHEAPa L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m'.
   
  Hypothesis LR_HP_NONE : hp None 0.
   
  Hypothesis AMK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMapKeepA.AI_mapkeep AI.

  Lemma frag_R_keep_proofSA :
    frag_R_keep_stmtSA RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp AI.
  Proof.
    unfold frag_R_keep_stmtSA.
    intros F K SPE RNG d st m k s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc
      SP FP RH SPR SLI UW RSV DP DCF DA VMWF RR FRM.
    set (dF := fresh_dstate
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
                    zser_def zser_inf zser_gz zser_fd)
                 (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) in *.
    set (s' := set_repSA s rep).
    unfold rinitD. apply implMDA_getDSA.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillKeepSA.implMDA_bindDS RNG _ _ d st
              (fun r st1 R1 ms1 => r = (tt, dF) /\ st1 = st /\ R1 = RNG
                 /\ ms1 = MS (hregsSA F SPE k rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31) FR
                             (wz SA_REPEAT_HEAD) fc None m (seg_rom psegsAS))).
    { unfold DslMonad.putD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
      apply ExecF.evtF_done. repeat split; reflexivity. }
    intros a d1 st1 R1 ms1 (Ea & E1 & E2 & E3). subst st1 R1 ms1. injection Ea as Ea1 Ea2. subst a d1.
    cbn [dtD_begin OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_beginS.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillKeepSA.implMDA_bindDS RNG _ _ dF st
              (fun r st' RNG' ms' => fst r = true /\ exists armed (p1 : aptrA) A1, snd r = zgrantSA dF p1 SA_ZSZ_A
                 /\ RentSA AI hp F SPE k s' sv m RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM2 SA_ZSZ_B SA_ZSZ_A
                      [(p1, A1, SA_ZSZ_A)] (A1 + 16) 0 0 0 armed (snd r) st' RNG' ms')).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ExitAS.implMDA_prefixSA RNG _ st _
                (fun ms => exists armed, RentSA AI hp F SPE k s' sv m RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM1
                                             SA_ZSZ_A 0 [] 0 0 0 0 armed dF st RNG ms)).
      - eapply r_preSA; try eassumption. all: try reflexivity.
        intros armed ms RE. exists armed. exact RE.
      - intros ms (armed & RE). eapply r_step1SA; try eassumption.
        intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists armed, p, A. split; [reflexivity| exact RE']. }
    intros a1 d1 st1 RNG1 ms1 (EA1 & armed & p1 & A1 & ED1 & RE1). cbn [fst snd] in *. subst a1 d1.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillKeepSA.implMDA_bindDS RNG1 _ _ _ st1
              (fun r st' RNG' ms' => fst r = true /\ exists (p2 : aptrA) A2, snd r = zgrantSA (zgrantSA dF p1 SA_ZSZ_A) p2 SA_ZSZ_B
                 /\ RentSA AI hp F SPE k s' sv m RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM3 SA_ZSZ_C
                      (SA_ZSZ_A + SA_ZSZ_B) [(p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] (A1 + 16) (A2 + 16) 0 0 armed (snd r) st' RNG' ms')).
    { eapply r_step2SA; try eassumption.
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists p, A. split; [reflexivity| exact RE']. }
    intros a2 d2 st2 RNG2 ms2 (EA2 & p2 & A2 & ED2 & RE2). cbn [fst snd] in *. subst a2 d2.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillKeepSA.implMDA_bindDS RNG2 _ _ _ st2
              (fun r st' RNG' ms' => fst r = true /\ exists (p3 : aptrA) A3,
                 snd r = zgrantSA (zgrantSA (zgrantSA dF p1 SA_ZSZ_A) p2 SA_ZSZ_B) p3 SA_ZSZ_C
                 /\ RentSA AI hp F SPE k s' sv m RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RM4 SA_ZSZ_C
                      (SA_ZSZ_A + SA_ZSZ_B + SA_ZSZ_C) [(p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]
                      (A1 + 16) (A2 + 16) (A3 + 16) 0 armed (snd r) st' RNG' ms')).
    { eapply r_step3SA; try eassumption.
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists p, A. split; [reflexivity| exact RE']. }
    intros a3 d3 st3 RNG3 ms3 (EA3 & p3 & A3 & ED3 & RE3). cbn [fst snd] in *. subst a3 d3.
    set (d3 := zgrantSA (zgrantSA (zgrantSA dF p1 SA_ZSZ_A) p2 SA_ZSZ_B) p3 SA_ZSZ_C) in *.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillKeepSA.implMDA_bindDS RNG3 _ _ d3 st3
              (fun r st' RNG' ms' => fst r = true /\
                 exists (p4 : aptrA) A4 (c' : vmc) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                        (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                 snd r = zgrantSA d3 p4 SA_ZSZ_C
                 /\ ms' = MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                                (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RTEST) y5 y6 y7 y10 y11 y12 y13 y14 y15
                                y16 y17 (wz SA_ZSZ_C) (wz (A4 + 16)) (wz (pk_cfg_len k)) y28 y29 y30 y31)
                             FR' (wz AddrAS.f_tramp_sysm_reset) fc' None m' (seg_rom psegsAS)
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' /\ fpA F RNG' /\ frm0 fc'
                 /\ RstabSA F SPE RNG' (zgrantSA d3 p4 SA_ZSZ_C) st' m' k s' sv
                      [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] A4 armed
                 /\ (forall b, In b [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)] ->
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (ab3_addr b) (ab3_addr b + ab3_size b)
                       /\ 16 <= ab3_size b)
                 /\ VAT psegsAS m' (V_A F) c' /\ mv_arena c' = A4 /\ vmc_wf c'
                 /\ vm_rel hp (ac_pay F) (ac_cfg F) (zgrantSA d3 p4 SA_ZSZ_C) c' /\ vm_wf (zgrantSA d3 p4 SA_ZSZ_C)
                 /\ rw_cells psegsAS m' AddrAS.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegsAS m' AddrAS.d_sc_out [C8 (wz (A2 + 16))]
                 /\ rw_cells psegsAS m' AddrAS.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegsAS m' AddrAS.d_sc_win [C8 (wz (A4 + 16))]
                 /\ AHEAPa (ac_L F) RNG' (psa_m st')
                      (map to_ablock (ac_lb F ++ [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)])
                       ++ ac_fk F) m'
                 /\ presFA AI F (winFSA F SPE) m m' /\ astr_keepSA m m')).
    { eapply r_step4SA; try eassumption.
      intros p A st' RNG' c' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR' fc' m' LE FP' FRM' RS' BL' V' EAR WF'
        REL' VW' S1 S2 S3 S4 HP' PR' AK'.
      split; [reflexivity|].
      exists p, A, c', y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
      split; [reflexivity|]. split; [reflexivity|].
      split; [exact LE|]. split; [exact FP'|]. split; [exact FRM'|]. split; [exact RS'|]. split; [exact BL'|].
      split; [exact V'|]. split; [exact EAR|]. split; [exact WF'|]. split; [exact REL'|]. split; [exact VW'|].
      split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact HP'|].
      split; [exact PR'| exact AK']. }
    intros a4 d4 st4 RNG4 ms4 (EA4 & p4 & A4 & c' & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29
                               & y30 & y31 & FR' & fc' & m4 & ED4 & EMS & LE & FP4 & FRM4 & RS4 & BL4 & V4 & EAR4 & WFC4 & REL4
                               & WF4 & S41 & S42 & S43 & S44 & HP4 & PR4 & AK4).
    cbn [fst snd] in *. subst a4 d4 ms4.
    set (d4 := zgrantSA d3 p4 SA_ZSZ_C) in *.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.KillKeepSA.implMDA_bindDS RNG4 _ _ d4 st4
              (fun r st' R' ms' => r = (d_t d4, d4) /\ st' = st4 /\ R' = RNG4
                 /\ ms' = MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_J.lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F)
                                (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RTEST) y5 y6 y7 y10 y11 y12 y13 y14 y15
                                y16 y17 (wz SA_ZSZ_C) (wz (A4 + 16)) (wz (pk_cfg_len k)) y28 y29 y30 y31)
                             FR' (wz AddrAS.f_tramp_sysm_reset) fc' None m4 (seg_rom psegsAS))).
    { unfold DslPrimD.tget, DslMonad.pureD. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret.
      apply ExecF.evtF_done. repeat split; reflexivity. }
    intros a5 d5 st5 R5 ms5 (Ea & E1 & E2 & E3). subst st5 R5 ms5. injection Ea as Ea1 Ea2. subst a5 d5.
    unfold DslPrimD.tput, DslPrimD.modify, DslMonad.modifyD.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_ret. cbv beta.
    match goal with |- context [sd_t d4 ?t] => set (t' := t) end.
     
    pose proof RS4 as (_ & _ & _ & _ & _ & _ & _ & BASE4 & _ & _).
    pose proof BASE4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GLOB4 & _).
    pose proof GLOB4 as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZSYS & _) & _).
    assert (DA4 : d_arena d4 = [(p4, SA_ZSZ_C); (p3, SA_ZSZ_C); (p2, SA_ZSZ_B); (p1, SA_ZSZ_A)]).
    { subst d4 d3 dF. cbn. reflexivity. }
    eapply (r_resetSA AI GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF hp
              F K SPE k s' sv m RNG4 d4 st4 t' c' p1 p2 p3 p4 A1 A2 A3 A4 armed
              y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR' fc' m4).
    all: try eassumption.
    all: try (subst t'; reflexivity).
     
    intros m5 z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 BG SPR5 PR5 AK5.
    cbv beta. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_of_le; exact LE|].
    exists (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_tr_R.SA_TR_RTEST), z5, z6, z7, z12, z13, z14, z15, z16, z17,
      (wz SA_ZSZ_C), (wz (A4 + 16)), (wz (pk_cfg_len k)), z28, z29, z30, z31, FR', fc', m5, s'.
    pose proof REL4 as (_ & EPL & EPC & _).
    split.
    { rewrite EPL, EPC. subst d4 d3 dF. reflexivity. }
    split; [exact FRM4|]. split; [exact BG|]. split; [exact SPR5|]. split; [exact SLI|].
    split; [reflexivity|]. split; [intros af FS; exact FS|]. split; [exact PR5|].
    split; [| split; [exact (proj1 (proj2 AK5))| exact (proj2 (proj2 AK5))]].
    intros (sa & SA & OK). exists sa. split; [| exact OK].
    eapply ASpKitSA.rw_cells_eqon; [exact SA|]. intros x Hx. rewrite cb_size_40001SA in Hx. exact (proj1 AK5 x ltac:(lia)).
  Qed.
End FragsRKProofSA.
