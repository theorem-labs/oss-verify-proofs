(*               (row A_S02_R,               ),             the r2 twin of the 11-15 ASan                     (e11 base),
   11-15 names kept. FORCED r2 changes: as A_fr_R2 (imports; s4 = the config length; A_tr_R4's r2 arguments); and
   fresh_vmcA_wf over r2's fresh_vmcA (the config pointer is the frame word at_cfg T, the length the walk's CL). The decimal
         is the arena's live byte count (an             row).     lines as A_fr_R2, marked in place. The 11-15 header
   follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin (kept beside as .source), PORTED TO THE ORIGINAL by                                (an ordered list of
   substitutions with counts; the tool's text is the record of every change). It stands under a LABELLED       of
   Orig/DUA/Sp/ASpFrags r0 (frag_R_stmtA; no statement of that text changes).
   WHAT DIFFERS FROM THE TWIN: as                     (the frame words [T], sprivXA, way (A), the callee's window at
   the frame base, the original's register file); the fourth block's walk ends at the original's loop head or
   teardown (A_tr_R.A_TR_RLOOP / A_TR_RTD) with s2 = the block + 16, s3 = 32784, s4 = the config pointer;
   [fresh_vmcA_wf] is over the frame words and the config pointer. *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_R_proofA, part 2: the
   fourth block (r_step4A, ending at the first loop test) and V's fresh record's well-formedness. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ArmReadA ASpKitTD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibDA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).

Section FrR3.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis MSETR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis GS_SPINE : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** PenvA's memory half across an allocator call:          's A_ksiteA.penvA_m_zkeepA (H22), stated as given *)
  Hypothesis PENV_ZK : forall F LB sp m m' L RNG st LB0 L' RNG' st' LB',
    actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zpresA AI LB sp (V_A F) m m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m'.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.

  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation RSTAB := (RstabA glob_shzA).
  (*     (             ): the goal shapes lia is tried on after a walk's apply *)
  Local Ltac zgoal := lazymatch goal with
    | |- _ <= _ => idtac | |- _ < _ => idtac | |- _ <= _ < _ => idtac | |- _ <= _ <= _ => idtac
    | |- _ < _ <= _ => idtac | |- @eq Z _ _ => idtac | |- amem_rng _ _ => idtac end.
  Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
  #[local] Abbreviation RENT := (RentA hp AI glob_shzA).

  #[local] Ltac ksc MU := eapply rw_cells_munchD; [eassumption| exact MU|];
    cbn [rblk_ws disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, A_V_OFF in *;
    repeat split; lia.

  (** block 4: malloc(32784), the walk to the first loop test, the close *)
  Lemma r_step4A : forall F K SPE (T : atrsA) sv m0 RNG0 armed (d : DS) st RNG ms (p1 p2 p3 : aptrA) A1 A2 A3
      (Q1 : bool * DS -> PStateA -> footprint -> machine_state -> Prop),
    spctx_okA F K SPE -> unw_okA F SPE sv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> slots_invA F K T ->
    d_pc d = 0 -> d_prog d = k_prog K ->
    RENT F K SPE T sv m0 RNG0 A_TR_RM4 32784 32784 57392 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16)
         (A3 + 16) 0 armed d st RNG ms ->
    (forall (p : aptrA) A st' RNG' (c' : vmc) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
            (FR : bvmap 5 word) (fc : bv 32) (m' : mem),
       fp_le RNG0 RNG' -> fpA F RNG' -> frm0 fc ->
       RSTAB F SPE RNG' (A_zallocA.zgrantA d p 32784) st' m' T sv
             [(p, A, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] A armed ->
       VAT psegs m' (V_A F) c' -> mv_arena c' = A ->
       vm_rel hp (ac_pay F) (ac_cfg F) (A_zallocA.zgrantA d p 32784) c' -> vm_wf (A_zallocA.zgrantA d p 32784) ->
       rw_cells psegs m' AddrA.d_sc_in [C8 (wz (A1 + 16))] -> rw_cells psegs m' AddrA.d_sc_out [C8 (wz (A2 + 16))] ->
       rw_cells psegs m' AddrA.d_sc_dict [C8 (wz (A3 + 16))] -> rw_cells psegs m' AddrA.d_sc_win [C8 (wz (A + 16))] ->
       AHEAPa (ac_L F) RNG' (psa_m st')
         (map to_ablock (ac_lb F ++ [(p, A, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) ++ ac_fk F) m' ->
       presFA AI F (winFA F SPE) m0 m' ->
       Q1 (true, A_zallocA.zgrantA d p 32784) st' RNG'
         (MS (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) y1 y5 y6 y7 y10 y11 y12 y13
                     y14 y15 y16 y17 (wz (A + 16)) (wz 32784) (wz (zlength (k_cfg K))) y28 y29 y30 y31)
             FR (wz (if 0 <? zlength (k_prog K) then A_TR_RLOOP else A_TR_RTD)) fc None m' (seg_rom psegs))) ->
    ImplA.implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_WIN d) st Q1 ms.
  Proof.
    intros F K SPE T sv m0 RNG0 armed d st RNG ms p1 p2 p3 A1 A2 A3 Q1 SP UW RSV SLI DPC DPR RE KQ.
    destruct RE as (LE0 & FP & DL & c & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18 & y28 & y29 & y30 & y31
                    & FR & fc & m & -> & FRM & RS & BLA & V & WFC & REL & WF & SC1 & SC2 & SC3 & SC4 & HP & PR).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof REL as (_ & EPL & EPC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & ELIVE & _).
    change DslZlib.SC_WIN with (Z.to_N 32768).
    eapply (r_mallocA RESV AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF PENV_ZK
              F K SPE RNG d st m m0 T sv c [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (mv_arena c) armed (A1 + 16)
              (A2 + 16) (A3 + 16) 0 32768 A_TR_RM4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 (wz 32784) (wz (zlength (k_cfg K))) y28 y29 y30 y31
              FR fc Q1 SP FP UW RSV);
      [cbn; tauto| lia| lia| lia| exact RS| exact BLA| exact V| exact SC1| exact SC2| exact SC3| exact SC4| exact HP| exact PR|].
    intros p A junk st1 RNG1 m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 LE1 SOE RS1 V1 S1 S2 S3 S4 HP1 BLK BR RA RAS PR1 MI1.
    pose proof (fpA_monoA F RNG RNG1 LE1 FP) as FP1. pose proof FP1 as (FS1 & FSS1 & FI1 & FIS1 & FAK1 & FV1 & FVS1 & FFR1 & FFRS1).
    pose proof RS1 as (CH1 & PZ1 & AR1 & ARMC1 & FAR1 & IH1 & SZV1 & BASE1 & VHU1 & SPR1).
    pose proof BASE1 as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                         & GLOBS & SHWD & PENV).
    destruct (sprivXA_open _ _ _ _ _ SPR1) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & _ & _).
    destruct (aflo_splitA _ _ _ _ _ (aframe_loA _ _ _ _ _ _ _ _ _ AF0)) as (SLP & SLR & SLS).
    destruct (frame_ctxA _ _ _ _ SP FP1) as (S1L & S1H & RS1f).
    destruct (fresh_blockA AI _ _ _ _ _ p A 32784 HP1 ltac:(lia)) as (SZA & AWA & WSA & SAZ & RSA & BR').
    pose proof BR' as (BK & BN0 & BTOP & BM16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (DJF : A + 32784 <= ac_fr F \/ ac_fr F + 2048 <= A).
    { assert (IN : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
                         (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC))
                     (HB p A 32784 :: (map to_ablock (ac_lb F ++ [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) ++ ac_fk F)))
        by (right; apply in_or_app; right; exact FK5).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP1
                    (or_introl eq_refl) IN ltac:(discriminate)) as D. cbn in D.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in D. lia. }
    assert (TOP2 : ac_s1 F + 352 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0. Z.div_mod_to_equations. lia. }
    assert (SAS : Z.shiftr A 3 + SHB + 2 <= shadow_of (ac_s1 F - 4096)).
    { unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (SAL : SHB <= Z.shiftr A 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SZS : stk_shz0 psegs m1 (ac_s1 F) 4096).
    { unfold stk_shz0, ARM_STACK_A in *.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia. }
    assert (MAPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m1 (ac_s1 F - 4096) 4096)
      by (eapply A_zallocA.stk_mapped; [exact STK| lia| lia| lia]).
    assert (VF : V_A F + 656 <= ac_fr F + 2048) by (unfold V_A, A_V_OFF; lia).
    assert (EPC' : mv_pc c = 0) by (rewrite EPC; exact DPC).
    assert (EPL' : mv_prog_len c = zlength (k_prog K)) by (rewrite EPL, DPR; reflexivity).
    apply (A_tr_R4 MSETR RNG1 _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (zlength (k_cfg K)) A
             (Z.shiftr A 3 + SHB) (zlength (k_prog K)) T X0 c (wz (at_rep T)) (wz 0) junk m1 FR fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
             y18 t3 t4 t5 t6).
    all: try sassum_ce.
    (*     (             ): the list's non-exact closers first, one kind per sentence (lia only on Z goal shapes);
       the full list below stays as the fallback *)
    all: try first [ reflexivity | (rewrite ELIVE; exact DL) ].
    all: try (eapply ExecF.rng_sub'; [exact FS1| lia]).
    all: try (zgoal; first [ (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                           | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    all: try first [ exact BLK | exact RA | exact FV1 | exact FI1 ].   (*      the closing exacts first *)
    all: try (lazymatch goal with |- forall _, _ => fail | |- _ => idtac end;   (*      never on the continuation *)
              first [ exact SLP | exact SLR | exact SLS | exact V1 | exact WFC | exact BLK | exact SZA | exact AWA | exact WSA
                   | exact RA | exact SAZ | exact RSA | exact S4 | exact RTC | exact MI1 | exact VIM | exact SZS | exact MAPS | exact SAL | exact S1H | exact RS1f | exact EPC' | exact EPL' | reflexivity
                   | (rewrite ELIVE; exact DL) | exact FV1 | exact FI1
                   | (eapply ExecF.rng_sub'; [exact FS1| lia])
                   | (unfold amem_rng, SHB, HIGHMEM_LO; unfold V_A, A_V_OFF in *; lia)
                   | (unfold V_A, A_V_OFF, HIGHMEM_LO in *; lia) ]).
    intros m' z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 HD PL V' SCn SLP' SLR' SLS' MU WM MI' SZW MAP'.
    apply ExecF.evtF_done.
    destruct (r_closeA AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F SPE RNG1 d st1 m1 m' m0 T sv c [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] armed p A 32784
                AddrA.d_sc_win AOK FK5 ESP ltac:(lia) SAB ltac:(lia) ltac:(lia) ltac:(lia) RS1 BLA HP1 BR' PR1 HD PL MU WM MI'
                SZW)
      as (RS2 & BLA2 & HP2 & PR2).
    assert (SHL : 2147450880 <= shadow_of (ac_s1 F - 4096))
      by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
    apply (KQ p A st1 RNG1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_arena c A 90176)); try assumption.
    - fptr; eassumption.
    - reflexivity.
    - pose proof (A_sitesA.zgrowA_rel hp _ _ d c p A 32784 REL) as R2. unfold A_sitesA.zgrowA_c in R2.
      rewrite ELIVE, DL in R2. exact R2.
    - apply A_sitesA.zgrowA_wf; [exact WF| lia| lia].
    - ksc MU.
    - ksc MU.
    - ksc MU.
  Qed.

  (** V's record after the repeat initialisation is well formed. r2 (my A_tr_R.fresh_vmcA): the config pointer is the
      frame word at_cfg T, the config length the walk's CL (11-15: the pointer CP from s4, the length at_cfg_len T) *)
  Lemma fresh_vmcA_wf : forall T CL ab,
    0 <= at_pay T < 2^64 -> 0 <= at_pay_len T < 2^64 -> 0 <= at_cfg T < 2^64 -> 0 <= CL < 2^64 ->
    0 <= at_repeats T < 2^32 -> 0 <= at_terse T < 2^31 -> 0 <= at_step_max T < 2^64 -> 0 <= at_seed T < 2^64 ->
    0 <= ab < 2^32 -> vmc_wf (fresh_vmcA T CL ab).
  Proof.
    intros T CL ab P1 P2 P3 P4 P5 P6 P7 P8 P9.
    unfold fresh_vmcA. split; cbn; unfold zu64, zu32, zi31; try lia.
    all: try (unfold A_FNV_BASIS; lia).
    all: try apply repeat_length.
    all: repeat (constructor; [unfold hzero, h_wf, zi31, zu64; lia|]); try constructor.
  Qed.

End FrR3.
