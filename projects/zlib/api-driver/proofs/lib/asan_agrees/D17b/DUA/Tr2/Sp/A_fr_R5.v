(*               (row A_S02_R,               ),             the r2 twin of the 11-15 ASan                     (e11 base); it
   proves Seg/A_S02_R's frag_R_stmtA (the top Seg/A_S02_R_proof discharges its premises). FORCED r2 changes: imports
   (Seg/A_SegBase and Seg/A_S02_R; A_fr_FL dropped); the entry register file hregsA with s3 = 8208 and s4 = the config
   length; A_tr_Rpre's r2 arguments (FB, CL); flags_slotsA without the status word; the exit over lregs0 with FB.
       lines (the side goals by kind, lias without unneeded disjunctions, the zero cells by Forall_inv) are marked in
   place. The 11-15 header follows. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over the mover's
   twin (kept beside as .source), PORTED TO THE ORIGINAL by                                (an ordered list of
   substitutions with counts; the tool's text is the record of every change). A LABELLED       of
   Orig/DUA/Sp/ASpFrags r0 (its statements are with            for ruling): it proves that text's frag_R_stmtA and
   changes no statement.
   WHAT DIFFERS FROM THE TWIN: the frame words [T : atrsA] and sprivXA; the repeat head's register file is the
   original's (s2, s3 free, s4 = the config pointer; A_tr_J.lregs0); the walk A_tr_Rpre is run over the frame the
   predicate opens to (ASpKitF.sprivXA_open, ASpKitR.aflo_splitA) and closed by A_fr_R4.rpre_closeA over the same
   scratch words; the binds are A_tr_closeA.implMDA_bindDA (the twin cited the patched A_fr_FL's copy); the loop
   head / teardown labels are A_tr_R.A_TR_RLOOP / A_TR_RTD (= ASpFrags.A_TR_LOOP / A_TR_TD). *)
(*            ((e) the ASan spine, r0 DRAFT,           , over ArmStmtA r10 / A_minvA r5): frag_R_proofA, part 4: the repeat
   initialisation up to the first malloc (r_preA, closed by A_fr_R4.rpre_closeA) and the fragment itself. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitE0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpKitR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_fr_R4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S02_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA A_sitesA ArmReadA ASpKitTD A_tr_closeA.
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

(*     (             ; as            's AU A_fr_R5         ): vm_wf does not read d_t, so it is proved once over a variable
   state and the use below is one cheap exact (the record rebuilt in place made frag_R_proofA's Qed 2.5 s) *)
Lemma vm_wf_sd_tA {T H : Type} (d : dstate aptrA T H) (x : T) : vm_wf d -> vm_wf (sd_t d x).
Proof. destruct 1; constructor; assumption. Qed.

Section FrR5.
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
  #[local] Abbreviation RENT := (RentA hp AI glob_shzA).

  #[local] Ltac ksc MU := eapply rw_cells_munchD; [eassumption| exact MU|];
    cbn [rblk_ws disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, A_V_OFF in *;
    repeat split; lia.

  #[local] Abbreviation RENT4 := (RentA hp AI glob_shzA).
  (*     (             ): a constr_eq premise match, and lia first without the context's disjunctive facts *)
  Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
  Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

  (** the repeat initialisation, A_tr_Rpre: from the repeat head to dsl_begin's first malloc entry *)
  Lemma r_preA : forall F K SPE RNG (d : DS) st m T sv rep
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop),
    spctx_okA F K SPE -> fpA F RNG -> RepHeadA AI glob_shzA F RNG d st m -> sprivXA F SPE T sv m -> slots_invA F K T ->
    d_prog d = k_prog K -> d_cfg d = k_cfg K ->
    vm_wf (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                        (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
    0 <= rep < k_repeats K -> frm0 fc ->
    (forall armed ms,
       RENT F K SPE (set_repA T rep) sv m RNG A_TR_RM1 8208 8208 0 [] 0 0 0 0 armed
            (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                          (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) st RNG ms ->
       Q ms) ->
    ExecF.evtF psegs RNG Q
      (MS (hregsA F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 (wz 8208) (wz (zlength (k_cfg K))) x28 x29 x30 x31) FR
          (wz A_TR_REP) fc None m (seg_rom psegs)).   (* r2 (Seg/A_S02_R): s3 = 8208, s4 = the config length *)
  Proof.
    intros F K SPE RNG d st m T sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc Q
      SP FP RH SPR SLI DP DCF VMWF RR FRM KQ.
    set (dF := fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) in *.
    pose proof RH as ((vjunk & VJ & VJS) & SZV & S0 & HP & BASE & VHU).
    destruct S0 as ((armed & ARB & ARMC) & FAR & IH & SCI & SCO & SCD & SCW).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & KR & KSM).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. rewrite <- ES1 in TS.
    unfold ARM_STACK_A in ALS.
    pose proof BASE as (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & GLOBS & SHWD & PENV).
    pose proof AEF as (AE1 & AE2 & AE3 & _).
    pose proof GLOBS as (_ & _ & SZI0 & _).
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    destruct (aflo_splitA _ _ _ _ _ (aframe_loA _ _ _ _ _ _ _ _ _ AF0)) as (SLP & SLR & SLS).
    pose proof SLI as (ECFG & EPAY & EPLEN & ECL & EREP & EC03 & ETER & ESM & ERNG).
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1f).
    destruct (v_region_splitA _ _ _ VJ VJS) as (j0 & j1 & VC).
    pose proof VHU as (VHW & VHR).
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F [] [] m (ac_buf F) ltac:(unfold LBa; rewrite !app_nil_r; exact HP)
                  ltac:(apply in_or_app; left; exact INB)) as (BKb & _ & BBb).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKb.
    pose proof (vw_prog_len _ VMWF) as WPL. pose proof (vw_cfg_len _ VMWF) as WCL. pose proof (vw_alloc_n _ VMWF) as WAN.
    pose proof (vw_prog _ VMWF) as WPB. pose proof (vw_cfg _ VMWF) as WCB.
    cbn [dF fresh_dstate d_prog d_cfg d_alloc_n] in WPL, WCL, WAN, WPB, WCB.
    assert (SR : 0 <= seed_of (nth 1 (k_cfg K) 0) < 2^64).
    { unfold seed_of. assert (B : 0 <= nth 1 (k_cfg K) 0 < 256).
      { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
        exact (proj1 (Forall_forall _ _) WCB _ (nth_In _ _ LT)). }
      assert (X : 0 <= Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0) < 2^64) by (apply PropExec.Z_lxor_range; lia).
      destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0)) 0); lia. }
    assert (ZB : 0 <= zb (k_terse K) < 2) by (destruct (k_terse K); cbn; lia).
    (* the walk *)
    change (hregsA F SPE rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 (wz 8208) (wz (zlength (k_cfg K))) x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) x1 x5 x6 x7 (wz rep) x11 x12 x13
              x14 x15 x16 x17 x18 (wz 8208) (wz (zlength (k_cfg K))) x28 x29 x30 x31).
    change (wz A_TR_REP) with (wz A_TR_REP0).
    (* r2 (my A_tr_R         ): A_tr_Rpre takes FB and the config length CL (11-15: SHF, FB and the config pointer) *)
    apply (A_tr_Rpre MSETR RNG Q (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) rep (zlength (k_cfg K))
             (d_alloc_n d) T X0 (wz (at_rep T)) (wz (d_sched32 d)) j0 j1 (repeat (Z_to_bv 8 0) 48) m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31).
    (*     (             ): the constr_eq match first; the exact list never on the continuation (a `forall`); the side
       goals in three sentences by kind, their lias without the unneeded disjunctions (one 13.2 s sentence before) *)
    all: try sassum_ce.
    (* the run constants' bounds over their own facts (spctx_okA's tail, the buffer block, vm_wf), lia_nd if not *)
    all: try (lazymatch goal with
         | |- 0 <= at_pay _ < _ => rewrite EPAY; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb WPL WCL WAN KR KSM SR; lia) | lia_nd ]
         | |- 0 <= at_pay_len _ < _ => rewrite EPLEN; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb WPL WCL WAN KR KSM SR; lia) | lia_nd ]
         | |- 0 <= at_cfg_len _ < _ => rewrite ECL; unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb WPL WCL WAN KR KSM SR; lia) | lia_nd ]
         | |- 0 <= ac_cfg _ < _ => unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb WPL WCL WAN KR KSM SR; lia) | lia_nd ]
         | |- 0 <= at_cfg _ < _ => rewrite ECFG; unfold zlength in *;   (* r2: A_tr_Rpre reads the frame word *)
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb WPL WCL WAN KR KSM SR; lia) | lia_nd ]
         | |- 0 <= at_repeats _ < _ => rewrite EREP; first [ (clear - KR; lia) | lia_nd ]
         | |- 0 <= at_terse _ < _ => rewrite ETER; first [ (destruct (k_terse K); cbn; lia) | lia_nd ]
         | |- 0 <= at_step_max _ < _ => rewrite ESM; first [ (clear - KSM; lia) | lia_nd ]
         | |- 0 <= at_seed _ < _ => rewrite ERNG; exact SR
         | |- 0 <= zlength _ < _ => unfold zlength in *;
             first [ (clear - BUF1 BUF2 BUF3 BSZ BKb WPL WCL WAN KR KSM SR; lia) | lia_nd ]
         | |- _ mod 8 = 0 => unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia_nd
         end).
    all: try (lazymatch goal with
         | |- _ <= _ < _ => lia_nd
         | |- HIGHMEM_LO + _ <= _ => unfold HIGHMEM_LO; lia_nd
         | |- V_A _ + _ <= _ => unfold V_A, A_V_OFF; lia_nd
         | |- _ <= _ => lia_nd
         | |- amem_rng _ _ => unfold amem_rng, V_A, A_V_OFF, SHB, HIGHMEM_LO; destruct FKF as [FK|FK]; [left| right]; lia_nd
         end).
    (* the exact list by goal head first (a failing `exact` against another head's hypothesis unfolds both), then the
       whole list as the fallback, never on the continuation (a `forall`) *)
    all: try (lazymatch goal with
         | |- rw_cells _ _ _ _ => first [ exact SLP | exact SLR | exact SLS | exact VC | exact IH | exact AE2 ]
         | |- shz0 _ _ _ _ => first [ exact SZV | exact SZI0 ]
         | |- shw _ _ _ _ => exact VHW
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTC
         | |- mem_inv _ _ => exact MEMI
         | |- rng _ _ _ => first [ exact FP3 | exact FP6 | exact RS1f | (eapply ExecF.rng_sub'; [exact FP1| lia_nd]) ]
         | |- @eq Z _ _ => unfold V_A, A_V_OFF; reflexivity
         end).
    (* the fallback list: never on the continuation, nor on the kinds the next two sentences close *)
    all: try (lazymatch goal with
              | |- forall _, _ => fail
              | |- rng _ _ _ => fail
              | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng _ _ _ => fail
              | |- stk_shz0 _ _ _ _ => fail
              | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => fail
              | |- _ => idtac end;
              first [ exact SLP | exact SLR | exact SLS | exact VC | exact SZV
                   | exact VHW | exact IH | exact SZI0 | exact AE2 | exact RTC | exact MEMI | exact VIM | exact FP3
                   | exact S1H | exact RS1f
                   | (eapply ExecF.rng_sub'; [exact FP1| lia_nd]) | exact FP6
                   | (unfold V_A, A_V_OFF; reflexivity) ]).
    all: try (lazymatch goal with
         | |- rng _ _ 352 =>
             assert (TOP2 : ac_s1 F + 352 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F))
               by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top, page_round_up_Z; rewrite <- SP0;
                   Z.div_mod_to_equations; lia_nd);
             eapply ExecF.rng_sub'; [exact FP1| lia_nd]
         end).   (*      one sentence per kind *)
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng _ (_ + 16) _ =>
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact VHR| |];
             unfold vhullA_lo, vhullA_hi, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, VSIZE, V_A, A_V_OFF;
             rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia_nd   (*      the side 0 <= 3 by lia *)
         end).
    all: try (lazymatch goal with
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng _ _ _ =>
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng; eapply ExecF.rng_sub; [exact FP4| |];
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
               shadow_of, SHB;
             rewrite !Z.shiftr_div_pow2 by lia_nd; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia_nd
         end).
    all: lazymatch goal with
         | |- forall _, _ => idtac
         | |- shw _ _ _ _ =>
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD];
             unfold A_DSLC_LO, A_DSLC_HI; lia_nd
         | |- stk_shz0 _ _ _ _ =>
             unfold stk_shz0, ARM_STACK_A in *;
             eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0]; lia_nd
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ =>
             eapply A_zallocA.stk_mapped; [exact STK| lia_nd| lia_nd| lia_nd]
         | |- _ => idtac
         end.
    (* the state at the first malloc entry *)
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 VZ SLP' SLR' SLS' IHC' AEF' MU WM MI' SZS' MAP'.
    apply ExecF.evtF_done.
    destruct (rpre_closeA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO
                ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF LR_HP_NONE F K SPE RNG d st m m' T sv rep X0 hv0 sn0 sw0 h20 fsv0
                y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 x18 y28 y29 y30 y31 FR fc
                SP FP RH FSZ AF0 SR0 AK0 SLI DP DCF VMWF FRM VZ SLP' SLR' SLS' IHC' MU WM MI' SZS') as (armed' & RT).
    exact (KQ armed' _ RT).
  Qed.

  (** frag_R: rinitD = the fresh D-state, then z_beginD's four dsl_zalloc calls and the statics' tput *)
  Lemma frag_R_proofA : frag_R_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf hp AI glob_shzA.
  Proof.
    unfold frag_R_stmtA.
    intros F K SPE RNG d st m T sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc
      SP FP RH SPR SLI UW RSV DP DCF DA VMWF RR FRM.
    set (dF := fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                 (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) in *.
    set (T' := set_repA T rep).
    assert (SLI' : slots_invA F K T') by exact SLI.
    unfold rinitD. apply A_zallocA.implMDA_getD. apply implMDA_put_bindA.
    cbn [dtD_begin zlib_targetDA zlib_targetD]. unfold z_beginD.
    (* block 1, after the repeat initialisation *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_closeA.implMDA_bindDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_IN) _ dF st
              (fun r st' RNG' ms' => fst r = true /\ exists armed (p1 : aptrA) A1, snd r = A_zallocA.zgrantA dF p1 8208
                 /\ RENT F K SPE T' sv m RNG A_TR_RM2 16400 16400 8208 [(p1, A1, 8208)] (A1 + 16) 0 0 0 armed (snd r) st' RNG' ms')).
    { apply A_zallocA.implMDA_prefix.
      apply (r_preA F K SPE RNG d st m T sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 FR fc _
               SP FP RH SPR SLI DP DCF VMWF RR FRM).
      intros armed ms RE.
      apply (r_step1A RESV hp AI glob_shzA MSETR GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
               ACI_BUF PENV_ZK F K SPE T' sv m RNG armed dF st RNG ms _ SP UW RSV SLI' RE).
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists armed, p, A. split; [reflexivity| exact RE']. }
    intros a1 d1 st1 RNG1 ms1 (EA1 & armed & p1 & A1 & ED1 & RE1). cbn [fst snd] in *. subst a1 d1.
    (* block 2 *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_closeA.implMDA_bindDA RNG1 (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_OUT) _ _ st1
              (fun r st' RNG' ms' => fst r = true /\ exists (p2 : aptrA) A2,
                 snd r = A_zallocA.zgrantA (A_zallocA.zgrantA dF p1 8208) p2 16400
                 /\ RENT F K SPE T' sv m RNG A_TR_RM3 32784 32784 24608 [(p2, A2, 16400); (p1, A1, 8208)] (A1 + 16) (A2 + 16) 0 0
                         armed (snd r) st' RNG' ms')).
    { apply (r_step2A RESV zstepD hp AI glob_shzA MSETR GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
               ACI_BUF PENV_ZK F K SPE T' sv m RNG armed _ st1 RNG1 ms1 p1 A1 _ SP UW RSV SLI' RE1).
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists p, A. split; [reflexivity| exact RE']. }
    intros a2 d2 st2 RNG2 ms2 (EA2 & p2 & A2 & ED2 & RE2). cbn [fst snd] in *. subst a2 d2.
    (* block 3 *)
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_closeA.implMDA_bindDA RNG2 (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_DICT) _ _ st2
              (fun r st' RNG' ms' => fst r = true /\ exists (p3 : aptrA) A3,
                 snd r = A_zallocA.zgrantA (A_zallocA.zgrantA (A_zallocA.zgrantA dF p1 8208) p2 16400) p3 32784
                 /\ RENT F K SPE T' sv m RNG A_TR_RM4 32784 32784 57392 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
                         (A1 + 16) (A2 + 16) (A3 + 16) 0 armed (snd r) st' RNG' ms')).
    { apply (r_step3A RESV zstepD hp AI glob_shzA MSETR GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
               ACI_BUF PENV_ZK F K SPE T' sv m RNG armed _ st2 RNG2 ms2 p1 p2 A1 A2 _ SP UW RSV SLI' RE2).
      intros p A st' RNG' ms' RE'. split; [reflexivity|]. exists p, A. split; [reflexivity| exact RE']. }
    intros a3 d3 st3 RNG3 ms3 (EA3 & p3 & A3 & ED3 & RE3). cbn [fst snd] in *. subst a3 d3.
    (* block 4, to the first loop test *)
    set (d3 := A_zallocA.zgrantA (A_zallocA.zgrantA (A_zallocA.zgrantA dF p1 8208) p2 16400) p3 32784) in *.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_tr_closeA.implMDA_bindDA RNG3 (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz DslZlib.SC_WIN) _ d3 st3
              (fun r st' RNG' ms' => fst r = true /\
                 exists (p4 : aptrA) A4 (c' : vmc) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
                        (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
                 snd r = A_zallocA.zgrantA d3 p4 32784
                 /\ ms' = MS (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) y1 y5 y6 y7 y10
                                     y11 y12 y13 y14 y15 y16 y17 (wz (A4 + 16)) (wz 32784) (wz (zlength (k_cfg K))) y28 y29 y30 y31)
                             FR' (wz (if 0 <? zlength (k_prog K) then A_TR_RLOOP else A_TR_RTD)) fc' None m' (seg_rom psegs)
                 /\ fp_le RNG RNG' /\ fpA F RNG' /\ frm0 fc'
                 /\ RSTAB F SPE RNG' (A_zallocA.zgrantA d3 p4 32784) st' m' T' sv
                          [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] A4 armed
                 /\ VAT psegs m' (V_A F) c' /\ mv_arena c' = A4
                 /\ vm_rel hp (ac_pay F) (ac_cfg F) (A_zallocA.zgrantA d3 p4 32784) c' /\ vm_wf (A_zallocA.zgrantA d3 p4 32784)
                 /\ rw_cells psegs m' AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m' AddrA.d_sc_out [C8 (wz (A2 + 16))]
                 /\ rw_cells psegs m' AddrA.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m' AddrA.d_sc_win [C8 (wz (A4 + 16))]
                 /\ AHEAPa (ac_L F) RNG' (psa_m st')
                      (map to_ablock (ac_lb F ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]) ++ ac_fk F) m'
                 /\ presFA AI F (winFA F SPE) m m')).
    { apply (r_step4A RESV zstepD hp AI glob_shzA MSETR GS_FRAME GS_SPINE ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
               ACI_BUF PENV_ZK F K SPE T' sv m RNG armed d3 st3 RNG3 ms3 p1 p2 p3 A1 A2 A3 _ SP UW RSV SLI' ltac:(reflexivity)
               ltac:(reflexivity) RE3).
      intros p A st' RNG' c' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR' fc' m' LE FP' FRM' RS' V' EAR REL WF
        S1 S2 S3 S4 HP' PR'.
      split; [reflexivity|].
      exists p, A, c', y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
      split; [reflexivity|]. split; [reflexivity|]. repeat (split; [assumption|]). exact PR'. }
    intros a4 d4 st4 RNG4 ms4 (EA4 & p4 & A4 & c' & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29
                               & y30 & y31 & FR' & fc' & m' & ED4 & EMS & LE & FP' & FRM' & RS4 & V4 & EAR4 & REL4 & WF4 & SC1 & SC2
                               & SC3 & SC4 & HP4 & PR4).
    cbn [fst snd] in *. subst a4 d4 ms4.
    (* the statics' tput, then the fragment's post *)
    unfold DslPrimD.tput, DslPrimD.modify, modifyD. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. cbv beta.
    split; [exact LE|].
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, (wz (A4 + 16)), (wz 32784), (wz (zlength (k_cfg K))),
      y28, y29, y30, y31, FR', fc', m', T'.
    split; [reflexivity|]. split; [exact FRM'|].
    pose proof RS4 as (CH4 & PZ4 & AR4 & ARMC4 & FAR4 & IH4 & SZV4 & BASE4 & VHU4 & SPR4).
    split.
    { exists c', [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)], armed, p1, p2, p3, p4, A1, A2, A3, A4.
      (*      the four zero cells by Forall_inv / Forall_inv_tail (inversion's equality terms made the Qed 2.65 s) *)
      pose proof (Forall_inv PZ4) as Z4. pose proof (Forall_inv (Forall_inv_tail PZ4)) as Z3.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail PZ4))) as Z2.
      pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail PZ4)))) as Z1.
      cbv beta in Z1, Z2, Z3, Z4. cbn [ab3_addr ab3_size fst snd] in Z1, Z2, Z3, Z4.
      split; [exact V4|]. split; [exact REL4|].
      split; [first [exact (vm_wf_sd_tA _ _ WF4) | (destruct WF4; constructor; assumption)]|].
      split; [rewrite EAR4; exact CH4|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact HP4|].
      split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
      split; [exact AR4|]. split; [exact ARMC4|]. split; [exact FAR4|]. split; [exact IH4|].
      split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|]. split; [exact SC4|].
      split; [exact SZV4|]. split; [exact BASE4| exact VHU4]. }
    split; [exact SPR4|]. split; [exact SLI'|]. split; [reflexivity|].
    split; [intros af FS; exact FS| exact PR4].   (* r2: flags_slotsA has one flag word, no status (Seg/A_S02_R) *)
  Qed.

End FrR5.
