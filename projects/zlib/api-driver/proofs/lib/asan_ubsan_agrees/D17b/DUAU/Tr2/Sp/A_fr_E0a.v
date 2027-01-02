(*                        (row AU_S09_E,               row 318; api r2         , ASAN+UBSAN pin                     ,
   lps         ):                            ,                 11-15 ASan+UBSan text                             (            unreplayed edition,
   md5                                 ) by                   k1 (=                          e1 + the            kit path rule): module paths
   only. Image values and forced changes: see the RETARGET notes below this header. *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                   (template md5         ): frag_E0a's proof, a composition (no machine step): it applies A_tr_E0a of                         Against the template: lregs0 and A_tr_E0a take no FNV-basis argument (a slot on the both image) *)
(*            ((e) the ASan spine, r0 DRAFT,           ): frag_E0a, dsl_end (A_tr_E0a), from the end of the teardown
   (every slot empty: the library holds no block; its statics are some cells) to EndedA: sc_in .. sc_win NULL, ihdr zero
   (__asan_memset), and V, the arena, the heap and the rest carried across dsl_end's window (ASpKitW.win_s: dsl.c's
   statics run, memset's stack window and its shadow). The library laws it uses are arm_machA's (ASpMach), stated here
   as Section hypotheses; ACI_DSLC is the form of          's G5 image-range hypothesis for dsl.c's statics. *)
(*             RETARGET r2 notes (changes after the port; the statement proved is ASpFrags.frag_E0a_stmtA, unchanged):
   - __asan_memset: the AU site sites/au/memsetA_spec_r2 (3442b88d) as Section Hypothesis MSET (R3), not CalleeR6a's MSETR;
   - frag_E0a_stmtA's r2 register list (x18 x19 x20 x22 x25); the walk A_tr_E0a over lregsA F (no lregs0 recast);
   - the scratch bases: cells 5 .. 9 of slot run 4 (s1 + 408) by ASpKitB.rw_cells_skipB / takeB, rewritten by slots_ctxA's four
     equalities found by name (11-15 slots_scA is dropped on AU,                   ); the spine slots reach s1 + 504 (TOP2);
   - asan_win's 64-aligned window: AddrAU.d_ihdr .. d_ihdr + 64 by name (11-15: a raw pair); tr_s1_cases at 1024 <= SPE;
     sprivA_munchG's AU frame premise through A_TR_REAL;
   -     /     (2): seven whole-context lia side goals clear to the arithmetic facts first (11.3 s -> under 1.5 s user). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpKitW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_E0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require memsetA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).

Section FrE0a.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  (*             r2: __asan_memset by the AU site (R3), as A_tr_E0a takes it *)
  Hypothesis MSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.memsetA_spec_r2.memsetA_spec_r2_stmt.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** arm_machA's gs_spineA / lr_emptyA / lr_staticsA / lr_fa_readyA *)
  Hypothesis GS_SPINE : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.SpineStmtA.glob_shzS m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO).
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e = 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) ->
    LBL = [] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = [].
  Hypothesis LR_STATICS : forall m d ps LA LBL, librep m d ps LA LBL ->
    (exists armed, 0 <= armed < 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl_alloc_armed [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 armed)])
    /\ (exists cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs = 48%nat /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr cs)
    /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])
    /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) /\ (exists w, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]).
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_ready [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 (Z_to_bv 8 1)].
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv.

  Lemma frag_E0a_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_E0a_stmtA librep hp AI glob_shzA.
  Proof.
    unfold frag_E0a_stmtA.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC HK FRM.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof SP as (AOK & FK5 & ES1 & ESP & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 1024 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    (*             r2: the AU spine slots reach s1 + 504 (11-15: s1 + 352) *)
    assert (TOP2 : ac_s1 F + 504 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top, page_round_up_Z.
      rewrite <- SP0. Z.div_mod_to_equations. lia. }
    unfold ARM_STACK_A in ALS.
    (* the library holds nothing; its statics are some cells *)
    destruct (LR_EMPTY _ _ _ _ _ LR HK) as [-> DB0].
    pose proof HP as HP0. rewrite app_nil_r in HP.
    destruct (LR_STATICS _ _ _ _ _ LR) as ((armed & ARB & ARMC) & (cs & CSS & CIc) & (w4 & C4) & (w3 & C3) & (w2 & C2) & (w1 & C1)).
    pose proof (LR_FA_READY _ _ _ _ _ LR) as FAR.
    destruct (GS_SPINE _ GLOB) as (GSS & SHWD).
    assert (BASE : BaseA glob_shzA F d st m) by (exists errv; repeat (split; [assumption|]); exact (proj1 PENA)).
    (* the walk's premises *)
    (*             r2: the scratch bases are cells 5 .. 9 of slot run 4 (s1 + 368): s1 + 408 = [scw; scd; sco; rep; sci]
       (11-15 slots_scA is dropped on AU:                   ) *)
    pose proof SPR as (P1 & _). destruct P1 as (_ & _ & _ & R4).
    unfold A_SLOT_RUN4, slotsA_run4, wcells in R4.
    pose proof (rw_cells_takeB _ _ _ 5 (rw_cells_skipB _ _ _ 5 R4)) as SLB. clear R4.
    cbn [firstn skipn map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize
         Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SLB.
    replace (ac_s1 F + 368 + 40) with (ac_s1 F + 408) in SLB by lia.
    pose proof SLI as (SCX & _). unfold slots_ctxA in SCX.
    repeat match type of SCX with _ /\ _ => let Hc := fresh "Sc" in destruct SCX as [Hc SCX] end.
    repeat match goal with
           | H : ta_scw s = _ |- _ => rewrite H in SLB; clear H
           | H : ta_scd s = _ |- _ => rewrite H in SLB; clear H
           | H : ta_sco s = _ |- _ => rewrite H in SLB; clear H
           | H : ta_sci s = _ |- _ => rewrite H in SLB; clear H end.
    assert (CI : rw_cells psegs m AddrAU.d_ihdr [CB 48 (cells_bytes cs)]) by (apply rw_cells_as_CB; [exact CIc| exact CSS]).
    pose proof GSS as (_ & _ & SZI0 & _).
    assert (SZI : shz psegs m AddrAU.d_ihdr 48) by (apply shz0_shz; [lia| lia| exact SZI0]).
    assert (AWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m AddrAU.d_ihdr 48).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists AddrAU.d_ihdr, (AddrAU.d_ihdr + 64). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia. }
    assert (WSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrAU.d_ihdr 48).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact FP4| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* the walk *)
    apply (A_tr_E0a MSET RNG _ F SPE (Z_to_bv 64 (ta_rep s)) w1 w2 w3 w4 (cells_bytes cs) m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    1, 2: lia.
    1: eapply ExecF.rng_sub'; [exact FP1| lia].
    1: exact SLB.
    1: exact C1.
    1: exact C2.
    1: exact C3.
    1: exact C4.
    1: exact CI.
    1: exact SZI.
    1: exact AWI.
    1: exact RTC.
    1: exact MEMI.
    1: unfold HIGHMEM_LO; lia.
    1: unfold stk_shz0, ARM_STACK_A in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
       lia.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia].
    1: eapply ExecF.rng_sub'; [exact FP3| lia].
    1: eapply ExecF.rng_sub'; [exact FP1| lia].
    1: exact WSR.
    intros m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Z1 Z2 Z3 Z4 ZI MU WM MI' SZS'.
    apply ExecF.evtF_done.
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    (* the window *)
    set (W := e0a_wsA (ac_sp F)) in MU.
    pose proof (div8_bounds (ac_sp F - 4096)) as D8a. pose proof (div8_bounds (ac_sp F)) as D8b.
    pose proof (div8_bounds (V_A F)) as D8c.
    assert (HWS : win_s F (ac_sp F - 4096) W).
    { subst W. unfold win_s, e0a_wsA.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      all: clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; first [ left; lia | right; left; lia | right; right; split; [lia|] ].
      rewrite nshz_val by (unfold HIGHMEM_LO in *; lia). rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (DJ : forall A k, (A + k <= AddrAU.d_fa_ready \/ AddrAU.d_sc_win + 32 <= A) -> (A + k <= ac_sp F - 4096 \/ ac_sp F <= A) ->
                   (A + k <= shadow_of (ac_sp F - 4096) \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k)
      by (intros; eapply disjoint_from_s; eassumption).
    (* below ihdr: the armed flag and fa_ready *)
    assert (DJL : forall A k, A + k <= AddrAU.d_ihdr -> 0 <= A -> disjoint_from W A k).
    { intros A k DL0 DL1. subst W. unfold e0a_wsA. cbn [disjoint_from]. rewrite !shadow_of_div. unfold SHB.
      clear - DL0 DL1 A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c. repeat split; lia. }
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F) HP0 ltac:(apply in_or_app; left; exact INB))
      as (BK & _ & BB).
    pose proof (V_apart_blk AI F RNG st LA [] m HP0 (actx_okA_site F AOK) (ac_buf F) ltac:(apply in_or_app; left; exact INB)) as VB.
    split.
    { (* EndedA *)
      exists c, LA.
      assert (VD : disjoint_from W (V_A F) A_V_SIZE).
      { apply DJ; clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia. }
      split; [unfold VAT in *; eapply rw_cells_munchD; [exact V| exact MU|]; rewrite vcells_size; unfold VSIZE;
              unfold A_V_SIZE in VD; exact VD|].
      split; [exact REL|].
      split; [destruct WF; constructor; dvcbnA; assumption|].
      split.
      { dvcbnA. eapply arena_chain_munchA; [exact CH| exact MU| exact WM|]. intros b Hb.
        pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m b HP0
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (BKb & B1 & BBb).
        destruct b as [[p A] n]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
        eapply blk_disjoint_s; [exact HWS| exact BKb| lia| lia| lia| lia]. }
      split.
      { eapply (AHEAP_frame_s AI F (ac_sp F - 4096) W); [exact HP| exact MU| exact WM| exact HWS| | lia| lia| lia].
        destruct ACI_DSLC as (iv & I1 & I2 & I3). exists iv. unfold A_DSLC_LO, A_DSLC_HI in *. split; [exact I1| lia]. }
      split.
      { unfold statics0A.
        split; [exists armed; split; [exact ARB| eapply rw_cells_munchD; [exact ARMC| exact MU| apply DJL; cbn [cells_size csize]; lia]]|].
        split; [eapply rw_cells_munchD; [exact FAR| exact MU| apply DJL; cbn [cells_size csize]; lia]|].
        split; [exact ZI|]. split; [exact Z4|]. split; [exact Z3|]. split; [exact Z2| exact Z1]. }
      split.
      { eapply shz0_munchA; [exact SHZV| exact MU|]. rewrite nshz_val by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
        pose proof (div8_bounds (V_A F + A_V_SIZE - 1)) as D8d.
        apply DJ; clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c D8d; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia. }
      split; [| eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl]].
      eapply (BaseA_munch_g AI glob_shzA GS_FRAME F (sd_t d DslZlib.zt_init) st m m' W (ac_sp F - 4096)).
      1: exact BASE.
      1: exact MU.
      1: exact WM.
      1: exact MI'.
      1: apply win_s_g; exact HWS.
      1: { eapply (stk_shz0_join W m m' (ac_sp F) 4096);
             [clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; unfold ARM_STACK_A; lia| reflexivity| clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; Z.div_mod_to_equations; lia
             | clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; unfold ARM_STACK_A; lia| clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; lia| exact SZ0| exact MU| | exact SZS'].
           apply DJ; clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; rewrite nshz_val by (unfold ARM_STACK_A; lia); rewrite ?shadow_of_div;
             unfold ARM_STACK_A, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia. }
      all: first [ exact IB3 | exact VB | exact RV | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk in BK; exact BK)
                 | (unfold V_A, A_V_OFF, A_V_SIZE in *; lia) ]. }
    split.
    { eapply (sprivA_munchG F SPE s sv m m' W (ac_sp F - 4096)); [exact SPR| exact MU| exact WM| apply win_s_g; exact HWS| exact RV| | | | | | | | |].
      (*             r2: sprivA_munchG's AU frame premise is stated with A_TR_REAL (640) *)
      all: first [exact ES1| clear - A32 ALO ALS AAB AB47 FR32 TOP VIM VAB RV ES1 ESP SPE16 LOS SP0 SAB SPA TS VF TOP2 AL AH FKF D8a D8b D8c; unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME, A_TR_REAL in *; lia]. }
    eapply (presFA_s AI F SPE m m' W (ac_sp F - 4096) RNG (psa_m st) (ac_lb F ++ LA)); [exact HP| | exact MU| exact WM| exact HWS| lia| lia| lia| exact FKA].
    intros b Hb. apply in_or_app. left. exact Hb.
  Qed.
End FrE0a.
