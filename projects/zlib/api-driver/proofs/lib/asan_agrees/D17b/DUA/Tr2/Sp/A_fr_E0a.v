(*                        (row A_S09_E,               ;                      /          , the     's              ): D17b/DUA/Tr2/Sp/A_fr_E0a.v,
   the r2 ASan proof of A_S09_E.frag_E0a_stmtA (                        , placed) from           's             edition of the 11-15
           D17b/DUA/Sp/A_fr_E0a.v (md5         , 0 replay lines). r2 changes: the statement is the Seg text's (ASpFrags is not an r2
   text; re-point per           ); my r2 walk A_tr_E0a (          frame words 448 / 464 / 472 / 488 from ASpKitW.slots_scA, three
   conjuncts in r2; the image-range premise). Every other line is the 11-15 text's. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT over the
   mover's twin of           's                 (frag_E0a, dsl_end), PORTED TO THE ORIGINAL. A LABELLED       of
   Orig/DUA/Sp/ASpFrags r0 (its statements are with            for ruling): it proves frag_E0a_stmtA and changes
   no statement. The raw walk is Orig/DUA/Sp/A_tr_E0a.
   WHAT DIFFERS FROM THE TWIN: memset's stack window lies BELOW THE FRAME BASE ([ac_s1 F - 4096, ac_s1 F)); it is
   still an ASpKitW.win_s window, so the heap, BaseA, the arena and presFA cross it by the twin's kit as they are;
   the stack's zero shadow over ARM_STACK_A is joined in THREE parts (ASpKitG.stk_shz0_join3: the frame's own
   shadow lies above the callee's); the frame predicate is [sprivXA]: sprivA by ASpKitW.sprivA_munchG over win_g1,
   the arms' locals by ASpKitG.afkA_munchG; the four scratch bases are read from the contract's frame words
   (ASpKitW.slots_scA: they are literal there, no slots_invA clause is needed).
   The library laws it uses are arm_machA's (ASpMach), stated here as Section hypotheses; ACI_DSLC is the form of
            's G5 image-range hypothesis for dsl.c's statics. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS ASpKitW ASpKitG A_tr_J A_tr_E0a ASpKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_S09_E.   (* r2: the row's fixed statement (ASpFrags is no r2 text) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase.   (* r2: A_TR_END / A_TR_REL (the cut points), after ArmStmtA as in A_S09_E *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section FrE0a.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis MSETR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  (** arm_machA's gs_spineA / lr_emptyA / lr_staticsA / lr_fa_readyA *)
  Hypothesis GS_SPINE : forall m, glob_shzA m -> glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO).
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) ->
    LBL = [] /\ d_blocks d = [].
  Hypothesis LR_STATICS : forall m d ps LA LBL, librep m d ps LA LBL ->
    (exists armed, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
    /\ (exists cs, cells_size cs = 48%nat /\ rw_cells psegs m AddrA.d_ihdr cs)
    /\ (exists w, rw_cells psegs m AddrA.d_sc_in [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_out [C8 w])
    /\ (exists w, rw_cells psegs m AddrA.d_sc_dict [C8 w]) /\ (exists w, rw_cells psegs m AddrA.d_sc_win [C8 w]).
  Hypothesis LR_FA_READY : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)].
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  (* r2 (    ): the whole-context lia side goals clear to their arithmetic facts first (comparisons, Z equalities and
     conjunctions are kept; a hypothesis others depend on stays) *)
  Local Ltac arith_only := repeat match goal with
    | H : ?T |- _ => lazymatch T with
        | (_ <= _)%Z => fail | (_ < _)%Z => fail | (_ >= _)%Z => fail | (_ > _)%Z => fail
        | @eq Z _ _ => fail | (_ <> _)%Z => fail | _ /\ _ => fail | _ => clear H end
    end.
  (* r2 (    ): lia over the arithmetic facts first; the whole context only if that fails *)
  Local Ltac alia := first [ arith_only; lia | lia ].
  (* r2 (    ): the side goals of sprivA_munchG / afkA_munchG: TS (tr_s1_cases), FKF (the frame's range disjunction) and
     every amem_rng fact go into the goal, the rest clears to arithmetic; ATOP_hi bounds the runConstT top *)
  Local Ltac sg_tail ts fkf := revert ts fkf; repeat match goal with H : amem_rng _ _ |- _ => revert H end;
    arith_only; intros; pose proof ATOP_hi as ATH; unfold amem_rng, SHB, HIGHMEM_LO, TR_STACK_A, A_TR_FRAME in *; lia.
  (* r2 (    ): one goal of DJ below the frame (the stack's zero shadow) *)
  Local Ltac dj_tail := rewrite nshz_val by (unfold ARM_STACK_A; alia); rewrite ?shadow_of_div;
    unfold ARM_STACK_A, SHB, HIGHMEM_LO in *; arith_only; Z.div_mod_to_equations; lia.

  Lemma frag_E0a_proofA : A_S09_E.frag_E0a_stmtA librep hp AI glob_shzA.
  Proof.
    unfold A_S09_E.frag_E0a_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC HK FRM.
    destruct MI as (c & MC). apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                      & SZ0 & SW & SHZV & GLOB & VHU & PENA).
    pose proof SP as (AOK & FK5 & ESP & ES1 & SPE16 & LOS & SP0 & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF3b & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ FK5) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC) with 2048 in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (SPA : 704 <= SPE) by (unfold TR_STACK_A, A_TR_FRAME, ARM_STACK_A in LOS; lia).
    pose proof (tr_s1_cases SPE SPA SPE16) as (TS & _).
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    assert (VF : 0 <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF in *; lia).
    destruct (frame_ctxA _ _ _ _ SP FP) as (S1L & S1H & RS1).
    unfold ARM_STACK_A in ALS, S1L.
    (* the library holds nothing; its statics are some cells *)
    destruct (LR_EMPTY _ _ _ _ _ LR HK) as [-> DB0].
    pose proof HP as HP0. rewrite app_nil_r in HP.
    destruct (LR_STATICS _ _ _ _ _ LR) as ((armed & ARB & ARMC) & (cs & CSS & CIc) & (w4 & C4) & (w3 & C3) & (w2 & C2) & (w1 & C1)).
    pose proof (LR_FA_READY _ _ _ _ _ LR) as FAR.
    destruct (GS_SPINE _ GLOB) as (GSS & SHWD).
    assert (BASE : BaseA glob_shzA F d st m) by (exists errv; repeat (split; [assumption|]); exact (proj1 PENA)).
    (* the walk's premises: the four scratch bases in the contract's frame words *)
    destruct (sprivXA_open _ _ _ _ _ SPR) as (X0 & hv0 & sn0 & sw0 & h20 & fsv0 & FSZ & AF0 & SR0 & AK0).
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ AF0) as P1.
    destruct (slots_scA _ _ _ _ _ P1) as (SLW & SLB & SLI').   (* r2: three frame words (448; 464 / 472; 488) *)
    assert (CI : rw_cells psegs m AddrA.d_ihdr [CB 48 (cells_bytes cs)]) by (apply rw_cells_as_CB; [exact CIc| exact CSS]).
    pose proof GSS as (_ & _ & SZI0 & _).
    assert (SZI : shz psegs m AddrA.d_ihdr 48) by (apply shz0_shz; [lia| lia| exact SZI0]).
    assert (AWI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m AddrA.d_ihdr 48).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|].
      split; [lia|]. exists AddrA.d_ihdr, (AddrA.d_ihdr + 0x40). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shw_sub; [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia. }
    assert (WSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG AddrA.d_ihdr 48).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact FP4| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* the walk *)
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)   (* r2: A_tr_J's lregs0 takes the frame base (it shadows it) *)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_END) with (Z_to_bv 64 A_TR_END0).
    apply (A_tr_E0a MSETR RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) w1 w2 w3 w4
             (cells_bytes cs) m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    1: lia.
    1: exact RS1.
    1: exact SLW.
    1: exact SLB.
    1: exact SLI'.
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
    1: unfold stk_shz0, ARM_STACK_A in *; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZ0];
       lia.
    1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped; [exact STK| lia| lia| lia].
    1: eapply ExecF.rng_sub'; [exact FP3| lia].
    1: eapply ExecF.rng_sub'; [exact FP1| lia].
    1: exact WSR.
    intros m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Z1 Z2 Z3 Z4 ZI MU WM MI' SZS'.
    apply ExecF.evtF_done.
    exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    (* the window *)
    set (W := e0a_ws (ac_s1 F)) in MU.
    pose proof (div8_bounds (ac_s1 F - 4096)). pose proof (div8_bounds (ac_s1 F)). pose proof (div8_bounds (ac_sp F)).
    pose proof (div8_bounds (V_A F)).
    assert (HWS : win_s F (ac_s1 F - 4096) W).
    { subst W. unfold win_s, e0a_ws.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      all: arith_only; first [ left; lia | right; left; lia | right; right; split; [lia|] ].                 
      rewrite nshz_val by (unfold HIGHMEM_LO in *; lia). rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (HWG1 : win_g1 F (ac_s1 F - 4096) W).
    { subst W. unfold win_g1, e0a_ws.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      all: first [ arith_only; first [ left; lia | right; right; left; lia | right; right; right; split; [lia|] ]
                 | first [ left; lia | right; right; left; lia | right; right; right; split; [lia|] ] ].                 
      rewrite nshz_val by (unfold HIGHMEM_LO in *; lia). rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (DJ : forall A k, (A + k <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= A) -> (A + k <= ac_s1 F - 4096 \/ ac_sp F <= A) ->
                   (A + k <= shadow_of (ac_s1 F - 4096) \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k)
      by (intros; eapply disjoint_from_s; eassumption).
    (* below ihdr: the armed flag and fa_ready *)
    assert (DJL : forall A k, A + k <= AddrA.d_ihdr -> 0 <= A -> disjoint_from W A k).
    { intros A k DL0 DL1. subst W. unfold e0a_ws. cbn [disjoint_from]. rewrite !shadow_of_div. unfold SHB.
      repeat split; lia. }
    pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F) HP0 ltac:(apply in_or_app; left; exact INB))
      as (BK & _ & BB).
    pose proof (V_apart_blk AI F RNG st LA [] m HP0 (actx_okA_site F AOK) (ac_buf F) ltac:(apply in_or_app; left; exact INB)) as VB.
    split.
    { (* EndedA *)
      exists c, LA.
      assert (VD : disjoint_from W (V_A F) A_V_SIZE).
      { apply DJ; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia. }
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
      { eapply (AHEAP_frame_s AI F (ac_s1 F - 4096) W); [exact HP| exact MU| exact WM| exact HWS| | lia| lia| lia].
        destruct ACI_DSLC as (iv & I1 & I2 & I3). exists iv. unfold A_DSLC_LO, A_DSLC_HI in *. split; [exact I1| lia]. }
      split.
      { unfold statics0A.
        split; [exists armed; split; [exact ARB| eapply rw_cells_munchD; [exact ARMC| exact MU| apply DJL; cbn [cells_size csize]; lia]]|].
        split; [eapply rw_cells_munchD; [exact FAR| exact MU| apply DJL; cbn [cells_size csize]; lia]|].
        split; [exact ZI|]. split; [exact Z4|]. split; [exact Z3|]. split; [exact Z2| exact Z1]. }
      split.
      { eapply shz0_munchA; [exact SHZV| exact MU|]. rewrite nshz_val by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
        pose proof (div8_bounds (V_A F + A_V_SIZE - 1)).
        apply DJ; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, SHB, HIGHMEM_LO in *; lia. }
      split; [| eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le_refl]].
      eapply (BaseA_munch_g AI glob_shzA GS_FRAME F (sd_t d DslZlib.zt_init) st m m' W (ac_s1 F - 4096)).
      1: exact BASE.
      1: exact MU.
      1: exact WM.
      1: exact MI'.
      1: apply win_s_g; exact HWS.
      1: { (* the stack's zero shadow over ARM_STACK_A below the frame's top: below memset's window, the window's own
              (memset's post), the frame's *)
           (* r2       one sentence per side goal *)
           eapply (stk_shz0_join3 W m m' (ac_sp F) (ac_s1 F) 4096).
           1: lia.
           1: reflexivity.
           1: Z.div_mod_to_equations; lia.
           1: Z.div_mod_to_equations; lia.
           1: lia.
           1: unfold ARM_STACK_A; lia.
           1: unfold ARM_STACK_A; lia.
           1: lia.
           1: exact SZ0.
           1: exact MU.
           3: exact SZS'.
           - apply DJ.   (* r2       one sentence per goal *)
             1: dj_tail.
             1: dj_tail.
             all: dj_tail.
           - subst W. unfold e0a_ws. cbn [disjoint_from].
             rewrite !nshz_val by (unfold HIGHMEM_LO in *; alia). rewrite !shadow_of_div. unfold SHB, HIGHMEM_LO in *.
             arith_only; repeat split; Z.div_mod_to_equations; lia. }                 
      all: first [ exact IB3 | exact VB | exact RV | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk in BK; exact BK)
                 | (unfold V_A, A_V_OFF, A_V_SIZE in *; alia) ]. }
    split.
    { destruct SPR as ((X1 & hv1 & sn1 & sw1 & h21 & SPR0) & AK1). split.
      - exists X1, hv1, sn1, sw1, h21.
        eapply (sprivA_munchG F SPE T X1 hv1 sn1 sw1 h21 sv m m' W (ac_s1 F - 4096)); [exact SPR0| exact MU| exact WM| exact HWG1| | | | | | exact ESP| |].
        (* r2       sg_tail, one sentence per side goal (7) *)
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        all: sg_tail TS FKF.
      - eapply (afkA_munchG F m m' W (ac_s1 F - 4096)); [exact AK1| exact MU| exact WM| exact HWG1| | | | | |].
        (* r2       sg_tail, one sentence per side goal (6) *)
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        1: sg_tail TS FKF.
        all: sg_tail TS FKF. }
    eapply (presFA_s AI F SPE m m' W (ac_s1 F - 4096) RNG (psa_m st) (ac_lb F ++ LA)); [exact HP| | exact MU| exact WM| exact HWS| lia| lia| lia| exact FKA].
    intros b Hb. apply in_or_app. left. exact Hb.
  Qed.
End FrE0a.
