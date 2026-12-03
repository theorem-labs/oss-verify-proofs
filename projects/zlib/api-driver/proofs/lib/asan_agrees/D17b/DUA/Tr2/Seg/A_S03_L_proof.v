(*                        (              ,            ,    ,     /     ): the PROOF of the ASan row A_S03_L,                  
   (          , module D17b.DUA.Tr2.Seg.A_S03_L): frag_L0x_stmtA and frag_L0_stmtA at the row's free representation.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_S03_L_proof.
   ROUTE: the 11-15 ASan D17b/DUA/Sp/A_fr_loop.v (       , replay-free) frag_L0x_proofA and frag_L0_proofA, word for word with
   the 11-15 names (its frag_J_proofA is row A_S05_J's,           's word       ). The raw walks are the r2 twins:
                's D17b/DUA/Tr2/Sp/A_tr_J.A_tr_L0x (     ) and my D17b/DUA/Tr2/Sp/A_tr_L0.A_tr_L0; the close is             's
   r2 D17b/DUA/Tr2/Sp/ASpClose.frag_closeA (and its afrag_openA).
   r2 changes, FORCED: the r2 register file (A_tr_J.lregs0 takes the fake frame base ac_fr F where the 11-15 file took
   shadow_of (ac_fr F)); the r2 A_tr_L0's placement premise for V is a disjunction (its right side is what 11-15 proved).
   SECTION HYPOTHESES = the 11-15 Section FrLoopA's (A_minvA's frame laws of librep and glob_shzA, the stdout cells among the
   heap interface's client ranges), word for word as ASpClose's Section Close states them. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitS ASpKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_frame_hdrF A_tr_J A_tr_L0 ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require Import A_SegBase A_S03_L.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section FrLoopA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** the prelude the fragment proofs share: MemInvA opened at its witnesses, the context's facts named *)
  #[local] Ltac afrag_open F SPE SP FP MI := afrag_openA librep hp AI glob_shzA F SPE SP FP MI.

  (** ** frag_L0x *)
  Lemma frag_L0x_proofA : frag_L0x_stmtA librep hp AI glob_shzA.
  Proof.
    unfold frag_L0x_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc SP FP MI DC BUD.
    afrag_open F SPE SP FP MI.
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_LOOP) with (Z_to_bv 64 A_TR_LOOP0).
    apply (A_tr_L0x RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE in *. lia.
    - exact V.
    - exact WFC.
    - exact FP6.
    - rewrite E10, E11. exact BUD.
    - cbv beta. rewrite E10, E11. reflexivity.
  Qed.

  (** a side goal of A_tr_L0's application in frag_L0_proofA (one per sentence:     gate) *)
  #[local] Ltac l0side E1 E2 E10 E11 L2 FP1 BRNG :=
    lazymatch goal with
    | |- amem_rng _ _ => unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; lia
    | |- ExecF.rng _ _ _ => first [ eapply ExecF.rng_sub'; [exact FP1| unfold ARM_STACK_A in *; lia]
                                  | rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| lia] ]
    | |- mv_budget _ < mv_step_max _ => rewrite E10, E11; exact L2
    | |- _ => rewrite ?E1, ?E2; unfold V_A, A_V_OFF, VSIZE, A_V_SIZE, ARM_STACK_A in *; lia
    end.

  (** ** frag_L0 *)
  Lemma frag_L0_proofA : frag_L0_stmtA librep hp AI glob_shzA.
  Proof.
    unfold frag_L0_stmtA.
    intros F K SPE RNG d st m T sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 FR fc SP FP MI SPR DC LIVE VR.
    afrag_open F SPE SP FP MI.
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'.
    (* the stack below the frame base (the callee's) *)
    assert (STK1 : stk psegs m (ac_lo F) (ac_s1 F)).
    { destruct STK as (S0 & S1 & S2). split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. unfold ARM_STACK_A in *. lia. }
    (* the input buffer's block: range, footprint, whole-granule zero shadow; apart from V *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, L1, BUF2, BUF3, IB2, IB3, E2.
    (* the payload's facts *)
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PRE : fetch_pre (V_A F) c (to_bytes (d_prog d))).
    { unfold fetch_pre. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
      split; [exact WFC|]. split; [unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia|].
      unfold V_A, A_V_OFF, A_V_SIZE in *. repeat split.
      1: lia.
      1: lia.
      1: lia.
      1: lia.
      1: lia. }
    assert (SZP : shz0 psegs m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (shz0_of_ablock_full psegs m Ab nb).
      1: exact ASH. 1: lia. 1: lia. 1: Z.div_mod_to_equations; lia. 1: exact BM8. 1: lia. 1: lia. 1: lia. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|]. rewrite nshz_val by lia. rewrite shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* l0_dA through hdrZ *)
    pose proof (frame_hdr_fun_hdrZA (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    pose proof (frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(unfold Prelim.zlength; lia)) as HB.
    unfold l0_dA, hdr_dA.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    try rewrite EH in HF.
    unfold hdr_raw, hdr_pc, hdr_fe in HB. rewrite HF in HB. destruct HB as (HB1 & HB2 & HB3).
    assert (ER : hdr_raw (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw; rewrite E2, E3, HF; reflexivity).
    assert (EP : hdr_pc (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc; rewrite E2, E3, HF; reflexivity).
    assert (EF : hdr_fe (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe; rewrite E2, E3, HF; reflexivity).
    cbv beta iota zeta.
    (* the walk *)
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
      with (lregs0 (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_LOOP) with (Z_to_bv 64 A_TR_LOOP0).
    apply (A_tr_L0 RNG _ (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (ac_lo F) c (to_bytes (d_prog d))
             m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31).
    all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK1| exact ALO| exact SZP| exact SHZV| exact RV| exact VIM
                    | exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
    (* A_tr_L0's nine side goals (dv1: lo + 16 <= S1, ATOP <= lo, the V / stack split, prog below lo, 0 < len, amem_rng,
       two rng, the budget), one sentence each (    gate); the continuation stays last *)
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; clear - ABK IB1 IB2 IB3 AH; lia.   (* the program buffer *)
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    - intros m' y1 y5 y6 y12 y13 y14 y15 y16 y17 V' ST' MU WM MI'.
      rewrite ER. apply ExecF.evtF_done.
      exists y1, y5, y6, x7, (Z_to_bv 64 255), y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, m'.
      split; [reflexivity|]. split; [lia|].
      eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d _ st m m' T sv
                c (l0_vmcA c (to_bytes (d_prog d))) LA LBL errv _ (ac_s1 F - 16) SP MO SPR MU WM MI' ST').
      all: try reflexivity.
      + constructor; [left; cbn; unfold A_V_SIZE; lia|]. constructor; [right; cbn; lia|].
        constructor; [left; cbn; unfold A_V_SIZE; lia|]. constructor; [left; cbn; unfold A_V_SIZE; lia| constructor].
      + unfold ARM_STACK_A in *. lia.
      + lia.
      + exact V'.
      + unfold l0_vmcA, hdr_post_vmc. rewrite EP, EF. vm_rel_fromA REL.
      + destruct WF; constructor; dvcbnA; try assumption.
        1: clear - HB2 HB3 CUR; unfold Prelim.zlength in *; lia.   (* the cursor (    gate: 3.0 s u in the whole context) *)
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
  Qed.
End FrLoopA.
