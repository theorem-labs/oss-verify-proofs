(*                        (               ,             ,     ,     ): the PROOF of the ASan+UBSan row AU_S03_L, the statement
   D17b/DUAU/Tr2/Seg/AU_S03_L.v (                       ASpFrags.frag_L0x_stmtA and frag_L0_stmtA at the row's free
   representation). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S03_L_proof (beside the statement).
   ROUTE: the 11-15 ASan+UBSan D17b/Both/DUA/Sp/A_fr_loop.v (           , unreplayed) frag_L0x_proofA and frag_L0_proofA, word
   for word with the 11-15 names, over the r2 AU walks            's D17b/DUAU/Tr2/Sp/A_tr_JW.A_tr_L0x and my
                                    (both placed); the close is AU ASpClose.frag_closeA (and its afrag_openA).
   r2 changes, FORCED by the r2 AU code and vocabulary (as my ASan twin A_S03_L_proof and             's AU_S07_U0_proof):
   - the r2 AU register file: the loop's free registers are x18 x19 x20 x22 x25 (11-15: x20 x21 x24), and A_tr_J.lregs0 takes
     the fake frame base ac_fr F where the 11-15 file took shadow_of (ac_fr F);
   - the frame header's vocabulary is the UBSan site D17b/DU/Tr2/Sites/dsl_frame_hdr_spec_r2's (fetch_pre_r2, hdr_raw_r2,
     hdr_pc_r2, hdr_fe_r2, hdr_post_vmc_r2); its link to the model's hdrZ is AU ASpKit.frame_hdr_fun_hdrZA (over
     frame_hdr_fun_r2), the bounds A_tr_L0.frame_hdr_fun_bounds; the walk takes the AU site A_frame_hdrF_spec_r2 first;
   - the r2 A_tr_L0's placement premise for V is a disjunction (its right side is what 11-15 proved).
   SECTION HYPOTHESES (                  , as AU_S07_U0_proof): LR_FRAME, LR_VM (the 11-15 text at DUAU paths = ASpClose's
   Section Close ones); LAWS : Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (GS_FRAME, ACI_FILE, ACI_BUF for frag_closeA);
   A_frame_hdrF_spec_r2 (sites/au         , for the walk's dsl_frame_hdr call). Symbol + offset only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Gap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitF ASpClose.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_tr_J A_tr_JW A_tr_L0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require A_frame_hdrF_spec_r2 AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_SegBase AU_S03_L.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

Section FrLoopA.
  Context {rc : runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  (** the librep frame laws (11-15 A_fr_loop.v l.51-58 = AU ASpClose's Section Close hypotheses) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  (** the ASan layer's laws, ONE record (           's AsanLawsA_r2): frag_closeA takes GS_FRAME, ACI_FILE, ACI_BUF *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_FRAME := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  (** dsl_frame_hdr's AU contract (the walk's call) *)
  Hypothesis A_frame_hdrF_spec_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.A_frame_hdrF_spec_r2.A_frame_hdrF_spec_r2_stmt.

  (** the prelude the fragment proofs share: MemInvA opened at its witnesses, the context's facts named *)
  #[local] Ltac afrag_open F SPE SP FP MI := afrag_openA librep hp AI glob_shzA F SPE SP FP MI.

  (** ** frag_L0x *)
  Lemma frag_L0x_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_L0x_stmtA librep hp AI glob_shzA.
  Proof.
    unfold frag_L0x_stmtA.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc SP FP MI DC BUD.
    afrag_open F SPE SP FP MI.
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
      with (lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_LOOP) with (Z_to_bv 64 A_TR_LOOP0).
    apply (A_tr_L0x RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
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
  Lemma frag_L0_proofA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.frag_L0_stmtA librep hp AI glob_shzA.
  Proof.
    unfold frag_L0_stmtA.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 FR fc SP FP MI SPR DC LIVE VR.
    afrag_open F SPE SP FP MI.
    pose proof SP as (_ & _ & _ & _ & _ & _ & _ & _ & BUF1 & BUF2 & BUF3 & BSZ & BM8 & FB1 & FB2 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    (* the frame's top below the entry sp (AU_S07_U0_proof's TOPS): the stack fact the walk's rng needs *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Gap.page_round_up_Z_bounds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_sp0 (ac_L F) - 0xa0)) as PRU.
    assert (TOPS : SPE - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)).
    { clear - PRU SP0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top. lia. }
    (* the input buffer's block: range, footprint, whole-granule zero shadow; apart from V *)
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (V_apart_blk AI F RNG st LA LBL m HP (actx_okA_site F AOK) (ac_buf F) HbL) as VBUF.
    (* (destruct ac_buf inside an assert only: MO must keep [ac_buf F] for frag_closeA) *)
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad Ab)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & A16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj A16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & A16 & BRNG & BSRNG & ASH).
    rewrite EAb in BUF1, BUF3, IB1, IB3, VBUF. rewrite Enb in BUF3, BSZ, BM8, IB3, VBUF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, L1, BUF2, BUF3, IB2, IB3, E2.
    (* the payload's facts *)
    assert (PB : u8ro psegs m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (PRE : fetch_pre_r2 (V_A F) c (to_bytes (d_prog d))).
    { unfold fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, to_bytes. rewrite length_map.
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
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    (* l0_dA through hdrZ *)
    pose proof (frame_hdr_fun_hdrZA (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    pose proof (frame_hdr_fun_bounds (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(unfold Prelim.zlength; lia)) as HB.
    unfold l0_dA, hdr_dA.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    try rewrite EH in HF.
    unfold hdr_raw_r2, hdr_pc_r2, hdr_fe_r2 in HB. rewrite HF in HB. destruct HB as (HB1 & HB2 & HB3).
    assert (ER : hdr_raw_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (unfold hdr_raw_r2; rewrite E2, E3, HF; reflexivity).
    assert (EP : hdr_pc_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = pc') by (unfold hdr_pc_r2; rewrite E2, E3, HF; reflexivity).
    assert (EF : hdr_fe_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = fe') by (unfold hdr_fe_r2; rewrite E2, E3, HF; reflexivity).
    cbv beta iota zeta.
    (* the walk *)
    change (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
      with (lregs0 (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F)
              x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    change (Z_to_bv 64 A_TR_LOOP) with (Z_to_bv 64 A_TR_LOOP0).
    apply (A_tr_L0 A_frame_hdrF_spec_r2 RNG _ (ac_sp F) (ac_gp F) SPE (ac_s1 F) (V_A F) (ac_fr F) (ac_lo F) c (to_bytes (d_prog d))
             m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31).
    all: try (first [exact V| exact PB| exact MEMI| exact PRE| exact STK| exact ALO| exact SZP| exact SHZV| exact RV| exact VIM
                    | exact FP3| exact FP6| exact FP7| exact BSR| exact (proj1 RTC)]).
    (* A_tr_L0's side goals (lo + 80 <= SP, ATOP <= lo, the V / stack split, prog below lo, 0 < len, amem_rng, two rng, the
       budget), one sentence each (    gate); the continuation stays last *)
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    1: unfold amem_rng, SHB, HIGHMEM_LO; rewrite E1, E2; clear - ABK IB1 IB2 IB3 AH; lia.   (* the program buffer *)
    1: first [ eapply ExecF.rng_sub'; [exact FP1| clear - TOPS ES1 ESP TS ALS; unfold ARM_STACK_A, A_TRF_SIZE in *; lia]
             | l0side E1 E2 E10 E11 L2 FP1 BRNG ].
    1: rewrite E1, E2; eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia].
    1: l0side E1 E2 E10 E11 L2 FP1 BRNG.
    - intros m' y1 y5 y6 y12 y13 y14 y15 y16 y17 V' ST' MU WM MI'.
      rewrite ER. apply ExecF.evtF_done.
      exists y1, y5, y6, x7, (Z_to_bv 64 255), y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, m'.
      split; [reflexivity|]. split; [lia|].
      eapply (frag_closeA librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d _ st m m' s sv
                c (l0_vmcA c (to_bytes (d_prog d))) LA LBL errv _ (ac_sp F - 80) SP MO SPR MU WM MI' ST').
      all: try reflexivity.
      + constructor; [left; cbn; unfold A_V_SIZE; lia|]. constructor; [right; cbn; lia|].
        constructor; [left; cbn; unfold A_V_SIZE; lia|]. constructor; [left; cbn; unfold A_V_SIZE; lia| constructor].
      + unfold ARM_STACK_A in *. lia.
      + lia.
      + exact V'.
      + unfold l0_vmcA, hdr_post_vmc_r2. rewrite EP, EF. vm_rel_fromA REL.
      + destruct WF; constructor; dvcbnA; try assumption.
        1: clear - HB2 HB3 CUR; unfold Prelim.zlength in *; lia.   (* the cursor *)
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
  Qed.

  (** the row's two statements (D17b/DUAU/Tr2/Seg/AU_S03_L.v) *)
  Theorem AU_S03_L_L0x_proof : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S03_L.AU_S03_L_L0x_stmt rc librep hp AI glob_shzA.
  Proof. exact frag_L0x_proofA. Qed.
  Theorem AU_S03_L_L0_proof : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S03_L.AU_S03_L_L0_stmt rc librep hp AI glob_shzA.
  Proof. exact frag_L0_proofA. Qed.
End FrLoopA.
