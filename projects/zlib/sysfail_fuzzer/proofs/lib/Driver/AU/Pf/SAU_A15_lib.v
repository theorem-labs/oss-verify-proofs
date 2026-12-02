(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS A_hsiteSA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmReadLemA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 
 
 
Lemma u8DA_stepsSA : forall d : DS, d_steps (snd (A_hsiteS.u8DA d)) = d_steps d.
Proof.
  intros d. unfold A_hsiteS.u8DA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_fe d <=? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_pc d);
    reflexivity.
Qed.

Section PreSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Lemma u8_pre_ofSA : forall F RNG (d : DS) s m c,
    actx_siteA F -> MemInvAc librep hp AI F RNG d s m c ->
    vmc_wf c /\ u8_pre (V_A F) c (to_bytes (d_prog d)) /\ 0 < ac_pay F
    /\ ac_pay F + Z.of_nat (length (d_prog d)) <= ATOP.
  Proof.
    intros F RNG d s m c AOK MC.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap b') A0 sz)
                       (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    assert (SL : length (mv_scratch c) = 64%nat) by exact (proj1 (VAT_lengthsA _ _ _ V)).
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP HbL) as (BK & B1 & B2).
    pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP AOK (ac_buf F) HbL) as VBUF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in BK.
    pose proof (vw_prog_len _ WF) as PLEN. pose proof (vw_cfg_len _ WF) as CLEN. pose proof (vw_cur _ WF) as CUR.
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR; try exact SL; unfold Prelim.zlength in *; lia. }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    unfold Prelim.zlength in CUR, PLEN, CLEN, IB2, IB3, E2.
    assert (PPOS : 0 < ac_pay F) by (clear - BK IB1 IB2; lia).
    split; [exact WFC|].
    split; [| split; [exact PPOS| clear - IB3 B2; lia]].
    unfold u8_pre. rewrite E1, E2, E3, E5.
    split; [exact WFC|].
    split; [unfold V_A, SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [clear - VIM; lia|].
    split; [unfold VSIZE, SAU_V_SIZE in *; clear - VAB AB47; lia|].
    split; [unfold to_bytes; rewrite length_map; reflexivity|].
    split; [lia|]. split; [lia|]. split; [exact PPOS|].
    unfold VSIZE, SAU_V_SIZE in *. clear - VBUF IB1 IB2 IB3. lia.
  Qed.
End PreSA.

Definition arm_vctxSA (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (v : vmc) (payload : list byte)
    (m : mem) : Prop :=
  AddrAUS.img_hi <= V_A F /\ V_A F + VSIZE <= 2^64 /\ V_A F mod 8 = 0
  /\ VAT psegsAUS m (V_A F) v /\ vmc_wf v /\ mem_inv psegsAUS m /\ ExecF.rng RNG (V_A F) VSIZE
  /\ u8ro psegsAUS m (mv_prog v) payload /\ Z.of_nat (length payload) = mv_prog_len v
  /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ shz psegsAUS m (mv_prog v) (mv_prog_len v) /\ amem_rng (mv_prog v) (mv_prog_len v)
  /\ ExecF.rng RNG (mv_prog v) (mv_prog_len v)
  /\ ExecF.rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v)))
  /\ (mv_prog v + mv_prog_len v <= V_A F \/ V_A F + VSIZE <= mv_prog v)
  /\ shz0 psegsAUS m (V_A F) VSIZE /\ ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
  /\ amem_rng (V_A F) VSIZE /\ shbase_ok psegsAUS m
  /\ 0 < mv_prog v /\ mv_prog v + mv_prog_len v <= ac_lo F
  /\ u8_pre (V_A F) v payload.

Section ArmVctxSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Lemma arm_vop_ctx_ofSA : forall F FB RNG (d : DS) s m c,
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 < Z.of_nat (length (d_prog d)) ->
    arm_vctxSA F RNG c (to_bytes (d_prog d)) m /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d.
  Proof.
    intros F FB RNG d s m c AOK BK FP MC LP.
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    destruct (u8_pre_ofSA librep hp AI (arm_ctxA F FB) RNG d s m c ASITE MC) as (WFC & U8 & PPOS & PTOP).
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & _).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold arm_vctxSA, V_A in *.
    cbn [arm_ctxA push_fkA ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L] in *.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLEN.
    pose proof U8 as (_ & _ & _ & _ & _ & _ & _ & _ & SEP).
    assert (HbL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (BUFF : exists Ab nb, ab3_addr (ac_buf F) = Ab /\ ab3_size (ac_buf F) = nb
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Ab (Ab + nb) /\ Ab + nb <= ATOP /\ Ab mod 16 = 0
                   /\ ExecF.rng RNG Ab nb
                   /\ ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad Ab)
                                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (nb + 7))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m Ab nb).
    { clear - HP HbL. destruct (ac_buf F) as [[pb Ab] nb] eqn:EB.
      assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb)
                       (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ds_fkblkA FB :: ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (pb, Ab, nb). split; [reflexivity|]. exact HbL. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pb Ab nb HP INH)
        as (NB & (ABK & N0 & ATP & AL16) & BRNG & BSRNG & ASH & _).
      exists Ab, nb. exact (conj eq_refl (conj eq_refl (conj ABK (conj ATP (conj AL16 (conj BRNG (conj BSRNG ASH))))))). }
    destruct BUFF as (Ab & nb & EAb & Enb & ABK & ATP & AL16 & BRNG & BSRNG & ASH).
    rewrite EAb in IB1, IB3. rewrite Enb in IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in ABK.
    unfold Prelim.zlength in CUR, PLEN, IB2, IB3, E2.
    assert (PB : u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
    assert (SZP : shz psegsAUS m (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply (ShzHeapA.shz_of_ablock_any psegsAUS m Ab nb).
      1: exact ASH. 1: lia. 1: lia. 1: clear - AL16; Z.div_mod_to_equations; lia. 1: lia. 1: lia. 1: lia. }
    assert (BSR : ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSRNG|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, SHB.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (AMP : amem_rng (mv_prog c) (mv_prog_len c)).
    { unfold amem_rng, SHB, HIGHMEM_LO. rewrite E1, E2. clear - ABK IB1 IB2 IB3 AH. lia. }
    assert (RP : ExecF.rng RNG (mv_prog c) (mv_prog_len c)).
    { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BRNG| clear - IB1 IB2 IB3; lia]. }
    split; [| split; [exact REL| exact WF]].
    split; [exact VIM|]. split; [unfold VSIZE, SAU_V_SIZE in *; lia|].
    split; [unfold SAU_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [exact V|]. split; [exact WFC|]. split; [exact MEMI|]. split; [exact FP6|].
    split; [exact PB|]. split; [rewrite E2; unfold to_bytes; rewrite length_map; reflexivity|].
    split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; lia|].
    split; [exact SZP|]. split; [exact AMP|]. split; [exact RP|]. split; [exact BSR|].
    split; [exact SEP|]. split; [exact SHZV|]. split; [exact FP7|]. split; [exact RV|].
    split; [exact (proj1 RTC)|].
    split; [rewrite E1; exact PPOS|].
    split; [rewrite E1, E2; clear - IB3 ATP ALO; lia|].
    exact U8.
  Qed.
End ArmVctxSA.
