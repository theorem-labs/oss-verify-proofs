(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA ShadowA StackA LayoutA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmReadLemA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_u16f ArmFrameEntSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Definition call_facts {rc : runConstT} F RNG (d : DS) m c sp : Prop :=
  let vA := V_A F in let lo := ac_lo F in let P := Stdio.to_bytes (d_prog d) in
  VAT psegsAS m vA c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre vA c P /\
  stk psegsAS m lo sp /\ lo + 16 <= sp /\ ATOP <= lo /\
  (sp <= vA \/ vA + VSIZE <= sp - 16) /\ mv_prog c + mv_prog_len c <= lo /\ 0 < mv_prog_len c /\
  shbase_ok psegsAS m /\ shz0 psegsAS m vA VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c) /\
  amem_rng vA VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrAS.img_hi <= vA /\
  rng RNG lo (sp - lo) /\ rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\
  rng RNG vA VSIZE /\ rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) /\
  rng RNG (mv_prog c) (mv_prog_len c) /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).

Lemma u16_pre_of_minvA {rc : runConstT} : forall librep hp AI F RNG d s m c LA LBL errv sp,
  actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
  0 < Prelim.zlength (d_prog d) -> ac_lo F + 16 <= sp <= ac_sp F ->
  rng RNG (ac_lo F) (sp - ac_lo F) -> call_facts F RNG d m c sp.
Proof.
  intros librep hp AI F RNG d s m c LA LBL errv sp SITE FP MO LP SP RS.
  pose proof SITE as (_ & ALO & _ & _ & _ & FR32 & INB & _ & _ & _ & LOC & _ & _ & RV & VIM & _).
  destruct MO as (V & REL & WF & CH & _ & HP & _ & _ & _ & PAY & _ & IB1 & IB2 & IB3 & _ & _ & MI & ST & _ & RTC & _ & _ & SZV & _).
  destruct FP as (_ & _ & IM & _ & _ & VF & VSF & _).
  pose proof REL as (E1 & E2 & E3 & _ & E5 & _).
  pose proof (@ATOP_hi rc) as AH.
  assert (AR : 0 <= mv_arena c < 2^64).
  { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
    destruct ar as [|[b t] ar]; destruct LA as [|[[b' A] sz] LA']; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & _ & -> & A0 & _ & _).
    assert (INH : In (ABase.mkABlock (ABase.ABHeap b') A sz)
      (map to_ablock (ac_lb F ++ ((b', A, sz) :: LA') ++ LBL) ++ ac_fk F)).
    { apply in_or_app; left. apply in_map_iff. exists (b', A, sz). split; [reflexivity|].
      apply in_or_app; right. apply in_or_app; left. now left. }
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INH) as (_ & BS & BB). cbn in BS, BB. lia. }
  destruct LOC as (cf & INF & VSZ).
  pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF)) as (_ & _ & FKEND).
  cbn [ABase.ab_addr ABase.ab_size] in FKEND.
  assert (VEND : V_A F + SA_V_SIZE <= ATOP) by (unfold V_A; clear - VSZ FKEND; lia).
  assert (HB : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; now left).
  pose proof (V_apart_blk AI F 0 RNG s LA LBL m HP SITE _ HB) as VB.
  destruct (ac_buf F) as [[pb A] n] eqn:EB.
  change (A <= ac_cfg F) in IB1.
  change (ac_pay F + Prelim.zlength (d_prog d) <= A + n) in IB3.
  change (A + n <= V_A F \/ V_A F + SA_V_SIZE <= A) in VB.
  assert (INH : In (ABase.mkABlock (ABase.ABHeap pb) A n) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
  { apply in_or_app; left. apply in_map_iff. exists (pb,A,n); auto. }
  pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pb A n HP INH) as (_ & (BK & _ & ATP & A16) & BR & BSR & ASH & _).
  pose proof (ABase.ablk_lin _ _ BK) as (IMG & A0 & _ & END47).
  change (AddrAS.img_hi <= A) in IMG.
  assert (IP : 0 < AddrAS.img_hi) by (vm_compute; reflexivity).
  assert (CFG0 : 0 <= Prelim.zlength (d_cfg d)) by (unfold Prelim.zlength; lia).
  assert (START : A <= ac_pay F) by (clear - IB1 IB2 CFG0; lia).
  assert (PAY64 : 0 <= ac_pay F < 2^64) by (clear - A0 START IB3 LP END47; lia).
  assert (CFG64 : 0 <= ac_cfg F < 2^64) by (clear - A0 IB1 IB2 CFG0 PAY64; lia).
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
  pose proof (proj1 (VAT_lengthsA _ _ _ V)) as SL.
  assert (WFC : vmc_wf c).
  { apply (vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
      [exact PAY64|exact CFG64|clear - PL; lia|clear - CL; lia|exact AR|exact SL]. }
  assert (PZ : shz psegsAS m (mv_prog c) (mv_prog_len c)).
  { rewrite E1, E2. eapply (shz_of_ablock_any psegsAS m A n);
      [exact ASH|exact A0|clear - END47; lia|clear - A16; Z.div_mod_to_equations; lia|exact START|exact IB3|exact LP]. }
  assert (PS : rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))).
  { rewrite E1, E2. eapply ExecF.rng_sub'; [exact BSR|].
    clear - A0 A16 START IB3 LP. rewrite ShzArithA.nshz_val by lia.
    rewrite ShzArithA.shadow_of_div. unfold AsanEmbed.shad, AsanEmbed.ASHOFF, AsanEmbed.shlen, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  assert (PR : rng RNG (mv_prog c) (mv_prog_len c)).
  { rewrite E1, E2. eapply ExecF.rng_sub; [exact BR|exact START|exact IB3]. }
  assert (PA : amem_rng (mv_prog c) (mv_prog_len c)).
  { rewrite E1, E2. clear - BK START IB3 A0 END47.
    unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BK. unfold amem_rng, HIGHMEM_LO, SHB.
    destruct BK; [left|right]; lia. }
  assert (PRE : u8_pre (V_A F) c (Stdio.to_bytes (d_prog d))).
  { unfold u8_pre. split; [exact WFC|].
    split; [unfold V_A, SA_V_OFF; clear - FR32; Z.div_mod_to_equations; lia|].
    split; [clear - VIM IP; lia|]. split; [change VSIZE with SA_V_SIZE; clear - VEND AH; lia|].
    split; [unfold Stdio.to_bytes; rewrite length_map; exact (eq_sym E2)|].
    pose proof (vw_cur _ WF) as (_ & PCFE & FEPL). rewrite E3, E5, E1, E2.
    split; [exact PCFE|]. split; [exact FEPL|]. split; [clear - IMG IP START; lia|].
    change VSIZE with SA_V_SIZE. destruct VB; [left|right]; lia. }
  unfold call_facts. split; [exact V|]. split; [rewrite E1; exact PAY|]. split; [exact MI|]. split; [exact PRE|].
  split; [exact (proj1 (stk_split psegsAS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)))|].
  split; [exact (proj1 SP)|]. split; [clear - ALO; lia|].
  split; [right; change VSIZE with SA_V_SIZE; clear - VEND ALO SP; lia|].
  split; [rewrite E1, E2; clear - IB3 ATP ALO; lia|]. split; [rewrite E2; exact LP|].
  split; [exact (proj1 RTC)|]. split; [exact SZV|]. split; [exact PZ|]. split; [exact RV|].
  split; [exact PA|]. split; [exact VIM|]. split; [exact RS|]. split; [exact IM|].
  split; [exact VF|]. split; [exact VSF|]. exact (conj PR PS).
Qed.
