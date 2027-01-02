(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA SAUSpFrame StackA StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ArmReadLemA A_minvA ASpKitSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU A_sitesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section Reader.
Context {rc : runConstT}.
Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.

 
Definition facts (F : actxA) RNG (d : DS) (m : mem) (c : vmc) :=
  let v := V_A F in let p := to_bytes (d_prog d) in
  let sp := ac_s1 F in let lo := ac_lo F in
  VAT psegsAUS m v c /\ u8ro psegsAUS m (mv_prog c) p /\ mem_inv psegsAUS m /\ u8_pre v c p
  /\ stk psegsAUS m lo sp /\ lo + 16 <= sp /\ ATOP <= lo
  /\ (sp <= v \/ v + VSIZE <= sp - 16) /\ mv_prog c + mv_prog_len c <= lo /\ 0 < mv_prog_len c
  /\ shbase_ok psegsAUS m /\ shz0 psegsAUS m v VSIZE /\ shz psegsAUS m (mv_prog c) (mv_prog_len c)
  /\ amem_rng v VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrAUS.img_hi <= v
  /\ ExecF.rng RNG lo (sp - lo) /\ ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
  /\ ExecF.rng RNG v VSIZE /\ ExecF.rng RNG (shadow_of v) (Z.of_nat (nshz v VSIZE))
  /\ ExecF.rng RNG (mv_prog c) (mv_prog_len c)
  /\ ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
  /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d.

Local Lemma arena_word G RNG s m (c : vmc) (d : DS) LA LBL :
  arena_chain psegsAUS m (mv_arena c) (d_arena d) LA ->
  AMalloc_iface.AHEAP AI (ac_L G) RNG (psa_m s) (LBa G LA LBL) m ->
  0 <= mv_arena c < 2^64.
Proof.
  intros CH HP. pose proof (@ATOP_hi rc) as AH.
  revert CH. generalize (d_arena d) as ar. intros ar CH.
  destruct ar as [|[b t] ar]; destruct LA as [|[[b' A] sz] LA']; cbn in CH; try contradiction; [lia|].
  destruct CH as (_ & _ & -> & AP & _ & _).
  assert (IN : In (ABase.mkABlock (ABase.ABHeap b') A sz) (LBa G ((b', A, sz) :: LA') LBL)).
  { apply In_LBa_l with (b := (b', A, sz)). apply in_or_app; right. apply in_or_app; left. left; reflexivity. }
  pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (_ & BS & BB).
  cbn in BS, BB. lia.
Qed.

Local Lemma payload G RNG (d : DS) s m c LA LBL errv :
  actx_siteA G -> MemInvAo librep hp AI G RNG d s m c LA LBL errv -> 0 < zlength (d_prog d) ->
  u8_pre (V_A G) c (to_bytes (d_prog d)) /\ shz psegsAUS m (mv_prog c) (mv_prog_len c)
  /\ amem_rng (mv_prog c) (mv_prog_len c) /\ mv_prog c + mv_prog_len c <= ac_lo G
  /\ ExecF.rng RNG (mv_prog c) (mv_prog_len c)
  /\ ExecF.rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c))).
Proof.
  intros SITE MO LP. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  pose proof SITE as (_ & ALO & _ & _ & AB47 & FR32 & INB & _ & _ & _ & _ & _ & _ & VR & VIM & VAB & _).
  pose proof MO as (V & REL & WF & CH & _ & HP & _ & _ & _ & PAY & CFG & IB1 & IB2 & IB3 & _).
  pose proof REL as (E1 & E2 & E3 & _ & E5 & _).
  pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
  assert (HB : In (ac_buf G) (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
  pose proof (V_apart_blk AI G 0 RNG s LA LBL m HP SITE _ HB) as SEP.
  pose proof (In_LBa_l G LA LBL _ HB) as IN.
  destruct (ac_buf G) as [[bp A] n] eqn:EB.
  change (In (ABase.mkABlock (ABase.ABHeap bp) A n) (LBa G LA LBL)) in IN.
  pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ bp A n HP IN) as (_ & (ABK & N0 & ATP & AL16) & BR & BSR & ASH & _).
  cbn [ab3_addr ab3_size fst snd] in IB1, IB3, SEP.
  unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in ABK.
  unfold zlength in IB2, IB3, LP, E2, CUR, PL, CL.
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wfA hp (ac_pay G) (ac_cfg G) d c REL WF); try (unfold zlength; lia).
    - exact (arena_word G RNG s m c d LA LBL CH HP).
    - exact (proj1 (VAT_lengthsA _ _ _ V)). }
  split.
  { unfold u8_pre. split; [exact WFC|]. split; [unfold V_A, SAU_V_OFF; Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [unfold VSIZE, SAU_V_SIZE in *; lia|].
    split; [rewrite E2; unfold to_bytes; rewrite length_map; reflexivity|].
    split; [rewrite E3,E5; lia|]. split; [rewrite E5,E2; lia|].
    rewrite E1,E2. unfold VSIZE, SAU_V_SIZE in *; lia. }
  rewrite E1,E2. split.
  { eapply ShzHeapA.shz_of_ablock_any; [exact ASH|lia|lia|Z.div_mod_to_equations; lia|lia|lia|lia]. }
  split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|]. split; [lia|].
  split; [eapply ExecF.rng_sub'; [exact BR|lia]|].
  eapply ExecF.rng_sub'; [exact BSR|]. rewrite nshz_val by lia. rewrite shadow_of_div.
  unfold AsanEmbed.shad, AsanEmbed.ASHOFF, AsanEmbed.shlen, SHB.
  rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia.
Qed.

Lemma available F FB RNG d s m c :
  actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> ABase.ablk FB (FB+1024) -> fpA F RNG ->
  MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> 0 < zlength (d_prog d) ->
  facts F RNG d m c.
Proof.
  intros AOK SP FBK FP MC LP.
  apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & MO).
  pose proof (proj1 (arm_site_ofSA F FB AOK FBK)) as SITE.
  destruct (payload _ _ _ _ _ _ _ _ _ SITE MO LP) as (PRE & PS & PR & PLO & RP & RPS).
  pose proof MO as (V & REL & WF & _ & _ & HP & _ & _ & _ & PAY & _ & _ & _ & _ & _ & _ & MI & ST & _ & RTC & _ & _ & SZV & _).
  pose proof REL as (E1 & E2 & _).
  pose proof AOK as (_ & LO & LS & _ & _ & _ & _ & TOP & _ & _ & _ & _ & _ & _ & RV & IMG & _).
  pose proof FP as (FS & _ & FI & _ & _ & FV & FVS & _).
  assert (VT : V_A F + SAU_V_SIZE <= ATOP).
  { change (V_A (arm_ctxA F FB) + SAU_V_SIZE <= ATOP). eapply A_sitesA.zV_top; [exact SITE|exact HP]. }
  unfold ARM_STACK_A in LS. unfold SAU_DS_FRAME in SP.
  assert (ST1 : stk psegsAUS m (ac_lo F) (ac_s1 F)).
  { apply (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(lia))). }
  assert (PB : u8ro psegsAUS m (mv_prog c) (to_bytes (d_prog d))) by (unfold u8ro; rewrite E1; exact PAY).
  assert (FST : ExecF.rng RNG (ac_lo F) (ac_s1 F - ac_lo F)) by (eapply ExecF.rng_sub'; [exact FS|lia]).
  unfold facts. cbv zeta. unfold VSIZE, SAU_V_SIZE in *.
  repeat first [assumption | exact (proj1 RTC) | split; [solve [assumption | exact (proj1 RTC) | rewrite E2; exact LP | lia]|]].
Qed.

End Reader.
