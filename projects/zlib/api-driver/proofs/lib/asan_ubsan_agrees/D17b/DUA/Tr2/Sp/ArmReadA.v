(*                      (claim               ,             ; api r2         , ASan pin         , lps         ):
                              = the r2 twin (    pattern) of the 11-15                                (        ,
   replay-free, image-free proof text). Base:            relabel/e4/D17b/DUA/Tr2/Sp/ArmReadA.v (        , imports repathed
   to the r2 vocabulary D17b/DUA/Tr2/{AsanW/ABase, AsanW/AMalloc_iface, ShadowA, LayoutA, ArmStmtA}). ONE change (         ,
           , handed over       ): `D17b.DUA Require Import ShzHeapA` -> `D17b.DUA.Tr2 Require Import ShzHeapA` (the r2
   twin, published with this file). Lemma names and statements unchanged; proofs unchanged: r2 ArmStmtA's MemInvAc and
   actx_siteA only APPEND conjuncts (vhull_okA, penvA; atraces_okA), which the destruct patterns leave in their last name.
   u8_pre comes from       D17b/DU/Sp/U_u8 (an image-free definition over vmc, VSIZE and the payload), the same import
   as            ' r2 A_flag / A_u16f / A_u32 (         ). *)
(*           (ASan arm kits, family (b), r5             over ArmStmtA r11, rd_pre_ofA takes actx_siteA (an arm passes
   actx_okA_site of its actx_okA; a site called inside an arm has only actx_siteA); r3 DRAFT             over ArmStmtA r6, MemInvAc at the action's footprint RNG): what an arm needs before it calls the VM-read helpers (A_flag, A_u16f,
   A_u32, A_take): their premises from the arm context (ArmStmtA r4's actx_okA and MemInvAc), the twin of
   DU/Sp/A_lib.u8_pre_ofA. The payload's shadow comes from the input buffer's block (AI_block's ablock_shadow, through
   ShzHeapA.shz_of_ablock_any); V's from MemInvAc; the windows from the block's range and actx_okA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShzHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

Section ArmRead.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  Lemma VAT_lengthsA : forall m vA c, VAT psegs m vA c -> length (mv_scratch c) = 64%nat /\ length (hbytes (mv_h c)) = 384%nat.
  Proof.
    intros m vA c [[W _] _]. unfold vcells in W. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_wf_app in W.
    destruct W as [_ W]. cbn in W. tauto.
  Qed.

  Lemma hs_rel_wfA : forall hs cs, hs_rel hp hs cs -> Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> Forall h_wf cs.
  Proof.
    induction hs as [|e hs IH]; intros [|c cs] R W; cbn in R; try contradiction; [constructor|].
    destruct c as [[k p] n]. destruct R as [(E1 & E2 & E4 & E3) R']. inversion W as [|e' hs' [W1 W2] W3]; subst.
    constructor; [| apply IH; assumption]. unfold h_wf, zi31, zu64. lia.
  Qed.

  Lemma vm_rel_wfA : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    0 <= PAY < 2^64 -> 0 <= CFG < 2^64 -> zlength (d_prog d) < 2^64 -> zlength (d_cfg d) < 2^64 ->
    0 <= mv_arena c < 2^64 -> length (mv_scratch c) = 64%nat ->
    vmc_wf c.
  Proof.
    intros PAY CFG d c R W PR CR PL CL AR SL.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    destruct W. pose proof (hs_rel_length _ _ _ E27) as HL.
    split; unfold zu64, zu32, zi31; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E18, ?E19,
      ?E20, ?E21, ?E22, ?E23, ?E24, ?E25, ?E26, ?E28, ?E29; try (unfold zlength in *; lia).
    all: try (destruct (d_terse d); cbn; lia); try (destruct (d_saw_liberr d); cbn; lia); try (destruct (d_failed d); cbn; lia).
    all: try (unfold NHANDLES; rewrite <- HL; exact vw_h_len); try (eapply hs_rel_wfA; [exact E27| exact vw_h]); try exact SL.
    all: unfold Prelim.zlength in *; lia.
  Qed.

  Lemma rd_pre_ofA : forall F RNG (d : DS) s m c,
    actx_siteA F -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> 0 < zlength (d_prog d) ->
    vmc_wf c /\ u8_pre (V_A F) c (to_bytes (d_prog d)) /\ u8ro psegs m (mv_prog c) (to_bytes (d_prog d))
    /\ shbase_ok psegs m /\ shz0 psegs m (V_A F) VSIZE /\ shz psegs m (mv_prog c) (mv_prog_len c)
    /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c) /\ AddrA.img_hi <= V_A F
    /\ 0 < mv_prog_len c.
  Proof.
    intros F RNG d s m c AOK MIc PLP.
    destruct MIc as (LA & LBL & errv & V & REL & WF & CH & SCR & HEAP & LIB & AEF & SO & PAYB & CFGB & B1 & B2 & B3 & ERR
                     & SPC & MI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB).
    pose proof RTC as (SHB0 & _ & _ & _ & _).
    destruct AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB); pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the input buffer's block *)
    destruct (ac_buf F) as [[p A] n] eqn:EB.
    unfold ab3_addr, ab3_size in B1, B3. cbn [fst snd] in B1, B3.
    assert (INH : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n)
                     (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity|]. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HEAP INH) as (NB & ABR & _ & _ & ASH & _).
    destruct ABR as (ABK & N0 & ATP & A16).
    pose proof ABK as ABK'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK'.
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    unfold Prelim.zlength in *.
    (* the arena head is a heap address or NULL *)
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HEAP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                       (map to_ablock (ac_lb F ++ ((b', A0, sz) :: LA') ++ LBL) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    assert (SL : length (mv_scratch c) = 64%nat) by exact (proj1 (VAT_lengthsA _ _ _ V)).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wfA (ac_pay F) (ac_cfg F) d c REL WF); try (unfold Prelim.zlength in *; lia); try exact AR; exact SL. }
    (* the payload lies apart from V: V is in target_run's fake frame (another block of the list) or on the stack *)
    assert (SEPV : ac_pay F + Z.of_nat (length (d_prog d)) <= V_A F \/ V_A F + 648 <= ac_pay F).
    { destruct VLOC as [(cf & INF & VSZ) | VST].
      - assert (INF' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F))
          by (apply in_or_app; right; exact INF).
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HEAP INH INF' ltac:(discriminate)) as [D|D];
          cbn in D; unfold V_A, A_V_OFF, A_V_SIZE in *; lia.
      - unfold V_A, A_V_OFF in *. unfold ARM_STACK_A in ALS. lia. }
    split; [exact WFC|].
    split.
    { unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold to_bytes. rewrite length_map.
      split; [exact WFC|]. split; [unfold V_A, A_V_OFF; Z.div_mod_to_equations; lia|].
      unfold amem_rng, SHB, HIGHMEM_LO in RV. unfold A_V_SIZE in RV.
      repeat split; lia. }
    split; [rewrite E1; exact PAYB|].
    split; [exact SHB0|].
    split; [exact SHZV|].
    split.
    { rewrite E1, E2. unfold Prelim.zlength.
      apply (shz_of_ablock_any psegs m A n); [exact ASH| lia| lia| Z.div_mod_to_equations; lia| lia| lia| unfold Prelim.zlength in PLP; lia]. }
    split; [exact RV|].
    split.
    { rewrite E1, E2. unfold Prelim.zlength, amem_rng, SHB, HIGHMEM_LO. lia. }
    split; [exact VIM|].
    rewrite E2. unfold Prelim.zlength in *. lia.
  Qed.
End ArmRead.
