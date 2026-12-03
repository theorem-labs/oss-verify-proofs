(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU SAUSpInv ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ASpKitSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Local Ltac obj_seek target :=
  let rec loop fuel := lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) =>
    tryif unify k (wz target) then idtac else
    lazymatch fuel with
    | S ?n => first [progress rewrite USpTac.sx32_small by lia | let B := fresh in brF_f B | let B := fresh in brF_t B | zstep | StepF.step; zsimp]; loop n
    | O => fail 0 "OBJ SEEK FUEL"
    end end in loop 32%nat.

Local Ltac obj_literal :=
  lazymatch goal with |- ExecF.evtF ?g ?r ?q (MS ?rs ?fr ?pc ?fc ?rv ?m ?rom) =>
    let n := eval vm_compute in (bv_unsigned pc) in
    tryif StepF.is_closed_lits n then
      let resumed := constr:(ExecF.evtF g r q (MS rs fr (wz n) fc rv m rom)) in
      first [change resumed | cut resumed; [let H := fresh in intro H;
        exact (eq_rect (wz n) (fun k : word => ExecF.evtF g r q (MS rs fr k fc rv m rom)) H pc (MState.Z_to_bv_bv_unsigned pc))|idtac]]
    else fail 0 "OBJ OPEN RETURN PC" end.

Local Ltac obj_ser_transport aux keep mu :=
  lazymatch type of mu with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch ?w ?ma ?mb =>
    match goal with old : aux ma |- _ => let next := fresh "SReady" in
      assert (next : aux mb) by (eapply keep; [exact old|exact mu|
        cbn [disjoint_from fst snd]; repeat split; first [left;lia|right;lia|exact I]|
        cbn [disjoint_from fst snd]; repeat split; first [left;lia|right;lia|exact I]|
        intros z band; cbn [outside fst snd]; unfold amem_rng, HIGHMEM_LO, SHB, SAU_V_SIZE, VSIZE in *;
        repeat split; first [lia|exact I]]); clear old end end.

Section FifthOn.
Context {rc : runConstT}.
Lemma obj_ser_entry_from_fifthSAU : forall
  (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint) (c : vmc) (payload : list byte)
  (m mn5 : word -> option byte) (s : trslotsSAU) (sv : svregsSAU) (FR : bvmap 5 word) (fc : bv 32)
  (a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31 : word) cs5,
  spctx_okSAU F K SPE -> fpA F RNG -> vop_ctxSAU F RNG c payload m ->
  sprivSAU F SPE s sv mn5 -> slots_invSAU F K s ->
  0 <= mv_pc c -> 14 <= mv_frame_end c - mv_pc c ->
  let p := mv_pc c in let slot := USpTac.zbyte_at payload p in
  let kind := USpTac.zbyte_at payload (p+1) in
  let count := U_u32.u32_val (set_pc c (p+2)) payload in
  let low := U_u32.u32_val (set_pc c (p+6)) payload in
  let high := U_u32.u32_val (set_pc c (p+10)) payload in
  VAT psegsAUS mn5 (V_A F) (set_pc c (p+14)) ->
  u8ro psegsAUS mn5 (mv_prog c) payload ->
  shbase_ok psegsAUS mn5 ->
  shz0 psegsAUS mn5 (V_A F) VSIZE ->
  shz psegsAUS mn5 (mv_prog c) (mv_prog_len c) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mn5 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn5 (ac_lo F) (ac_sp F) ->
  rw_cells psegsAUS mn5 (ac_sp F) cs5 -> cells_size cs5 = SAU_SCR_N ->
  cell_at cs5 16%nat = Some (C8 (wz low)) ->
  forall hk hp hn, 0 <= slot < 16 -> nth_error (mv_h c) (Z.to_nat slot) = Some (hk,hp,hn) ->
  hk <> 0 -> DslRunD.kind_matches_u hk kind = true ->
  ExecF.evtF psegsAUS RNG (fun call => exists mr y5 y6 y7 y14 y15 y16 y17 y28 y29 y30 y31,
        call = MS (mkR (wz SAU_ser_callS.SAU_SER_RA_P2) (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
          y5 y6 y7 (wz SPE) (wz (ac_sp F)) (wz hk) (wz hp) (wz hn) (wz (ac_sp F+SAU_S_OFF))
          y14 y15 y16 y17 (wz (V_A F+192)) (wz 16) (wz kind) (wz SHB) (wz slot)
          (wz (shadow_of (ac_fr F))) (wz high) (wz (V_A F)) (wz 1) (wz (V_A F+576)) y28 y29 y30 y31)
          FR (wz SAU_DSL_SERIALIZE) fc None mr (seg_rom psegsAUS) /\
        rw_cells psegsAUS mr (ac_sp F+8) [C8 (wz count)] /\
        rw_cells psegsAUS mr (ac_sp F+16) [C8 (wz low)] /\
        rw_cells psegsAUS mr (ac_sp F+SAU_S_OFF) (serSAU_cells DslBytes.fnv_basis 0 0) /\
        VAT psegsAUS mr (V_A F) (set_pc c (p+14)) /\
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F,ac_sp F+24);(ac_sp F+SAU_S_OFF,ac_sp F+SAU_S_OFF+24)] mn5 mr /\
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS mn5 mr /\
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mr)
    (MS (lregsSAU F SPE a1 a5 a6 a7 (wz high) a11 a12 a13 a14 a15 a16 a17
        (wz kind) (wz slot) (wz count) a28 a29 a30 a31) FR (wz (SAU_V_OBJ + 344)) fc None mn5 (seg_rom psegsAUS)).
Proof.
  intros until cs5.
  intros SP FP CTX PRIV SINV PC0 AVAIL p slot kind count low high va5 ro5 sb5 sz5 sh5 mi5 st5
    ScrCells ScrSize ScrLow hk hp hn InSlot Entry Live Matching.
  close_ctxSAU F K SPE SP.
  destruct CTX as (VI & VB & ALN & VAT0 & WF & MI & VR & RO & LEN & CUR & FE & PSZ & PAM & PR & PSR & APART & SAPART & VZ & VSR & SVAP & SB & PP & PB & SR).
  pose proof FP as (_ & _ & IR & _).
  pose proof PRIV as (_ & SavedSlots & _ & _ & [sj SCells] & _ & _ & SShadow & _).
  set (SBase := ac_sp F + SAU_S_OFF).
  assert (SBaseBounds : ac_sp F + 24 <= SBase /\ SBase + 24 <= SPE - 32 /\ SBase + 24 <= 2^47).
  { unfold SBase, SAU_S_OFF. lia. }
  assert (StreamShadow : shz0 psegsAUS mn5 SBase 24).
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mn5 (ac_sp F) (SPE - ac_sp F));
      [unfold ARM_STACK_A in ALS; lia|lia|lia|lia|lia|exact SShadow]. }
  set (Aux := fun mb : word -> option byte => rw_cells psegsAUS mb SBase [CB 24 sj] /\
    shz0 psegsAUS mb SBase 24 /\ rw_cells psegsAUS mb (ac_sp F+24) (slotsSAU_cells s)).
  assert (A0 : Aux mn5) by (exact (conj SCells (conj StreamShadow SavedSlots))).
  clear SCells SShadow StreamShadow SavedSlots.
  assert (StackAbove : HIGHMEM_LO <= ac_sp F - 48) by (unfold HIGHMEM_LO, ARM_STACK_A in *; lia).
  pose proof (wf_pc c WF) as RPC. pose proof (wf_frame_end c WF) as RFE. unfold zu64 in RPC,RFE.
  assert (POS : 0 < V_A F) by (unfold V_A, SAU_V_OFF; lia).
  assert (PL : 0 < mv_prog_len c) by lia.
  assert (PRE : U_u8.u8_pre (V_A F) c payload) by (unfold U_u8.u8_pre; repeat first [assumption|split]).
  assert (PREn : forall n, 0 <= n <= 14 -> U_u8.u8_pre (V_A F) (set_pc c (p+n)) payload).
  { intros n Hn. unfold U_u8.u8_pre. split.
    { destruct WF; constructor; cbn; try assumption; unfold zu64, p in *; lia. }
    cbn [set_pc mv_pc mv_frame_end mv_prog mv_prog_len]. repeat first [assumption|split|unfold p; lia]. }
  assert (PSH : shz psegsAUS m (mv_prog c) (mv_prog_len c)) by (apply shz0_shz; [lia|lia|exact PSZ]).
  assert (P47 : mv_prog c + mv_prog_len c <= 2^47) by (unfold amem_rng, SHB in PAM; lia).
  assert (V47 : V_A F + VSIZE <= 2^47) by (change VSIZE with SAU_V_SIZE; unfold amem_rng, SHB in RV; lia).
  assert (GOT : A_SHGOT + 8 <= AddrAUS.img_hi) by (vm_compute; congruence).
  assert (VAR : A_SHVAR + 8 <= AddrAUS.img_hi) by (vm_compute; congruence).
  assert (VSP : V_A F + VSIZE <= ac_sp F - 48) by (change VSIZE with SAU_V_SIZE; unfold ARM_STACK_A in ALS; lia).
  assert (VSP16 : V_A F + VSIZE <= ac_sp F - 16).
  { eapply Z.le_trans with (m := ac_sp F - 48); [exact VSP|lia]. }
  assert (ImageBelowScratch : AddrAUS.img_hi <= ac_sp F).
  { clear - VI VSP. unfold VSIZE in VSP. lia. }
  pose proof (Z.le_trans _ _ _ GOT ImageBelowScratch) as GotBelowScratch.
  pose proof (Z.le_trans _ _ _ VAR ImageBelowScratch) as VarBelowScratch.
  assert (StackHi : HIGHMEM_LO <= ac_sp F) by (unfold HIGHMEM_LO; unfold ARM_STACK_A in ALS; lia).
  assert (PayloadBelow : mv_prog c + mv_prog_len c <= ac_sp F) by (unfold ARM_STACK_A in ALS; lia).
  set (pack := fun (b : word -> option byte) (v : vmc) => VAT psegsAUS b (V_A F) v /\ u8ro psegsAUS b (mv_prog c) payload /\
        shbase_ok psegsAUS b /\ shz0 psegsAUS b (V_A F) VSIZE /\ shz psegsAUS b (mv_prog c) (mv_prog_len c)).
  assert (Restore : forall b mb v, pack b v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F,ac_sp F+24)] b mb -> pack mb v).
  { intros b mb v (V & O & [G T] & Z0 & Sh) MU. unfold pack.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside [(ac_sp F,ac_sp F+24)] x)
      by (intros x B; cbn [outside fst snd]; split; [lia|exact I]).
    split; [eapply rw_cells_munchD; [exact V|exact MU|rewrite vcells_size]; cbn [disjoint_from fst snd]; split; [left; lia|exact I]|].
    split; [eapply u8ro_transport; [exact O|exact MU|]; cbn [disjoint_from fst snd]; split; [left; unfold ARM_STACK_A in ALS; lia|exact I]|].
    split.
    { split.
      - eapply rw_cells_munchD; [exact G|exact MU|].
        change ((A_SHGOT + 8 <= ac_sp F \/ ac_sp F + 24 <= A_SHGOT) /\ True).
        exact (conj (or_introl GotBelowScratch) I).
      - eapply rw_cells_munchD; [exact T|exact MU|].
        change ((A_SHVAR + 8 <= ac_sp F \/ ac_sp F + 24 <= A_SHVAR) /\ True).
        exact (conj (or_introl VarBelowScratch) I). }
    split; [eapply dsl_u32_specA_r2_proof.shz0_munch; [lia|exact V47|unfold VSIZE; lia|exact BAND|exact Z0|exact MU]|
            eapply dsl_u32_specA_r2_proof.shz_munch; [lia|exact P47|lia|exact BAND|exact Sh|exact MU]]. }
  assert (Kit : pack m c) by (unfold pack; repeat first [assumption|split]).
  assert (Add8 : forall v, mv_pc v < mv_frame_end v -> U_u8.u8_pc v = mv_pc v + 1).
  { intros v H; unfold U_u8.u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [reflexivity|lia]. }
  assert (Add32 : forall v, mv_pc v + 4 <= mv_frame_end v -> U_u32.u32_pc v payload = mv_pc v + 4).
  { intros v H; unfold U_u32.u32_pc,U_u32.u32_fun,U_u32.obyte.
    repeat match goal with |- context [if ?a <? ?b then _ else _] => let E := fresh in
       assert (E : (a <? b) = true) by (apply Z.ltb_lt; lia); rewrite E; cbn [snd] end; lia. }
  pose proof (USpTac.zbyte_at_range payload p) as SLOT. fold slot in SLOT.
  lazymatch goal with |- ExecF.evtF _ _ ?q _ => set (Note := q) end.
  unfold VSIZE in *.
  remember (V_A F) as V eqn:EV in *.
  destruct (ASpKitFSAU.frame_ctxSAU F K SPE RNG SP FP) as (_ & _ & RealFrame).
  assert (ScratchAccess : ExecF.rng RNG (ac_sp F) 24).
  { eapply ExecF.rng_sub; [exact RealFrame|lia|lia]. }
  assert (LowBound : 0 <= U_u32.u32_val (set_pc c (p+6)) payload < 2^32).
  { apply (proj1 (U_u32.u32_bounds (mv_frame_end (set_pc c (p+6))) payload
                    (mv_pc (set_pc c (p+6))) ltac:(vmcbn; unfold p; lia))). }
  assert (Kit5 : pack mn5 (set_pc c (p+14))) by (exact (conj va5 (conj ro5 (conj sb5 (conj sz5 sh5))))).
  pose proof (proj1 (Forall_forall _ _) (wf_h c WF) _ (nth_error_In _ _ Entry)) as RowWF.
  change (zi31 hk /\ zu64 hp /\ zu64 hn) in RowWF. destruct RowWF as (HK & HP & HN).
  unfold zi31 in HK. assert (KE : hk = kind).
  { unfold DslRunD.kind_matches_u in Matching. apply Z.eqb_eq in Matching.
    rewrite DslBytes.m32_mod in Matching. change DslBytes.two32 with (2^32) in Matching.
    rewrite Z.mod_small in Matching by lia. exact Matching. }

  pose proof (Step.rw_cells_read psegsAUS mn5 (ac_sp F) cs5 16%nat (C8 (wz low)) ScrCells ScrLow) as RdLow.
  assert (OnlyLow : rw_cells psegsAUS mn5 (ac_sp F + 16) [C8 (wz low)]).
  { destruct (cell_at_split cs5 16%nat (C8 (wz low)) (C8 (wz low)) ScrLow) as (pre5 & post5 & ed5 & ln5 & _).
    pose proof ScrCells as hs5. rewrite ed5 in hs5.
    destruct (proj1 (Startup_kit.rw_cells_app psegsAUS mn5 (ac_sp F) pre5 (C8 (wz low) :: post5)) hs5) as [_ tail5].
    rewrite ln5 in tail5.
    change (rw_cells psegsAUS mn5 (ac_sp F + 16) ([C8 (wz low)] ++ post5)) in tail5.
    exact (proj1 (proj1 (Startup_kit.rw_cells_app psegsAUS mn5 (ac_sp F + 16) [C8 (wz low)] post5) tail5)). }
  assert (ScratchStack : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn5 (ac_sp F) (ac_sp F+24)).
  { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_of_rw_cells psegsAUS mn5 (ac_sp F) cs5 ScrCells) as SS5.
    rewrite ScrSize in SS5. exact SS5. }
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS mn5 (ac_sp F) (ac_sp F+16)
    (ac_sp F+24) ScratchStack ltac:(lia))) as ScratchPrefix.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegsAUS mn5 (ac_sp F) (ac_sp F+16) 16
    ScratchPrefix ltac:(change (ac_sp F <= ac_sp F+16-16); lia)) as [_ [freebytes PrefixCells]].
  replace (ac_sp F+16-Z.of_nat 16) with (ac_sp F) in PrefixCells by lia.
  assert (Scratch : rw_cells psegsAUS mn5 (ac_sp F) [CB 16 freebytes; C8 (wz low)]).
  { apply (proj2 (Startup_kit.rw_cells_app psegsAUS mn5 (ac_sp F) [CB 16 freebytes] [C8 (wz low)])).
    exact (conj PrefixCells OnlyLow). }
  destruct A0 as (StreamCells & StreamZero & SlotCells).
  obj_literal.
  clear - SINV StreamCells StreamZero SlotCells SBase SBaseBounds RealFrame AVAIL StackAbove SP FP CS H512 S47 EV Note InSlot Entry Live Matching KE HK HP HN WF va5 Kit5 Restore Scratch RdLow mi5 st5 sb5 sz5
    LowBound VSP SLOT POS V47 VI ALN VR VSR IR ScratchAccess SR SP FP AVAIL
    a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31.
  unfold lregsSAU. rewrite <- EV.
  pose proof (wf_h_len c WF) as Hlen.
  pose proof (proj1 (VAT_hsplit psegsAUS mn5 V (set_pc c (p+14)) Hlen) va5) as (_ & VH & _).
  cbn [mv_h set_pc] in VH.
  destruct (Arr.nth_error_split _ _ _ Entry) as (pre & post & Hs & Lp). rewrite Hs in VH.
  apply (proj1 (hcells_split3 psegsAUS mn5 (V+192) pre (hk,hp,hn) post)) in VH.
  destruct VH as (_ & EH & _). rewrite Lp, Z2Nat.id in EH by lia. unfold hcell in EH.
  set (Haddr := V + 192 + 24*slot) in EH.
  assert (HaBounds : V+192 <= Haddr /\ Haddr+24 <= V+576) by (unfold Haddr; lia).
  assert (HaAl : Haddr mod 8 = 0) by (unfold Haddr; Z.div_mod_to_equations; lia).
  assert (N81 : nshz V 648 = 81%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
  unfold shz0 in sz5. change (u8ro psegsAUS mn5 (shadow_of V) (repeat (Z_to_bv 8 0) (nshz V 648))) in sz5.
  rewrite N81 in sz5. unfold shadow_of in sz5.
  change (ExecF.rng RNG (shadow_of V) (Z.of_nat (nshz V 648))) in VSR.
  rewrite N81 in VSR. unfold shadow_of in VSR. change (Z.of_nat 81) with 81 in VSR.
  set (SBV := Z.shiftr V 3 + SHB) in sz5, VSR.
  assert (Shade : Z.shiftr Haddr 3 + SHB = SBV+(24+3*slot)).
  { unfold Haddr, SBV. replace (V+192+24*slot) with (V+8*(24+3*slot)) by ring.
    rewrite ShadowA.shr3_add by lia. ring. }
  assert (ShadowIndex : 0 <= 24 + 3 * slot < 81) by lia.
  assert (ShadowNth : nth_error (repeat (Z_to_bv 8 0) 81%nat)
                       (Z.to_nat (24 + 3 * slot)) = Some (Z_to_bv 8 0)).
  { apply dsl_u8_specA_r2_proof.zeros_nth. lia. }
  pose proof (Arr.u8ro_read psegsAUS mn5 SBV (repeat (Z_to_bv 8 0) 81%nat)
                (24 + 3 * slot) (Z_to_bv 8 0)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (SBV + (24 + 3 * slot)))
                sz5 ShadowNth (proj1 ShadowIndex) eq_refl) as RdShadow.
  destruct sb5 as [Got Var]. unfold A_SHGOT, A_SHVAR in Got, Var.
  pose proof (Step.rw_cells_read psegsAUS mn5 Haddr _ 0%nat (C4 (wz hk)) EH eq_refl) as RdKind.
  change (ov_read_bytes psegsAUS mn5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Haddr+0)) 4 =
    Some (cbytes (C4 (wz hk)))) in RdKind. rewrite Z.add_0_r in RdKind.
  pose proof (Step.rw_cells_read psegsAUS mn5 Haddr _ 8%nat (C8 (wz hp)) EH eq_refl) as RdPtr.
  change (ov_read_bytes psegsAUS mn5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Haddr+8)) 8 =
    Some (cbytes (C8 (wz hp)))) in RdPtr.
  pose proof (Step.rw_cells_read psegsAUS mn5 Haddr _ 16%nat (C8 (wz hn)) EH eq_refl) as RdLen.
  change (ov_read_bytes psegsAUS mn5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (Haddr+16)) 8 =
    Some (cbytes (C8 (wz hn)))) in RdLen.
  assert (SlotAccess : ExecF.rng RNG (ac_sp F+24) 264) by (eapply ExecF.rng_sub; [exact RealFrame|lia|lia]).
  pose proof (Step.rw_cells_read psegsAUS mn5 (ac_sp F+24) (slotsSAU_cells s) 256%nat
              (C8 (wz (ta_fnvb s))) SlotCells eq_refl) as RdSavedBasis.
  change (ov_read_bytes psegsAUS mn5 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (ac_sp F+24+256)) 8 =
    Some (cbytes (C8 (wz (ta_fnvb s))))) in RdSavedBasis.
  assert (SavedAt : forall mb,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F,ac_sp F+24);(SBase,SBase+24)] mn5 mb ->
    rw_cells psegsAUS mb (ac_sp F+24) (slotsSAU_cells s)).
  { intros mb MU. eapply rw_cells_munchD; [exact SlotCells|exact MU|].
    rewrite slotsSAU_cells_size. change ((ac_sp F+24+264 <= ac_sp F \/ ac_sp F+24 <= ac_sp F+24) /\
      (ac_sp F+24+264 <= SBase \/ SBase+24 <= ac_sp F+24) /\ True).
    unfold SBase,SAU_S_OFF; split; [right;lia|split;[left;lia|exact I]]. }
  assert (RowAt : forall mb,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F,ac_sp F+24);(SBase,SBase+24)] mn5 mb ->
    rw_cells psegsAUS mb Haddr [C4 (wz hk);C4 (wz 0);C8 (wz hp);C8 (wz hn)]).
  { intros mb MU. eapply rw_cells_munchD; [exact EH|exact MU|].
    change ((Haddr+24 <= ac_sp F \/ ac_sp F+24 <= Haddr) /\ (Haddr+24 <= SBase \/ SBase+24 <= Haddr) /\ True).
    change (V+648 <= ac_sp F-48) in VSP. split; [left;lia|split;[left;lia|exact I]]. }
  unfold slotsSAU_cells,slotsSAU_list in SlotCells. cbn [map] in SlotCells.
  assert (KindAccess : ExecF.rng RNG Haddr 4) by (eapply ExecF.rng_sub; [exact VR|lia|lia]).
  assert (ShadowAccess : ExecF.rng RNG (SBV+(24+3*slot)) 1) by (eapply ExecF.rng_sub; [exact VSR|lia|lia]).
  assert (RowAccess : ExecF.rng RNG Haddr 24) by (eapply ExecF.rng_sub; [exact VR|lia|lia]).
  assert (SSR : ExecF.rng RNG SBase 24) by (eapply ExecF.rng_sub; [exact RealFrame|lia|lia]).
  assert (TripleAccess : ExecF.rng RNG (SBV+(24+3*slot)) 3) by (eapply ExecF.rng_sub; [exact VSR|lia|lia]).
  assert (SSAlign : SBase mod 8 = 0).
  { unfold SBase,SAU_S_OFF. pose proof (proj2 (ASpKitFSAU.spctx_s1SAU F K SPE SP)) as S32.
    clear - S32. Z.div_mod_to_equations; lia. }
  assert (NS3 : nshz SBase 24 = 3%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    replace ((SBase+24-1)/8 - SBase/8+1) with 3 by (Z.div_mod_to_equations; lia). reflexivity. }
  unfold shz0 in StreamZero. rewrite NS3 in StreamZero.
  assert (SerShadeAccess : ExecF.rng RNG (shadow_of SBase) 3).
  { pose proof (proj1 (proj2 FP)) as RShadow. pose proof (ASpKitFSAU.al_top_speSAU F K SPE SP) as AT.
    pose proof (proj1 (proj2 (proj2 (proj1 SP)))) as Room.
    assert (Lower : ac_lo F <= SBase) by (unfold ARM_STACK_A in Room; lia).
    assert (Upper : SBase+24 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)) by lia.
    assert (Lower8 : ac_lo F / 8 <= SBase / 8) by (apply Z.div_le_mono; lia).
    assert (Upper8 : (SBase+24)/8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)/8)
      by (apply Z.div_le_mono; lia).
    assert (Plus3 : (SBase+24)/8 = SBase/8 + 3).
    { replace (SBase+24) with (SBase+3*8) by ring. rewrite Z.div_add by lia. reflexivity. }
    eapply ExecF.rng_sub; [exact RShadow| |]; unfold shadow_of;
      rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; lia. }
  assert (PtrShade : Z.shiftr (Haddr+8) 3 + SHB = SBV+(24+3*slot+1)).
  { replace (Haddr+8) with (Haddr+8*1) by ring. rewrite ShadowA.shr3_add by lia. lia. }
  assert (LenShade : Z.shiftr (Haddr+16) 3 + SHB = SBV+(24+3*slot+2)).
  { replace (Haddr+16) with (Haddr+8*2) by ring. rewrite ShadowA.shr3_add by lia. lia. }
  set (SShadowBase := shadow_of SBase) in StreamZero, SerShadeAccess.
  assert (SShadowAt : forall j, 0 <= j -> Z.shiftr (SBase+8*j) 3 + SHB = SShadowBase+j).
  { intros j J. unfold SShadowBase, shadow_of. rewrite ShadowA.shr3_add by lia. ring. }
  assert (S1 : Z.shiftr (SBase+8) 3 + SHB = SShadowBase+1) by (apply (SShadowAt 1); lia).
  assert (S2 : Z.shiftr (SBase+16) 3 + SHB = SShadowBase+2) by (apply (SShadowAt 2); lia).
  assert (S0 : Z.shiftr SBase 3 + SHB = SShadowBase) by reflexivity.
  assert (VShEnd : SBV+81 <= ac_sp F).
  { unfold SBV,SHB. unfold HIGHMEM_LO in StackAbove. change (V+648 <= 2^47) in V47.
    rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  assert (SShEnd : SShadowBase+3 <= ac_sp F).
  { unfold SShadowBase,shadow_of,SHB. unfold HIGHMEM_LO in StackAbove.
    rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  assert (ShadowsAt : forall mb,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(ac_sp F,ac_sp F+24);(SBase,SBase+24)] mn5 mb ->
    u8ro psegsAUS mb SBV (repeat (Z_to_bv 8 0) 81) /\
    u8ro psegsAUS mb SShadowBase (repeat (Z_to_bv 8 0) 3)).
  { intros mb MU. split.
    - eapply bytes_at_munchD; [exact sz5|exact MU|rewrite repeat_length].
      cbn [disjoint_from fst snd]. split; [left;lia|split;[left;lia|exact I]].
    - eapply bytes_at_munchD; [exact StreamZero|exact MU|rewrite repeat_length].
      cbn [disjoint_from fst snd]. split; [left;lia|split;[left;lia|exact I]]. }
  change (rw_cells psegsAUS mn5 SBase [CB 24 sj]) in StreamCells.
  unfold zu64 in HP,HN.
  assert (KindBound : 0 <= kind < 256) by apply USpTac.zbyte_at_range.
  assert (HighBound : 0 <= high < 2^32) by (apply (proj1 (U_u32.u32_bounds (mv_frame_end (set_pc c (p+10))) payload
          (mv_pc (set_pc c (p+10))) ltac:(vmcbn; unfold p in *; lia)))).
  assert (CountBound : 0 <= count < 2^32) by
    (apply (proj1 (U_u32.u32_bounds (mv_frame_end (set_pc c (p+2))) payload
             (mv_pc (set_pc c (p+2))) ltac:(vmcbn; unfold p in *; lia)))).
  assert (TableRange : 0 < V+192 /\ V+576 < 2^63) by lia.
  assert (RowRange : 0 < Haddr < 2^63) by lia.
  assert (ShadowRange : 0 <= SBV /\ SBV+81 < 2^63).
  { unfold SBV, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations; lia. }
  assert (OffsetRange : 0 <= 24*slot <= 360) by lia.
  assert (ShaAlign : (V+192) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (SlotCases : slot = 0 \/ slot = 1 \/ slot = 2 \/ slot = 3 \/
    slot = 4 \/ slot = 5 \/ slot = 6 \/ slot = 7 \/ slot = 8 \/ slot = 9 \/
    slot = 10 \/ slot = 11 \/ slot = 12 \/ slot = 13 \/ slot = 14 \/ slot = 15) by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl [(ac_sp F,ac_sp F+24);(SBase,SBase+24)] mn5) as Writes.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAUS mn5) as WritesMono.
  let arith := ltac:(first [congruence|lia|rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia]) in
  let reduce := ltac:(repeat first [progress rewrite USpTac.sx32_small by lia
                       | progress rewrite USpTac.zext32_small by lia
                       | progress rewrite USpTac.lxor_ones64 by lia
                       | progress rewrite USpTac.land7_mod8 by lia
                       | progress rewrite (USpTac.shl_mod64_small slot 5) by lia
                       | progress rewrite (USpTac.shl_mod64_small (slot+slot*2^1) 3) by lia
                       | progress rewrite (USpTac.shl_mod64_small (slot*2^1+slot) 3) by lia
                       | progress rewrite (USpTac.shl_mod64_small slot 3) by lia
                       | progress rewrite (USpTac.shl_mod64_small slot 1) by lia
                       | progress rewrite (USpTac.shl_mod64_small high 32) by lia
                       | progress rewrite Shade
                       | progress rewrite PtrShade | progress rewrite LenShade
                       | progress rewrite S0 | progress rewrite S1 | progress rewrite S2
                       | match goal with |- context [wz ?a] =>
                           first [constr_eq a SBase; fail 1|progress replace a with SBase by (unfold SBase,SAU_S_OFF;ring)] end
                       | match goal with |- context [wz ?v] =>
                           tryif constr_eq v Haddr then fail 0 else
                             (lazymatch v with context [slot] => idtac end;
                              progress replace v with Haddr by (unfold Haddr; ring)) end]) in
  let eqaddr := ltac:(first [reflexivity | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa; f_equal;
    first [lia | unfold Haddr, SBV, SBase, SShadowBase, SAU_S_OFF, shadow_of in *; rewrite ?ShadowA.shr3_add by lia; first [ring|lia]
          | unfold Haddr, SBV, SBase, SShadowBase, SAU_S_OFF, shadow_of; repeat rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia]]) in
  let roweq := ltac:(first [eqaddr|
    lazymatch goal with |- ?a = ?b => lazymatch a with context [slot] => idtac end end;
    unfold Haddr; clear - SlotCases V47 POS;
    let finish := ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa; f_equal;
      repeat first [progress change (2^1) with 2
        |progress rewrite unsigned_lit by lia |progress rewrite Z.mod_small by lia
        |progress rewrite USpTac.swrap32_id by lia |progress rewrite zb_shiftl_mul by lia
        |progress zsimp]; first [reflexivity|ring|lia]) in
    let rec each D := lazymatch type of D with
      | _ \/ _ => let E := fresh in let R := fresh in destruct D as [E|R];
        [rewrite E; finish|each R]
      | _ => rewrite D; finish end in each SlotCases]) in
  let bytes8 := constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le8) in
  let bytes4 := constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.le4) in
  let record_store := ltac:(fun a n segs m =>
    let put := ltac:(fun j =>
      let k := eval vm_compute in (Z.to_nat j) in
      let b := constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (SBase+Z.of_nat k)) in
      let e := fresh in assert (e : a = b) by eqaddr;
      rewrite ?Step.store_bytes_8', ?Step.store_bytes_4', ?Step.store_bytes_2', ?Step.store_bytes_1';
      match goal with H : rw_cells segs m SBase ?cs |- _ =>
        first [Step.split_for_access H segs m SBase cs k n|idtac];
        let cells := lazymatch type of H with rw_cells _ _ _ ?cells => cells end in
        let c := Step.eval_cell_at cells k in
        lazymatch c with Some ?v =>
          rewrite (Step.rw_cells_store_ok_at segs m SBase cells k v n a H) by
            (first [exact e|Step.cells_cbv; reflexivity|reflexivity]);
          cbv beta iota;
          lazymatch goal with |- context [write_to_mem m a ?bytes] =>
            first [let Hsrc := fresh in assert (Hsrc : bytes = bytes8 (wz (ta_fnvb s))) by reflexivity;
                   idtac
                  |let Hsrc := fresh in assert (Hsrc : bytes = bytes8 (wz DslBytes.fnv_basis)) by reflexivity;
                   idtac
                  |let Hsrc := fresh in assert (Hsrc : bytes = bytes8 (wz 0)) by reflexivity; idtac
                  |let Hsrc := fresh in assert (Hsrc : bytes = bytes4 (wz 0)) by reflexivity; idtac
                  |idtac];
            replace (write_to_mem m a bytes) with (write_to_mem m b bytes) by (rewrite e;reflexivity)
          end
        end end) in
    first [put constr:(0%Z)|put constr:(8%Z)|put constr:(16%Z)]) in
  let after_store := ltac:(fun before count =>
    lazymatch goal with |- ExecF.evtF ?g ?f ?pred (MS ?r ?fr ?pc ?fc ?rv ?actual ?rom) =>
      tryif is_var actual then idtac else
      (let commit := ltac:(fun j val =>
        let k := eval vm_compute in (Z.to_nat j) in
        let b := constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (SBase+Z.of_nat k)) in
        let next := constr:(write_to_mem before b val) in
        change (ExecF.evtF g f pred (MS r fr pc fc rv next rom));
        idtac;
        first [StepF.mem_after_store_fast|StepF.mem_after_store];
        idtac) in
       first [commit constr:(0%Z) constr:(bytes8 (wz (ta_fnvb s)))
             |commit constr:(8%Z) constr:(bytes8 (wz 0))
             |commit constr:(16%Z) constr:(bytes4 (wz 0))
             |commit constr:(16%Z) constr:(bytes8 (wz 0))
             |StepF.mem_after_store;
               idtac
             |fail 1 "OBJ MATCH COULD NOT TRANSPORT ACTUAL SUCCESSOR MEMORY" count])
    end) in
  let shadow_load := ltac:(fun a segs m =>
    match goal with H : u8ro segs m ?base (repeat (Z_to_bv 8 0) ?nn) |- _ =>
      let try_i := ltac:(fun j => let f := fresh in
        assert (f : ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0]) by
          (eapply (Arr.u8ro_read segs m base (repeat (Z_to_bv 8 0) nn) j (Z_to_bv 8 0) a);
           [exact H|apply dsl_u8_specA_r2_proof.zeros_nth; lia|lia|roweq]); rewrite f; Step.load_post) in
      first [try_i constr:(24+3*slot)|try_i constr:(24+3*slot+1)|try_i constr:(24+3*slot+2)|
             try_i constr:(0%Z)|try_i constr:(1%Z)|try_i constr:(2%Z)] end) in
  let restored_load := ltac:(fun a n segs m =>
    match goal with W : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch _ mn5 m |- _ =>
      let S := fresh in let ZV := fresh in let ZS := fresh in let RC := fresh in
      pose proof (SavedAt m W) as S; unfold slotsSAU_cells,slotsSAU_list in S; cbn [map] in S;
      pose proof (RowAt m W) as RC; destruct (ShadowsAt m W) as [ZV ZS];
      first [shadow_load a segs m; idtac
            |Step.solve_load; idtac
            |let direct := ltac:(fun base len H =>
               let z := Step.addr_expr a in let j := constr:(z-base) in
               let B := fresh in assert (B : 0 <= j < Z.of_nat len) by
                 (cbn [Z.of_nat]; try unfold Haddr,SBV,SBase,SShadowBase,shadow_of,SAU_S_OFF;
                  repeat rewrite Z.shiftr_div_pow2 by lia; try change (2^3) with 8;
                  repeat rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia);
               let E := fresh in assert (E : ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0]) by
                 (eapply (Arr.u8ro_read segs m base (repeat (Z_to_bv 8 0) len) j (Z_to_bv 8 0) a);
                  [exact H|apply dsl_u8_specA_r2_proof.zeros_nth; lia|lia|eqaddr]);
               rewrite E; Step.load_post) in
             first [direct SBV constr:(81%nat) ZV; idtac
                   |direct SShadowBase constr:(3%nat) ZS; idtac]]
    end) in
  let basis_load := ltac:(fun a segs m =>
    let v := Step.addr_expr a in StepF.is_closed_lits v; let n := eval vm_compute in v in
    match goal with MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv segs m |- _ =>
      let cl := constr:(C8 (wz DslBytes.fnv_basis)) in let bs := constr:(cbytes cl) in
      let lit := fresh in pose proof (Image.ro_cells_image segs m n bs MI ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;congruence) ltac:(vm_compute;congruence)) as lit;
      let cell := fresh in assert (cell : ro_cells segs m n [cl]) by
        (split; [repeat split|exact (proj2 lit)]); Step.solve_load; idtac end) in
  let per_slot := ltac:(fun D =>
    let rec check cases := lazymatch type of cases with
      | _ \/ _ => let E := fresh in let rest := fresh in destruct cases as [E|rest];
                  [rewrite E; vm_compute; first [reflexivity|split; congruence]|check rest]
      | _ => rewrite cases; vm_compute; first [reflexivity|split; congruence]
      end in check D) in
  let shared_guard := ltac:(fun test =>
    lazymatch test with bv_ltu (wz (?base + ?leftoff)) (wz ?rightoff) =>
      constr_eq leftoff rightoff;
      let O := fresh "RowDisplacement" in let R := fresh in
      first [assert (O : rightoff = 24 * slot) by (clear - SlotCases; per_slot SlotCases);
             assert (R : 0 <= rightoff < 4096) by (rewrite O; lia); idtac
            |assert (R : 0 <= rightoff < 4096) by (clear - SlotCases; per_slot SlotCases);
             idtac];
      let Hb := fresh in assert (Hb : 0 < base < 2^63) by (change (0 < V+192 < 2^63); lia);
      let L := fresh in let R64 := fresh in let B := fresh in
      assert (R64 : 0 <= rightoff < 2^64) by lia;
      assert (L : 0 <= base+leftoff < 2^64) by lia;
      assert (B : test = false) by
        (rewrite bv_ltu_Z; rewrite (unsigned_lit _ L), (unsigned_lit _ R64);
         apply Z.ltb_ge; lia);
      rewrite B; cbv iota; try rewrite O;
      idtac
    end) in
  let decision := ltac:(fun outcome test =>
    let B := fresh "Guard" in
    assert (B : test = outcome) by
      (clear - InSlot HK KE Live HaBounds HaAl ALN TableRange RowRange ShadowRange OffsetRange
        ShaAlign SlotCases HighBound KindBound LowBound Shade V47 POS;
       let norm := ltac:(
         rewrite ?bv_lts_zero_r, ?bv_lts_zero_l, ?bv_eqb_Z, ?bv_ltu_Z;
         try unfold bv_lts; rewrite ?zb_signed;
         repeat first [progress rewrite unsigned_lit by lia
            |progress rewrite USpTac.sx32_small by lia
            |progress rewrite USpTac.zext32_small by lia
            |progress rewrite USpTac.lxor_ones64 by lia
            |progress rewrite USpTac.land7_mod8 by lia
            |progress rewrite zb_lxor_sign by lia
            |progress rewrite zb_shiftl_mul by lia
            |progress rewrite Z.mod_small by lia
            |progress rewrite Shade
            |progress zsimp
            |progress decide_tests];
         first [reflexivity | solve [unfold Haddr, SBV; rewrite ?zb_shiftr_div by lia;
           Z.div_mod_to_equations; decide_tests; first [reflexivity|congruence]]]) in
       first [solve [norm]
       |lazymatch goal with |- context [slot] => idtac end;
        let rec prove_cases D := lazymatch type of D with
          | _ \/ _ => let E := fresh in let R := fresh in destruct D as [E|R];
                        [rewrite E; norm|prove_cases R]
          | _ => rewrite D; norm end in prove_cases SlotCases]);
    rewrite B; clear B; cbv iota) in
  let describe := ltac:(fun test =>
    let rec tag t n := first [constr_eq t slot; idtac |constr_eq t kind; idtac |constr_eq t hk; idtac
      |constr_eq t count; idtac |constr_eq t low; idtac |constr_eq t high; idtac
      |constr_eq t Haddr; idtac |constr_eq t V; idtac |constr_eq t SBV; idtac
      |constr_eq t constr:(0%Z); idtac |constr_eq t constr:(16%Z); idtac
      |lazymatch n with
       | O => idtac
       | S ?r => lazymatch t with
          | negb ?a => idtac; tag a r
          | andb ?a ?b => idtac; tag a r; tag b r
          | orb ?a ?b => idtac; tag a r; tag b r
          | bv_eqb ?a ?b => idtac; tag a r; tag b r
          | bv_ltu ?a ?b => idtac; tag a r; tag b r
          | bv_lts ?a ?b => idtac; tag a r; tag b r
          | Z_to_bv _ ?a => idtac; tag a r
          | bv_unsigned ?a => idtac; tag a r
          | bv_signed ?a => idtac; tag a r
          | bv_wrap _ ?a => idtac; tag a r
          | bv_swrap _ ?a => idtac; tag a r
          | Z.eqb ?a ?b => idtac; tag a r; tag b r
          | Z.ltb ?a ?b => idtac; tag a r; tag b r
          | Z.leb ?a ?b => idtac; tag a r; tag b r
          | Z.b2z ?a => idtac; tag a r
          | Z.land ?a ?b => idtac; tag a r; tag b r
          | Z.lor ?a ?b => idtac; tag a r; tag b r
          | Z.lxor ?a ?b => idtac; tag a r; tag b r
          | Z.add ?a ?b => idtac; tag a r; tag b r
          | Z.sub ?a ?b => idtac; tag a r; tag b r
          | Z.mul ?a ?b => idtac; tag a r; tag b r
          | Z.opp ?a => idtac; tag a r
          | Z.div ?a ?b => idtac; tag a r; tag b r
          | Z.of_nat ?a => idtac; tag a r
          | Z.of_N ?a => idtac; tag a r
          | Z.of_nat (Z.to_nat ?a) => idtac; tag a r
          | Z.modulo ?a ?b => idtac; tag a r; tag b r
          | Z.shiftl ?a ?b => idtac; tag a r; tag b r
          | Z.shiftr ?a ?b => idtac; tag a r; tag b r
          | if ?a then _ else _ => idtac; tag a r
          | _ => first [is_Zlit_zb t; idtac |is_var t; idtac |idtac]
          end end] in tag test 6%nat) in
  let detail := ltac:(fun count =>
    lazymatch goal with
    | |- ExecF.evtF _ _ _ (MS _ _ (if ?test then _ else _) _ _ _ _) =>
      describe test;
      first [shared_guard test
            |decision true test; idtac
            |decision false test; idtac
            |fail 1 "OBJ UNRESOLVED PROJECTED GUARD" count]
    | |- ExecF.evtF ?segs ?rng _ (MS ?r ?fr ?pc ?fc ?rv ?m ?rom) =>
      let fw := eval vm_compute in (fetch_word segs pc) in
      lazymatch fw with Some ?w => let d := eval vm_compute in (decode_any w) in
       lazymatch d with Some (?i, ?sz) =>
        eapply (ExecF.evtF_step_acc segs rng);
        [reflexivity
        |rewrite (StepF.stepF_gen segs r fr pc fc rv m rom w i sz) by (vm_compute; reflexivity);
         Step.exec_pre i; StepF.exec_cbv; Step.simp_is_x0; Step.simp_regs; Step.vnorm_for i;
         reduce;
         lazymatch goal with
         | |- context [ov_read_bytes segs m ?a ?n] =>
            
            first [restored_load a n segs m | Step.solve_load | shadow_load a segs m | basis_load a segs m
                  |match goal with H : ov_read_bytes segs m ?b n = Some _ |- _ =>
                     let e := fresh in assert (e : a = b) by roweq; rewrite e, H; Step.load_post end
                  |describe a; fail 1 "OBJ UNRESOLVED READ" count n]
         | |- context [store_ok segs m ?a ?n] =>
            
            first [record_store a n segs m; idtac
                  |Step.solve_store; idtac
                  |fail 1 "OBJ UNRESOLVED WRITE" count n]
         | _ => idtac
         end; first [reflexivity; idtac
                    |fail 1 "OBJ MATCH STEP REPORT DID NOT UNIFY" count]
        |idtac;
         first [StepF.solve_accs |
           constructor; [eapply (ExecF.rng_acc_lit _ SBase 24); [exact SSR|lia|cbn;lia]|constructor]
           |fail 1 "OBJ UNRESOLVED FOOTPRINT" count];
         idtac
        |idtac;
         Step.simp_regs; Step.vnorm_for i; after_store m count; StepF.post_step i]
       end end end) in
  let rec walk fuel count :=
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) =>
      tryif unify k (wz SAU_DSL_SERIALIZE) then idtac else
      lazymatch fuel with
      | O => fail 1 "OBJ MATCH WALK BOUND" count
      | S ?rest =>
          reduce;
          tryif first [let B := fresh in brF_f_by B arith | let B := fresh in brF_t_by B arith]
          then idtac
          else (tryif StepF.step then idtac else detail count;
                tryif zsimp then idtac else fail 1 "OBJ MATCH NORMALIZE BLOCKED" count);
          let next := eval compute in (S count) in walk rest next
      end end in walk 128%nat O.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS ?rs _ _ _ _ _ _) =>
    let norm := ltac:(Step.simp_regs; first [reflexivity|rewrite KE;reflexivity|rewrite <-KE;reflexivity|
      repeat first [progress rewrite USpTac.sx32_small by lia |progress rewrite USpTac.swrap32_id by lia
                   |progress rewrite USpTac.zext32_small by lia |progress rewrite unsigned_lit by lia
                   |progress rewrite Z.mod_small by lia |progress zsimp];
      first [reflexivity|rewrite KE;reflexivity|rewrite <-KE;reflexivity|f_equal;lia]]) in
    let check := ltac:(fun name ix want =>
      assert (name : reg_get rs (Z_to_bv 5 ix) = want) by norm) in
    check SerLink constr:(1%Z) constr:(wz SAU_ser_callS.SAU_SER_RA_P2); idtac;
    check SerS0 constr:(8%Z) constr:(wz SPE); idtac;
    check SerS1 constr:(9%Z) constr:(wz (ac_sp F)); idtac;
    check SerS4 constr:(20%Z) constr:(wz kind); idtac;
    check SerS6 constr:(22%Z) constr:(wz slot); idtac;
    check SerS8 constr:(24%Z) constr:(wz high); idtac;
    check SerS9 constr:(25%Z) constr:(wz V); idtac;
    check SerS2 constr:(18%Z) constr:(wz (V+192));
    check SerS3 constr:(19%Z) constr:(wz 16);
    check SerS5 constr:(21%Z) constr:(wz SHB);
    check SerS7 constr:(23%Z) constr:(wz (shadow_of (ac_fr F)));
    check SerS10 constr:(26%Z) constr:(wz 1);
    check SerS11 constr:(27%Z) constr:(wz (V+576));
    check SerKind constr:(10%Z) constr:(wz hk); check SerPtr constr:(11%Z) constr:(wz hp);
    check SerLen constr:(12%Z) constr:(wz hn); check SerRecord constr:(13%Z) constr:(wz (ac_sp F+SAU_S_OFF));
    idtac
  end.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mr _) =>
    let extract := ltac:(fun j observe =>
      let off := eval vm_compute in (Z.of_nat j) in
      first [match goal with H : rw_cells psegsAUS mr (ac_sp F+off) [C8 ?w] |- _ => observe H w end
            |match goal with H : rw_cells psegsAUS mr (ac_sp F) ?cs |- _ =>
               let cl := Step.eval_cell_at cs j in lazymatch cl with Some (C8 ?w) =>
                 let pref := fresh in let suf := fresh in let ed := fresh in let ln := fresh in let copy := fresh in let tail := fresh in
                 pose proof H as copy;
                 destruct (cell_at_split cs j (C8 w) (C8 w) eq_refl) as (pref & suf & ed & ln & _);
                 rewrite ed in copy; destruct (proj1 (Startup_kit.rw_cells_app psegsAUS mr (ac_sp F) pref (C8 w :: suf)) copy) as [_ tail];
                 rewrite ln in tail; change (rw_cells psegsAUS mr (ac_sp F+off) ([C8 w] ++ suf)) in tail;
                 let single := fresh in pose proof (proj1 (proj1 (Startup_kit.rw_cells_app psegsAUS mr (ac_sp F+off) [C8 w] suf) tail)) as single;
                 observe single w
               end end]) in
    let pick := ltac:(fun tagname certname hyp raw o tag expected =>
      let e := fresh in assert (e : raw = wz expected) by
        (first [reflexivity|rewrite KE;reflexivity|rewrite <-KE;reflexivity|
          repeat first [progress rewrite USpTac.sx32_small by lia|progress rewrite USpTac.swrap32_id by lia
             |progress rewrite USpTac.zext32_small by lia|progress rewrite unsigned_lit by lia|progress rewrite Z.mod_small by lia
             |progress rewrite USpTac.shl_mod64_small by lia|progress rewrite USpTac.lor_pow2 by lia
             |progress rewrite Z.lor_comm at 1;rewrite USpTac.lor_pow2 by lia];
          first [reflexivity|f_equal;ring]]);
      assert (certname : rw_cells psegsAUS mr (ac_sp F+o) [C8 (wz expected)]) by (first [exact hyp|rewrite <-e; exact hyp]);
      assert (tagname : tag = tag) by reflexivity) in
    first [extract constr:(8%nat) ltac:(fun hyp raw =>
      first [pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(0%nat) constr:(count); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(1%nat) constr:(bv_swrap 32 count); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(2%nat) constr:(low); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(3%nat) constr:(high); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(4%nat) constr:(low+2^32*high); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(5%nat) constr:(kind); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(6%nat) constr:(slot); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(7%nat) constr:(hp); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(8%nat) constr:(hn); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(9%nat) constr:(V_A F+192+24*slot); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(10%nat) constr:(ac_sp F+SAU_S_OFF); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(11%nat) constr:(ta_fnvb s); idtac
            |pick Tag8 Cell8 hyp raw constr:(8%Z) constr:(12%nat) constr:(0); idtac
            |idtac; idtac; idtac raw;
             idtac; idtac;
             (let t := type of hyp in idtac t); idtac])
          |idtac];
    first [extract constr:(16%nat) ltac:(fun hyp raw =>
      first [pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(0%nat) constr:(count); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(1%nat) constr:(bv_swrap 32 count); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(2%nat) constr:(low); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(3%nat) constr:(high); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(4%nat) constr:(low+2^32*high); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(5%nat) constr:(kind); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(6%nat) constr:(slot); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(7%nat) constr:(hp); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(8%nat) constr:(hn); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(9%nat) constr:(V_A F+192+24*slot); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(10%nat) constr:(ac_sp F+SAU_S_OFF); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(11%nat) constr:(ta_fnvb s); idtac
            |pick Tag16 Cell16 hyp raw constr:(16%Z) constr:(12%nat) constr:(0); idtac
            |idtac; idtac; idtac raw;
             idtac; idtac;
             (let t := type of hyp in idtac t); idtac])
          |idtac]
  end.
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mr _) =>
    assert (VATn : VAT psegsAUS mr V (set_pc c (p+14))) by
      (eapply rw_cells_munchD; [exact va5|exact Writes|rewrite vcells_size];
       cbn [disjoint_from fst snd]; unfold VSIZE; split; [left;lia|split;[left;lia|exact I]]);
    apply ExecF.evtF_done; unfold Note; cbv beta iota;
    exists mr; do 11 eexists; split;
    [try rewrite <-EV;
     cbv iota; lazymatch goal with |- MS ?rl _ _ _ _ _ _ = MS ?rr _ _ _ _ _ _ =>
       assert (RG : rl = rr) by
         (cbv beta iota delta [mkR]; repeat first [reflexivity
           |exact SerLink |exact SerS0 |exact SerS1 |exact SerS4 |exact SerS6 |exact SerS8 |exact SerS9
           |exact SerS2 |exact SerS3 |exact SerS5 |exact SerS7 |exact SerS10 |exact SerS11
           |exact SerKind |exact SerPtr |exact SerLen |exact SerRecord
           |lazymatch goal with |- TNode _ _ _ = TNode _ _ _ => f_equal end
           |lazymatch goal with |- Some _ = Some _ => f_equal end]);
       rewrite RG;reflexivity end
    |idtac];
    split; [lazymatch type of Tag8 with 0%nat = _ => idtac | _ => fail 1 "OBJ SP8 IS NOT THE EXPECTED COUNT" end;
      cbv iota; exact Cell8|];
    split; [lazymatch type of Tag16 with 2%nat = _ => idtac | _ => fail 1 "OBJ SP16 IS NOT THE LOW HASH WORD" end;
      cbv iota; exact Cell16|];
    split; [assert (Basis : ta_fnvb s = DslBytes.fnv_basis) by
       (clear - SINV; unfold slots_invSAU, slots_ctxSAU in SINV;
        repeat match goal with h : _ /\ _ |- _ => destruct h end; assumption);
      rewrite <- Basis; idtac;
      match goal with H : rw_cells psegsAUS mr SBase ?cs |- _ =>
      first [exact H|let pref := constr:(serSAU_cells (ta_fnvb s) 0 0) in
        lazymatch cs with _ :: _ :: _ :: ?suffix =>
          change (rw_cells psegsAUS mr SBase (pref ++ suffix)) in H;
          exact (proj1 (proj1 (Startup_kit.rw_cells_app psegsAUS mr SBase pref suffix) H)) end] end
     |split; [first [exact VATn|rewrite <-EV;exact VATn]|split; [exact Writes|split; [first [exact WritesMono|idtac; fail 1]|first [match goal with MI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mr |- _ => exact MI end|idtac; fail 1]]]]]
  end.
Qed.
End FifthOn.
