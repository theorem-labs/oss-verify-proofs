(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame ASpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit ASpKitB ASpKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_hclearA ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).

 
Definition win_g (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrA.d_fa_ready <= fst iv /\ snd iv <= AddrA.d_sc_win + 32)
                            \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                            \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma disjoint_from_g : forall F LOW W A k, win_g F LOW W ->
  (A + k <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= A) ->
  (A + k <= V_A F \/ V_A F + A_V_SIZE <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H0 H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section KitW.
  Context {rc : runConstT}.

   
  Lemma stk_wmono_hi : forall m m' lo hi, stk psegs m lo hi -> wmono psegs m m' -> AddrA.img_hi <= lo -> stk psegs m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
    split; [exact WV'|].
    rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
    destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.

  #[local] Ltac djg HW := eapply disjoint_from_g; [exact HW| | | |]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
    unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *; rewrite ?shadow_of_div; unfold SHB in *; lia.

  Lemma BaseA_munch_g : forall F d st m m' W LOW,
    BaseA glob_shzA F d st m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> win_g F LOW W ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A ->
    ac_lo F <= LOW -> LOW <= ac_sp F -> ac_sp F <= ac_ab F -> ac_ab F <= 2^47 -> ATOP <= ac_lo F ->
    V_A F + A_V_SIZE <= ac_lo F -> AddrA.img_hi <= V_A F -> amem_rng (V_A F) A_V_SIZE ->
    ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F) -> ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)) ->
    (ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr (ac_buf F)) ->
    BaseA glob_shzA F d st m'.
  Proof.
    intros F d st m m' W LOW (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                              & GLOBS & SHWI & PENV) MU WM MI' HW SZ' L1 L2 L3 L4 L5 L6 L7 RV B1 B2 B3 B4.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
    exists errv.
    split.
    { destruct AEF as (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_munchD; [exact A1| exact MU| djg HW]|].
      split; [eapply rw_cells_munchD; [exact A2| exact MU| djg HW]|].
      split; [eapply rw_cells_munchD; [exact A3| exact MU| djg HW]|].
       
      exists rest. split; [exact LR| eapply rw_cells_munchD; [exact A4| exact MU| change (Z.of_nat (cells_size _)) with 4096; djg HW]]. }
    split; [eapply stdout_file_munchA; [exact SO| exact MU| djg HW| djg HW]|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djg HW|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djg HW|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; eapply rw_cells_munchD; [exact ERR| exact MU| djg HW]|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *;
            split; eapply rw_cells_munchD; [exact U1| exact MU| djg HW| exact U2| exact MU| djg HW]|].
    split; [exact MI'|].
    split; [eapply stk_wmono_hi; [exact STK| exact WM| lia]|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_munchD; [exact C1| exact MU| djg HW].
      - eapply bytes_at_munchD; [exact BA1| exact MU| djg HW].
      - eapply bytes_at_munchD; [exact BA2| exact MU| djg HW].
      - repeat (split; [assumption|]). exact XS. }
    split.
    { 

      eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|]. intros x Hx.
      unfold A_hclearA.A_rt_pages in Hx.
      eapply (disjoint_outside W x 1); [djg HW| lia]. }
    split; [exact SZ'|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    { eapply GS_FRAME; [exact GLOB|]. intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HI0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1.
      split; [| intros X; apply WM; exact X].
      pose proof (div8_bounds a). apply MU.
      rewrite Mem.wa_unsigned by (rewrite shadow_of_div; unfold SHB; lia).
      eapply (disjoint_outside W (shadow_of a) 1); [eapply disjoint_from_g; [exact HW| | | |]| lia];
        rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, HIGHMEM_LO, SHB in *;
        [lia| lia| lia| lia]. }
    split.
    { unfold glob_shzS in *.
       
      assert (DS : forall P len, 0 <= P -> 0 < len -> P + len <= AddrA.img_hi ->
                     disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len P0 L0 PL. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
        eapply disjoint_from_g; [exact HW| | | |]; rewrite ?shadow_of_div; unfold V_A, A_V_OFF, A_V_SIZE, amem_rng, HIGHMEM_LO, SHB in *;
          [lia| lia| lia| lia]. }
      assert (SZT : forall P len, shz0 psegs m P len -> 0 <= P -> 0 < len -> P + len <= AddrA.img_hi -> shz0 psegs m' P len)
        by (intros P len HZ P0 L0 PL; eapply shz0_munchA; [exact HZ| exact MU| apply DS; lia]).
      assert (SZU : forall P len, shz psegs m P len -> 0 <= P -> 0 < len -> P + len <= AddrA.img_hi -> shz psegs m' P len).
      { intros P len (r & LAST & U) P0 L0 PL. exists r. split; [exact LAST|]. unfold u8ro in *.
        eapply bytes_at_munchD; [exact U| exact MU|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        pose proof (nshz_pos P len P0 L0). replace (Z.of_nat (Nat.pred (nshz P len) + 1)) with (Z.of_nat (nshz P len)) by lia.
        apply DS; lia. }
      unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A, A_STDOUT_CONST in *.
      repeat match goal with H : _ /\ _ |- _ => destruct H end.
      repeat (lazymatch goal with |- _ /\ _ => split end).
      all: first [ eapply SZU; [eassumption| lia| lia| lia] | eapply SZT; [eassumption| lia| lia| lia] ]. }
    split; [unfold shw in *; eapply wr_at_transport; [exact SHWI| exact WM]|].
     
    assert (VLS : V_A F + A_V_SIZE <= SHB \/ HIGHMEM_LO <= V_A F) by (unfold amem_rng in RV; lia).
    

    eapply penvA_m_munchA; [exact PENV| exact MU| exact WM| | | | | |];
      [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe; repeat split| ..];
      lazymatch goal with |- disjoint_from _ ?A ?k =>
         
        let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
      djg HW.
  Qed.
End KitW.

 
Definition win_s (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrA.d_fa_ready <= fst iv /\ snd iv <= AddrA.d_sc_win + 32)
                            \/ (LOW <= fst iv /\ snd iv <= ac_sp F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_sp F))) W.

Lemma win_s_g : forall F LOW W, win_s F LOW W -> win_g F LOW W.
Proof.
  intros F LOW W HW. eapply Forall_impl; [| exact HW].
  intros [l h] [X|[X|X]]; [left| right; right; left| right; right; right]; exact X.
Qed.

Lemma disjoint_from_s : forall F LOW W A k, win_s F LOW W ->
  (A + k <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= A) -> (A + k <= LOW \/ ac_sp F <= A) ->
  (A + k <= shadow_of LOW \/ shadow_of (ac_sp F) <= A) -> disjoint_from W A k.
Proof.
  intros F LOW W A k HW H0 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Section BlkS.
Context {rc : runConstT}.
 
Lemma blk_disjoint_s : forall F LOW W A n, win_s F LOW W ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk A (A + n) -> A + n <= ATOP -> ATOP + 4096 <= LOW -> ac_sp F <= 2^47 ->
  0 <= n -> disjoint_from W A n.
Proof.
  intros F LOW W A n HW HB HT HL HS N0. pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
  pose proof (@ATOP_lo _) as AL. pose proof (@ATOP_hi _) as AH.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HB.
  eapply disjoint_from_s; [exact HW| | |]; rewrite ?shadow_of_div; unfold SHB in *; lia.
Qed.
End BlkS.

 
Lemma arena_chain_munchA : forall W m m' head ar LA,
  arena_chain psegs m head ar LA -> munch W m m' -> wmono psegs m m' ->
  (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) -> arena_chain psegs m' head ar LA.
Proof.
  intros W m m' head ar LA CH MU WM DB. revert head LA CH DB.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH DB; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
  exists next. split.
  - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
    pose proof (DB _ (or_introl eq_refl)) as D. unfold ab3_addr, ab3_size in D. cbn [fst snd] in D.
    eapply disjoint_from_sub; [exact D| lia| lia].
  - apply IH; [exact CH'|]. intros b0 Hb0. apply DB. right. exact Hb0.
Qed.

 
Lemma stk_shz0_join : forall W m m' SP k,
  0 < k < ARM_STACK_A -> k mod 8 = 0 -> SP mod 8 = 0 -> ARM_STACK_A <= SP -> SP <= 2^47 ->
  stk_shz0 psegs m SP ARM_STACK_A -> munch W m m' ->
  disjoint_from W (shadow_of (SP - ARM_STACK_A)) (Z.of_nat (nshz (SP - ARM_STACK_A) (ARM_STACK_A - k))) ->
  stk_shz0 psegs m' SP k -> stk_shz0 psegs m' SP ARM_STACK_A.
Proof.
  intros W m m' SP k K0 K8 S8 SA S47 Z0 MU DJ Z1. unfold stk_shz0 in *.
  assert (E : shz0 psegs m' (SP - ARM_STACK_A) ((ARM_STACK_A - k) + k)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                     | unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia| lia| |].
    - eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ];
        lia.
    - replace (SP - ARM_STACK_A + (ARM_STACK_A - k)) with (SP - k) by lia. exact Z1. }
  replace ((ARM_STACK_A - k) + k) with ARM_STACK_A in E by lia. exact E.
Qed.

 
Lemma rw_cells_as_CB : forall m A cs n, rw_cells psegs m A cs -> cells_size cs = n -> rw_cells psegs m A [CB n (cells_bytes cs)].
Proof.
  intros m A cs n H E. pose proof H as ((WF & _) & _).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. split; [rewrite (cells_bytes_length cs WF); exact E| exact I].
  - cbn [cells_bytes cbytes]. apply app_nil_r.
  - cbn [cells_size csize]. lia.
Qed.





Lemma slots_scA : forall m A FB T X, rw_cells psegs m A (aflo_cells FB T X) ->
  rw_cells psegs m (A + 448) [C8 (Z_to_bv 64 AddrA.p_target_run__52c)]
  /\ rw_cells psegs m (A + 464) [C8 (Z_to_bv 64 AddrA.p_target_run__524); C8 (Z_to_bv 64 AddrA.p_target_run__51c)]
  /\ rw_cells psegs m (A + 488) [C8 (Z_to_bv 64 AddrA.p_target_run__514)].
Proof.
  intros m A FB T X H. split; [| split].
  - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 56 H)) as H1.
    unfold aflo_cells in H1. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  - pose proof (rw_cells_takeB _ _ _ 2 (rw_cells_skipB _ _ _ 58 H)) as H1.
    unfold aflo_cells in H1. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
  - pose proof (rw_cells_takeB _ _ _ 1 (rw_cells_skipB _ _ _ 61 H)) as H1.
    unfold aflo_cells in H1. cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1.
Qed.

 
Definition win_g1 (F : actxA) (LOW : Z) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (AddrA.d_fa_ready <= fst iv /\ snd iv <= AddrA.d_sc_win + 32)
                            \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)
                            \/ (LOW <= fst iv /\ snd iv <= ac_s1 F)
                            \/ (shadow_of LOW <= fst iv /\ snd iv <= shadow_of (ac_s1 F))) W.

Lemma win_g1_g : forall F LOW W, win_g1 F LOW W -> 0 <= ac_s1 F -> ac_s1 F <= ac_sp F -> win_g F LOW W.
Proof.
  intros F LOW W HW S0 SS. eapply Forall_impl; [| exact HW].
  pose proof (div8_bounds (ac_s1 F)). pose proof (div8_bounds (ac_sp F)).
  intros [l h] [X|[X|[X|X]]]; cbn [fst snd] in *; [left; exact X| right; left; exact X| right; right; left; lia|].
  right. right. right. rewrite !shadow_of_div in *. lia.
Qed.

Lemma outside_g1 : forall F LOW W x, win_g1 F LOW W ->
  ~ (AddrA.d_fa_ready <= x < AddrA.d_sc_win + 32) ->
  ~ (V_A F <= x < V_A F + A_V_SIZE) -> ~ (LOW <= x < ac_s1 F) -> ~ (shadow_of LOW <= x < shadow_of (ac_s1 F)) ->
  outside W x.
Proof.
  intros F LOW W x HW H0 H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

 
 
Lemma sprivA_munchG : forall F SPE T X hv sn st h2 sv m m' W LOW,
  sprivA F SPE T X hv sn st h2 sv m -> munch W m m' -> wmono psegs m m' -> win_g1 F LOW W ->
  amem_rng (ac_fr F) 2048 -> HIGHMEM_LO <= LOW -> AddrA.img_hi <= ac_fr F ->
  ac_fr F + 2048 <= LOW -> LOW <= ac_s1 F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> ac_sp F <= SPE ->
  SPE <= 2^47 -> sprivA F SPE T X hv sn st h2 sv m'.
Proof.
  intros F SPE T X hv sn st h2 sv m m' W LOW SP MU WM HW RF HL HI F1 LS ESP LE S47.
  pose proof ESP as ESP'. unfold A_TRF_SIZE in ESP'. unfold amem_rng in RF.
  eapply sprivA_eqonA; [exact SP| exact ESP| exact LE| | | |].
  - intros a Ha. apply (eqon_munchA W); [exact MU| exact WM| lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. apply (eqon_munchA W); [exact MU| exact WM| lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
  - intros a Ha. unfold nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
    rewrite shadow_of_div in Ha.
    apply (eqon_munchA W); [exact MU| exact WM| unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia|].
    eapply outside_g1; [exact HW| | | |]; unfold V_A, A_V_OFF, A_V_SIZE; rewrite ?shadow_of_div;
      unfold SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.
Qed.

Section KitS.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma AHEAP_frame_s : forall F LOW W L RNG st LB m m',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> munch W m m' -> wmono psegs m m' ->
    win_s F LOW W ->
    (exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                /\ fst iv <= AddrA.d_fa_ready /\ AddrA.d_sc_win + 32 <= snd iv) ->
    ATOP + 4096 <= LOW -> LOW <= ac_sp F -> ac_sp F <= 2^47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m'.
  Proof.
    intros F LOW W L RNG st LB m m' HP MU WM HW ACI L1 L2 L3.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
    destruct X as [X|[X|X]].
    - left. right. left. destruct ACI as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
    - left. left. lia.
    - right. right. left. rewrite !shadow_of_div in X. pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. unfold SHB in X. lia.
  Qed.

   
  Lemma presFA_s : forall F SPE m m' W LOW RNG st LB,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock LB ++ ac_fk F) m ->
    incl (ac_lb F) LB ->
    munch W m m' -> wmono psegs m m' -> win_s F LOW W -> ATOP + 4096 <= LOW -> LOW <= ac_sp F -> ac_sp F <= 2^47 ->
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFA F SPE) m m'.
  Proof.
    intros F SPE m m' W LOW RNG st LB HP INC MU WM HW L1 L2 L3 FKA a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite Mem.wa_unsigned by lia.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (div8_bounds LOW). pose proof (div8_bounds (ac_sp F)).
    assert (OUT : (a + 1 <= AddrA.d_fa_ready \/ AddrA.d_sc_win + 32 <= a) -> (a + 1 <= LOW \/ ac_sp F <= a) ->
                  (a + 1 <= shadow_of LOW \/ shadow_of (ac_sp F) <= a) -> outside W a).
    { intros O1 O2 O3. eapply (disjoint_outside W a 1); [eapply disjoint_from_s; eassumption| lia]. }
    unfold aclientA, winFA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n)
                      (map to_ablock LB ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| apply INC; exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
      destruct ABR as (ABK & _ & ATP & _).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
    - 

      assert (A' : (ac_sp F <= a' < 2^47)
                   \/ (AddrA.img_hi <= a' /\ a' + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS)
                   \/ (HIGHMEM_LO <= a' /\ a' < ATOP)).
      { destruct Ha' as [X|(b & Hb & Hr)]; [left; exact X|]. pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO. right. lia. }
      pose proof (div8_bounds a').
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.KLS, HIGHMEM_LO in A'.
      apply OUT; rewrite ?shadow_of_div; unfold SHB in *; lia.
  Qed.
End KitS.
